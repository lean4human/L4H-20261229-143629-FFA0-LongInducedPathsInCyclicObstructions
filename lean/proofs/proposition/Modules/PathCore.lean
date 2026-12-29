import Mathlib

/- The three rows of the construction in Goedgebeur, Jooken, Okrasa,
Rzążewski and Schaudt, Lemma 6.8, arXiv:2404.11704v2, page 23. -/
namespace LongPath

def loc (q i : ℕ) : ℕ :=
  let k := (i-1)/3
  if i = 0 then 0
  else if i%3 = 1 then q*q-1-k*(q+1)
  else if i%3 = 2 then 2*(q*q)-2-k*(q+1)
  else 2*(q*q)-3-k*(q+1)

def row (q i x k w r : ℕ) : Prop :=
  (i = 0 ∧ x = 0 ∧ r = 0) ∨
  (i = 3*k+1 ∧ x+w+1=q*q ∧ r+k+1=q ∧ q+1 ≤ x ∧ x < q*q) ∨
  (i = 3*k+2 ∧ x+w+2=2*(q*q) ∧ r+k+2=q ∧ q*q+2 ≤ x) ∨
  (i = 3*k+3 ∧ x+w+3=2*(q*q) ∧ r+k+3=q ∧ q*q+2 ≤ x)

lemma residue {q x r : ℕ} (lt : r < q) (h : x ≡ r [MOD q]) : x%q=r :=
  Eq.trans h (Nat.mod_eq_of_lt lt)

lemma locate (q i : ℕ) (hq : 3 ≤ q) (hi : i < 3*q-3) :
    let x := loc q i
    let k := (i-1)/3
    row q i x k (k*(q+1)) (x%q) ∧ x ≤ 2*(q*q)-2 := by
  let k := (i-1)/3
  have small : k+2 ≤ q := by unfold k; omega
  have w : k*(q+1)+q+2 ≤ q*q := by nlinarith
  have rem (x c m : ℕ) (hx : x+k*(q+1)+c=m*q) (hc : 1 ≤ c) (l : k+c ≤ q) :
      x%q+k+c=q := by
    have u : x ≡ q-(k+c) [MOD q] := by
      apply Nat.ModEq.add_right_cancel' (k+c)
      rw [Nat.sub_add_cancel l]
      have h : x+(k+c)+k*q=m*q := by rw [← hx]; ring
      exact (Nat.modEq_zero_iff_dvd.mpr (show q ∣ x+(k+c) from
        (Nat.dvd_add_left (dvd_mul_left q k)).mp (h.symm ▸ dvd_mul_left q m))).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
    rw [residue (by omega) u]
    omega
  change row q i (loc q i) k (k*(q+1)) (loc q i%q) ∧ _
  by_cases z : i=0
  · subst i
    simp [loc,row]
  by_cases a : i%3=1
  · have e : loc q i+k*(q+1)+1=q*q := by simp only [loc,z,a,ite_true,ite_false]; change q*q-1-k*(q+1)+k*(q+1)+1=q*q; omega
    have t := rem _ 1 q e (by omega) (by omega)
    have ix : i=3*k+1 := by unfold k; omega
    exact ⟨Or.inr (Or.inl ⟨ix,e,t,by omega,by omega⟩),by omega⟩
  by_cases b : i%3=2
  · have e : loc q i+k*(q+1)+2=2*(q*q) := by
      simp only [loc,z,b,ite_true,ite_false]
      change 2*(q*q)-2-k*(q+1)+k*(q+1)+2=2*(q*q)
      omega
    have t := rem (loc q i) 2 (2*q) (by rw [e,mul_assoc]) (by omega) (by omega)
    have ix : i=3*k+2 := by unfold k; omega
    exact ⟨Or.inr (Or.inr (Or.inl ⟨ix,e,t,by omega⟩)),by omega⟩
  have ix : i=3*k+3 := by unfold k; omega
  have e : loc q i+k*(q+1)+3=2*(q*q) := by
    simp only [loc,z,a,b,ite_false]
    change 2*(q*q)-3-k*(q+1)+k*(q+1)+3=2*(q*q)
    omega
  have t := rem (loc q i) 3 (2*q) (by rw [e,mul_assoc]) (by omega) (by omega)
  exact ⟨Or.inr (Or.inr (Or.inr ⟨ix,e,t,by omega⟩)),by omega⟩
end LongPath
