import Mathlib
namespace LongPath

lemma test_res {q x y : ℕ} (hq : 3 ≤ q) (h : x ≤ y) :
    (y-x)%q=q-1 ↔ y%q+1=x%q ∨ (x%q=0 ∧ y%q=q-1) := by
  have a := Nat.mod_lt x (by omega : 0 < q)
  have b := Nat.mod_lt y (by omega : 0 < q)
  have eq : (y-x)%q=q-1 ↔ (y+1)%q=x%q := by
    have t : (y-x+1)%q=0 ↔ (y+1)%q=x%q := by
      change y-x+1 ≡ 0 [MOD q] ↔ y+1 ≡ x [MOD q]
      rw [← Nat.ModEq.add_iff_left (Nat.ModEq.refl x)]
      rw [← Nat.add_assoc,Nat.add_sub_of_le h,add_zero x]
    rw [← t,Nat.add_mod,Nat.mod_eq_of_lt (show 1<q by omega)]
    have d := Nat.mod_lt (y-x) (by omega : 0<q)
    by_cases u : (y-x)%q+1=q
    · rw [u,Nat.mod_self]; omega
    rw [Nat.mod_eq_of_lt (show (y-x)%q+1<q by omega)]
    omega
  rw [eq,Nat.add_mod,Nat.mod_eq_of_lt (show 1<q by omega)]
  by_cases e : y%q+1=q
  · rw [e,Nat.mod_self]; omega
  rw [Nat.mod_eq_of_lt (show y%q+1<q by omega)]
  omega

def edge (q p x y : ℕ) : Prop :=
  let d := max x y - min x y
  0 < d ∧ (d=1 ∨ d+1=q*p-2 ∨ d%q=q-1)

lemma edge_iff {q p x y : ℕ} (hq : 3 ≤ q) (hx : x+1 < q*p-2) (hy : y+1 < q*p-2) :
    edge q p x y ↔
    (x < y ∧ (x+1=y ∨ y%q+1=x%q ∨ x%q=0 ∧ y%q=q-1)) ∨
    (y < x ∧ (y+1=x ∨ x%q+1=y%q ∨ y%q=0 ∧ x%q=q-1)) := by
  unfold edge
  dsimp only
  rcases le_total x y with e|e
  · rw [max_eq_right e,min_eq_left e,test_res hq e]
    omega
  rw [max_eq_left e,min_eq_right e,test_res hq e]
  omega
end LongPath
