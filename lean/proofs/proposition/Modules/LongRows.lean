import PathCore
import Pair

namespace LongPath

lemma separation {q k l : ℕ} (hq : 3 ≤ q) (ord : k ≤ l) :
    (k=l ∧ k*(q+1)=l*(q+1)) ∨ (k<l ∧ k*(q+1)+4 ≤ l*(q+1)) := by
  rcases ord.eq_or_lt with e|e
  · exact Or.inl ⟨e,by rw [e]⟩
  have h := Nat.mul_le_mul_right (q+1) (show k+1 ≤ l by omega)
  rw [Nat.add_mul,one_mul] at h
  right; omega

lemma row0 {i j x y k l w z q m r s : ℕ} (_hq : 3 ≤ q) (_m2 : 9 ≤ m)
    (lt : i<j) (_hj : j < 3*q-3)
    (_sep : (k=l ∧ w=z) ∨ (k<l ∧ w+4 ≤ z))
    (a : (i=0 ∧ x=0 ∧ r=0))
    (b : (j=0 ∧ y=0 ∧ s=0) ∨
      (j=3*l+1 ∧ y+z+1=m ∧ s+l+1=q ∧ q+1 ≤ y ∧ y < m) ∨
      (j=3*l+2 ∧ y+z+2=2*m ∧ s+l+2=q ∧ m+2 ≤ y) ∨
      (j=3*l+3 ∧ y+z+3=2*m ∧ s+l+3=q ∧ m+2 ≤ y)) :
    x ≠ y ∧ (((x < y ∧ (x+1=y ∨ s+1=r ∨ r=0 ∧ s=q-1)) ∨
      (y < x ∧ (y+1=x ∨ r+1=s ∨ s=0 ∧ r=q-1))) ↔ i+1=j) := by
  rcases b with b|b|b|b <;> omega

lemma row1 {i j x y k l w z q m r s : ℕ} (_hq : 3 ≤ q) (_m2 : 9 ≤ m)
    (lt : i<j) (_hj : j < 3*q-3)
    (_sep : (k=l ∧ w=z) ∨ (k<l ∧ w+4 ≤ z))
    (a : (i=3*k+1 ∧ x+w+1=m ∧ r+k+1=q ∧ q+1 ≤ x ∧ x < m))
    (b : (j=0 ∧ y=0 ∧ s=0) ∨
      (j=3*l+1 ∧ y+z+1=m ∧ s+l+1=q ∧ q+1 ≤ y ∧ y < m) ∨
      (j=3*l+2 ∧ y+z+2=2*m ∧ s+l+2=q ∧ m+2 ≤ y) ∨
      (j=3*l+3 ∧ y+z+3=2*m ∧ s+l+3=q ∧ m+2 ≤ y)) :
    x ≠ y ∧ (((x < y ∧ (x+1=y ∨ s+1=r ∨ r=0 ∧ s=q-1)) ∨
      (y < x ∧ (y+1=x ∨ r+1=s ∨ s=0 ∧ r=q-1))) ↔ i+1=j) := by
  rcases b with b|b|b|b <;> omega

lemma row2 {i j x y k l w z q m r s : ℕ} (_hq : 3 ≤ q) (_m2 : 9 ≤ m)
    (lt : i<j) (_hj : j < 3*q-3)
    (_sep : (k=l ∧ w=z) ∨ (k<l ∧ w+4 ≤ z))
    (a : (i=3*k+2 ∧ x+w+2=2*m ∧ r+k+2=q ∧ m+2 ≤ x))
    (b : (j=0 ∧ y=0 ∧ s=0) ∨
      (j=3*l+1 ∧ y+z+1=m ∧ s+l+1=q ∧ q+1 ≤ y ∧ y < m) ∨
      (j=3*l+2 ∧ y+z+2=2*m ∧ s+l+2=q ∧ m+2 ≤ y) ∨
      (j=3*l+3 ∧ y+z+3=2*m ∧ s+l+3=q ∧ m+2 ≤ y)) :
    x ≠ y ∧ (((x < y ∧ (x+1=y ∨ s+1=r ∨ r=0 ∧ s=q-1)) ∨
      (y < x ∧ (y+1=x ∨ r+1=s ∨ s=0 ∧ r=q-1))) ↔ i+1=j) := by
  rcases b with b|b|b|b <;> omega

lemma row3 {i j x y k l w z q m r s : ℕ} (_hq : 3 ≤ q) (_m2 : 9 ≤ m)
    (lt : i<j) (_hj : j < 3*q-3)
    (_sep : (k=l ∧ w=z) ∨ (k<l ∧ w+4 ≤ z))
    (a : (i=3*k+3 ∧ x+w+3=2*m ∧ r+k+3=q ∧ m+2 ≤ x))
    (b : (j=0 ∧ y=0 ∧ s=0) ∨
      (j=3*l+1 ∧ y+z+1=m ∧ s+l+1=q ∧ q+1 ≤ y ∧ y < m) ∨
      (j=3*l+2 ∧ y+z+2=2*m ∧ s+l+2=q ∧ m+2 ≤ y) ∨
      (j=3*l+3 ∧ y+z+3=2*m ∧ s+l+3=q ∧ m+2 ≤ y)) :
    x ≠ y ∧ (((x < y ∧ (x+1=y ∨ s+1=r ∨ r=0 ∧ s=q-1)) ∨
      (y < x ∧ (y+1=x ∨ r+1=s ∨ s=0 ∧ r=q-1))) ↔ i+1=j) := by
  rcases b with b|b|b|b <;> omega

lemma rows {i j x y k l w z q m r s : ℕ} (_hq : 3 ≤ q) (_m2 : 9 ≤ m)
    (lt : i<j) (_hj : j < 3*q-3)
    (_sep : (k=l ∧ w=z) ∨ (k<l ∧ w+4 ≤ z))
    (a : (i=0 ∧ x=0 ∧ r=0) ∨
      (i=3*k+1 ∧ x+w+1=m ∧ r+k+1=q ∧ q+1 ≤ x ∧ x < m) ∨
      (i=3*k+2 ∧ x+w+2=2*m ∧ r+k+2=q ∧ m+2 ≤ x) ∨
      (i=3*k+3 ∧ x+w+3=2*m ∧ r+k+3=q ∧ m+2 ≤ x))
    (b : (j=0 ∧ y=0 ∧ s=0) ∨
      (j=3*l+1 ∧ y+z+1=m ∧ s+l+1=q ∧ q+1 ≤ y ∧ y < m) ∨
      (j=3*l+2 ∧ y+z+2=2*m ∧ s+l+2=q ∧ m+2 ≤ y) ∨
      (j=3*l+3 ∧ y+z+3=2*m ∧ s+l+3=q ∧ m+2 ≤ y)) :
    x ≠ y ∧ (((x < y ∧ (x+1=y ∨ s+1=r ∨ r=0 ∧ s=q-1)) ∨
      (y < x ∧ (y+1=x ∨ r+1=s ∨ s=0 ∧ r=q-1))) ↔ i+1=j) := by
  rcases a with a|a|a|a
  · exact row0 _hq _m2 lt _hj _sep a b
  · exact row1 _hq _m2 lt _hj _sep a b
  · exact row2 _hq _m2 lt _hj _sep a b
  · exact row3 _hq _m2 lt _hj _sep a b

lemma fits {q p : ℕ} (hq : 3 ≤ q) (hp : 2*q+1 ≤ p) (i : Fin (3*q-3)) :
    loc q i.val+1 < q*p-2 := by
  have u : loc q i.val ≤ 2*(q*q)-2 := (locate q i.val hq i.isLt).2
  have h := Nat.mul_le_mul_left q hp
  have sq : 9 ≤ q*q := by nlinarith
  have lower : 2*(q*q)+q ≤ q*p := by nlinarith
  omega

lemma compare_pair {q p : ℕ} (hq : 3 ≤ q) (hp : 2*q+1 ≤ p)
    (i j : Fin (3*q-3)) (lt : i.val < j.val) :
    loc q i.val ≠ loc q j.val ∧ (edge q p (loc q i.val) (loc q j.val) ↔ i.val+1=j.val) := by
  rw [edge_iff hq (fits hq hp i) (fits hq hp j)]
  exact rows (m:=q*q) (k:=(i.val-1)/3) (l:=(j.val-1)/3) (w:=(i.val-1)/3*(q+1)) (z:=(j.val-1)/3*(q+1)) hq (by nlinarith) lt j.isLt
    (separation hq (by omega)) (locate q i.val hq i.isLt).1 (locate q j.val hq j.isLt).1

end LongPath
