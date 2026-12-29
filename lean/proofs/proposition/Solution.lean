import Target
import LongRows

open LongPath in
theorem wishpool_solution : wishpool_target_prop := by
  intro q p hq _ hp
  let v : Fin (3*q-3) → Fin (q*p-2) := fun i => ⟨loc q i.val, by have := fits hq hp i; omega⟩
  refine ⟨v,?_,?_⟩
  · intro i j eq
    have same : loc q i.val = loc q j.val := congrArg Fin.val eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact ((compare_pair hq hp i j lt).1 same).elim
    · exact Fin.ext e
    exact ((compare_pair hq hp j i gt).1 same.symm).elim
  intro i j
  change edge q p (loc q i.val) (loc q j.val) ↔ _
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · rw [(compare_pair hq hp i j lt).2]; omega
  · simp [edge,e]
  have t := (compare_pair hq hp j i gt).2
  unfold edge at t ⊢
  rw [max_comm,min_comm,t]
  omega
