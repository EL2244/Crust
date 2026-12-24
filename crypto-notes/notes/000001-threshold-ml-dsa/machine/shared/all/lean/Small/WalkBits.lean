import Small.Num
/-! Fields of 72 bits in a number. -/
namespace Small
open Threshold Threshold.Processor

variable {m i j v : Nat}
theorem fget_lt : fget m i < 2 ^ 72 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem testBit_fget (k : Nat) : (fget m i).testBit k = (decide (k < 72) && m.testBit (72 * i + k)) := by
  show (m >>> (72 * i) % 2 ^ 72).testBit k = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem fget_fset (hv : v < 2 ^ 72) : fget (fset m i v) j = if j = i then v else fget m j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have e : ∀ p, (fset m i v).testBit p = (m.testBit p ^^ (decide (72 * i ≤ p) && ((fget m i).testBit (p - 72 * i) ^^ v.testBit (p - 72 * i)))) := fun p => by
    show (m ^^^ (fget m i ^^^ v) <<< (72 * i)).testBit p = _
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor]
  have hi : ∀ p, 72 ≤ p → v.testBit p = false := fun p hp =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hp))
  rw [testBit_fget, e, testBit_fget]
  by_cases hk : k < 72
  · by_cases hj : j = i
    · subst hj
      simp [hk]
    · rw [if_neg hj, testBit_fget]
      by_cases hl : 72 * i ≤ 72 * j + k
      · have g : 72 ≤ 72 * j + k - 72 * i := by omega
        rw [hi _ g]
        simp [hk, show ¬(72 * j + k - 72 * i < 72) by omega]
      · simp [hk, hl]
  · split
    · rw [hi k (by omega)]; simp [hk]
    · rw [testBit_fget]; simp [hk]
theorem fget_zero : fget 0 i = 0 := by simp [fget]
theorem fget_clear : fget (Nat.shiftLeft (Nat.shiftRight m (72 * 96)) (72 * 96)) i = if i < 96 then 0 else fget m i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_fget]
  show (decide (k < 72) && ((m >>> (72 * 96)) <<< (72 * 96)).testBit (72 * i + k)) = _
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  split
  · by_cases hk : k < 72
    · simp [show ¬(72 * 96 ≤ 72 * i + k) by omega]
    · simp [hk]
  · rw [testBit_fget, show 72 * 96 + (72 * i + k - 72 * 96) = 72 * i + k by omega]
    simp [show 72 * 96 ≤ 72 * i + k by omega]
theorem fget_foldl (l : List Nat) (hv : v < 2 ^ 72) : fget (l.foldl (fset · · v) m) j = if j ∈ l then v else fget m j := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, fget_fset hv]
    by_cases h : j ∈ l <;> by_cases h' : j = a <;> simp [h, h']
theorem now_eq {α : Type} (E : Num) (k : Num → α) : E.now k = k E := by simp only [Num.now, force_eq]
theorem same_iff : same i j = true ↔ i = j ∧ j ≠ 0 := by simp [same, Nat.beq_eq, ← Bool.not_eq_true]
theorem tagged_iff : tagged i = true ↔ i % 4 ≠ 0 := by
  show (!Nat.beq (i % 4) 0) = true ↔ _
  simp [Nat.beq_eq, ← Bool.not_eq_true]
theorem testBit_mask (T : Target) (d : Nat) (h : (maskOf T).testBit d = true) :
    d ∈ T.free ++ T.own ∧ d ≠ T.sp ∧ d ≠ T.fp ∧ d ≠ 30 ∧ d < 64 := by
  have : ∀ (l : List Nat) (m : Nat), (l.foldl (fun m r => if r = T.sp ∨ r = T.fp ∨ r = 30 ∨ 64 ≤ r then m else m ||| 2 ^ r) m).testBit d = true →
      m.testBit d = true ∨ (d ∈ l ∧ d ≠ T.sp ∧ d ≠ T.fp ∧ d ≠ 30 ∧ d < 64) := fun l => by
    induction l with
    | nil => exact fun _ h => .inl h
    | cons a l ih =>
      intro m h
      rcases ih _ h with k | k
      · dsimp only at k
        split at k
        · exact .inl k
        · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at k
          rcases k with k | k
          · exact .inl k
          · have := of_decide_eq_true k; subst this; exact .inr ⟨List.mem_cons_self, by omega⟩
      · exact .inr ⟨List.mem_cons_of_mem _ k.1, k.2⟩
  exact (this _ _ h).resolve_left (by simp)
theorem okd_mask (T : Target) (gap frame d : Nat) (w : Bool) (h : (⟨T, gap, frame, maskOf T⟩ : Fr).okd d w = true) :
    d ∈ T.free ++ T.own ∧ d ≠ T.sp ∧ d ≠ T.fp ∧ d ≠ 30 ∧ d < 64 ∧ (w = true ↔ 32 ≤ d) := by
  simp only [Fr.okd, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  have a : (maskOf T).testBit d = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]; exact decide_eq_true h.1
  obtain ⟨p, q, r, s, t⟩ := testBit_mask T d a
  exact ⟨p, q, r, s, t, by rw [h.2, Nat.ble_eq]⟩

end Small
