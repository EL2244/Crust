import Graupel.Turns.Count.Proof.Digits
/-! The counts on all 127 rows, computed by the kernel. A count runs in eight parts, which keeps its memory small. -/
set_option Elab.async false
namespace Graupel.Turns

theorem of_all {p : ℕ → Bool} (h : (List.range' 2 127).all p = true) {T : ℕ} (h2 : 2 ≤ T) (h128 : T ≤ 128) :
    p T = true :=
  List.all_eq_true.1 h T (List.mem_range'_1.2 ⟨h2, by omega⟩)
/-- The test p holds on the rows whose size is k modulo 8. -/
def Part (p : ℕ → Bool) (k : ℕ) : Prop := (List.range' 2 127).all (fun T => T % 8 != k || p T) = true
instance (p : ℕ → Bool) (k : ℕ) : Decidable (Part p k) := inferInstanceAs (Decidable (_ = true))
theorem of_parts {p : ℕ → Bool} (h : Part p 0 ∧ Part p 1 ∧ Part p 2 ∧ Part p 3 ∧ Part p 4 ∧ Part p 5 ∧ Part p 6 ∧ Part p 7)
    {T : ℕ} (h2 : 2 ≤ T) (h128 : T ≤ 128) : p T = true := by
  have : Part p (T % 8) := by
    have : T % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases T % 8 <;> tauto
  simpa using of_all this h2 h128

theorem places_le {T : ℕ} (h2 : 2 ≤ T) (h128 : T ≤ 128) : 37 ≤ places T ∧ places T ≤ 81 := by
  simpa using of_all (p := fun T => decide (37 ≤ places T) && decide (places T ≤ 81)) (by decide +kernel) h2 h128

theorem count_le {T : ℕ} (h2 : 2 ≤ T) (h128 : T ≤ 128) :
    passing T (places T) (bound T) * 2 ^ 192 ≤ 128 ^ places T := by
  have := of_parts (p := fun T => decide (tally T (places T) (bound T) * 2 ^ 192 ≤ 128 ^ places T))
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel) h2 h128
  rwa [decide_eq_true_eq, tally_eq _ _ _ ((places_le h2 h128).2.trans (by norm_num))] at this

theorem empty_lt {T : ℕ} (h2 : 2 ≤ T) (h128 : T ≤ 128) :
    passing T 12 800 * 2 ^ (if T ≤ 9 then 46 else 23) < 128 ^ 12 := by
  have := of_parts (p := fun T => decide (tally T 12 800 * 2 ^ (if T ≤ 9 then 46 else 23) < 128 ^ 12))
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel) h2 h128
  rwa [decide_eq_true_eq, tally_eq _ _ _ (by norm_num)] at this
end Graupel.Turns
