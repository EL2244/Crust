import Ogive.Statement.Grid
import Ogive.Proof.Integers.Digits
/-! # The law of the shift on uniform bytes -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Common Digits
open scoped ENNReal
namespace Shift

/-- The half-bytes of a string, the low half of a byte first. -/
def halves {N : ℕ} (b : Rime.B N) : List ℕ := (List.ofFn b).flatMap fun x => [x.val % 16, x.val / 16]
theorem mean_byte (H : ℕ → ℕ → ℝ≥0∞) :
    mean (unif (Fin 256)) (fun x => H (x.val % 16) (x.val / 16)) = mean (unif (Fin 16)) fun a => mean (unif (Fin 16)) fun b => H a b := by
  rw [mean_comm, ← mean_unif_prod fun z : Fin 16 × Fin 16 => H z.2 z.1]
  exact mean_unif_congr (finProdFinEquiv.symm : Fin (16 * 16) ≃ _) fun z : Fin 16 × Fin 16 => H z.2 z.1
theorem mean_halves : ∀ N G, mean (unif (Rime.B N)) (fun b => G (halves b)) = mean (letters 16 (2 * N)) G
  | 0, G => by simp [halves, mean_letters_zero]
  | N + 1, G => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 from rfl, mean_letters_succ, mean_cons N]
    simp only [mean_letters_succ]
    rw [← mean_byte fun a b => mean (letters 16 (2 * N)) fun l => G (a :: b :: l)]
    refine mean_congr _ fun x _ => ?_
    rw [← mean_halves N]
    simp only [halves, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatMap_cons, List.cons_append, List.nil_append]
theorem getD_lt (l : List ℕ) (j : ℕ) : (l.filter (· < 9)).getD j 0 < 9 := by
  by_cases h : j < (l.filter (· < 9)).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa using (List.mem_filter.1 (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; omega
theorem shiftOf_eq (b : Rime.B 1536) : shiftOf b = (kept 9 (1 * 9) (halves b) (5 * 256)).map fun d k => (4 - (d k).val : ℤ) := by
  rw [shiftOf, kept, ← halves]
  generalize halves b = l
  split_ifs
  · rfl
  · exact congrArg some (funext fun k => congrArg (fun x : ℕ => (4 - x : ℤ)) (Nat.mod_eq_of_lt (getD_lt l k)).symm)
theorem mean_box (n : ℕ) (g : Vec n ℤ → ℝ≥0∞) : mean (unif (Vec n (Fin 9))) (fun d => g fun k => 4 - (d k).val) = mean (boxInt n (-4) 8) g := by
  rw [boxInt, mean_map', ← mean_unif_equiv (Equiv.piCongrRight fun _ => Fin.revPerm)]
  refine mean_congr _ fun d _ => congrArg g (funext fun k => ?_)
  have := (d k).2
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Fin.revPerm_apply, Fin.val_rev]
  omega
theorem law : shiftOf <$> unif _ = unless' (Option.isNone <$> (shiftOf <$> unif _)) (boxInt 5 (-4) 8) := by
  obtain ⟨c, hc⟩ := mean_kept (B := 16) (M := 9) (k := 1) (j := 7) rfl (2 * 1536) (5 * 256)
  refine eq_unless (c := c) fun g => ?_
  rw [← mean_box, ← hc, ← mean_halves, mean_map']
  refine mean_congr _ fun b _ => ?_
  rw [shiftOf_eq]
  cases kept 9 (1 * 9) (halves b) (5 * 256) <;> rfl
theorem runs_out : (Option.isNone <$> (shiftOf <$> unif _)) true ≤ 1 / 2 ^ 180 := by
  refine le_trans (le_of_eq ?_) (fails_le_pow (B := 16) (M := 9) (k := 1) (j := 7) (N := 2 * 1536) (n := 5 * 256) (u := 9 * 1793) (w := 1279 * 7) rfl
    (by decide) (by decide) (by decide +kernel))
  rw [← mean_ind_eq, ← mean_halves, mean_map', mean_map']
  refine mean_congr _ fun b _ => ind_congr ?_
  rw [shiftOf_eq, Option.isNone_iff_eq_none, Option.map_eq_none_iff]
end Shift

theorem shifts (ρ : Row) : ρ.Shifts := by
  have e : ρ.draws.noShift = Option.isNone <$> (shiftOf <$> unif _) := by
    rw [← comp_map]; unfold Row.draws; split <;> rfl
  rw [Row.Shifts, Draws.shift, e]
  exact ⟨Shift.law, Shift.runs_out⟩
end Ogive.Ints
