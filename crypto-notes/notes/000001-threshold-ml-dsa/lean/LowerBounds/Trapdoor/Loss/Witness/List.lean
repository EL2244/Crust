import LowerBounds.Trapdoor.Loss.Main
import LowerBounds.Trapdoor.Witness.Toy
/-! # The premises on loss can be met, and the probing attacker is needed

The plain list meets them with no loss and no error. The selector's extractors hold no trapdoor either, and they
extract beside the honest attacker. Its output is short, so the theorem says that they fail beside a probing one.
An extractor that draws a constant set-up from a point mass is handed its set-up. -/
noncomputable section
namespace LowerBounds.Trapdoor.Witness
open Classical Function Common
variable {u : ℕ}

theorem Pass.isOpen (T : Pass u) (j : Fin u) : (T.ext j).Open fun _ => PMF.pure () := by
  rw [Extractor.Open, Extractor.view, PMF.bind_map]
  simp only [Function.comp_def, PMF.pure_map]
  exact (PMF.bind_pure _).symm
/-- The extractor of a toy, with its constant set-up written as a draw from a point mass. -/
def Pass.redrawn (T : Pass u) (j : Fin u) : Extractor T.merge j :=
  { T.ext j with start := fun _ _ => do let pp ← sample (PMF.pure (T.plant j)); pure (pp, ← (pure () : Asks toy Unit)) }
theorem Pass.redrawn_given (T : Pass u) (j : Fin u) :
    (T.redrawn j).Given (fun _ => PMF.pure (T.plant j)) fun _ _ _ => pure () := fun _ _ => rfl
theorem list_lossy (n : ℕ) : Lossy (list u).ext (fun _ _ => PMF.pure ()) n 1 0 0 0 where
  noTrapdoor := (list u).isOpen
  complete := (list u).premises.complete
  extracts j := by rw [one_mul]; exact (list u).premises.extracts j _ fun _ _ _ => rfl
  strong j := ⟨(list u).premises.strong _ ⟨j, .inl rfl⟩, (list u).premises.strong _ ⟨j, .inr rfl⟩⟩
instance : Nonempty selector.merge.Y := ⟨none⟩
/-- The selector meets every premise but extraction beside the probing attackers with four runs, which fails. -/
theorem selector_fails : ¬ ∀ j, 1 * (selector.merge.accept (selector.merge.probing j
      ((selector.ext j).redraw fun _ => PMF.pure ()) 4) - 0) ≤
    (selector.ext j).extract (selector.merge.probing j ((selector.ext j).redraw fun _ => PMF.pure ()) 4) := fun h => by
  have l : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  have := loss selector.merge selector.ext (fun _ _ => PMF.pure ()) 4 1 0 0 0 10 0 (1 / 5)
    ⟨selector.isOpen, selector.premises.complete, h, fun j =>
      ⟨selector.premises.strong _ ⟨j, .inl rfl⟩, selector.premises.strong _ ⟨j, .inr rfl⟩⟩⟩
    selector.spread one_pos (by norm_num) (by rw [l]; norm_num) (by norm_num) (by norm_num)
  have c : Fintype.card selector.merge.Y = 1025 := by
    change Fintype.card (Option (Fin 1024)) = _; rw [Fintype.card_option, Fintype.card_fin]
  have t := entropy_term (min (1 / 5) (1 / 2))
  have b : Real.logb 2 ((1025 : ℕ) : ℝ) < 10.5 := by
    have : ((1025 : ℕ) : ℝ) ^ 2 < 2 ^ 21 := by norm_num
    have := Real.logb_lt_logb one_lt_two (by norm_num) this
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at this
    push_cast at this ⊢; linarith
  rw [c, l, minBits] at this
  push_cast at this b; linarith

end LowerBounds.Trapdoor.Witness
