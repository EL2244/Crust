import OutsideTables.Proof.Wire.Screens.Answer

/-! # Screens, factors and lock keys go, at one guess for each attempt -/
noncomputable section
namespace OutsideTables.Wire
open Common Finset Function Classical Screens
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (until_bad)
open scoped ENNReal
attribute [-instance] instDecidableEqSum

theorem stepScreens : StepScreens := fun p R C _ Cs cap ε ε' E g u fine _ => by
  let run (h : Host R) (T : Cells R) := lawWith (under cells h) E ({}, T)
  have form (h : Host R) (T : Cells R) : lazy (Cell.law R) (Prod.fst <$> E.serve h {}) T True = mean (run h T) fun r => ind r.1 := by
    rw [← mean_ind_true, Blur.lazy_ro, mean_map, mean_lawWith_map, mean_lawWith_serve]
  let last := host C Cs cap (op₃ (R := R)) (an₄ C Cs)
  have each (lock : R.L × R.K) : mean (run (board C Cs cap (partForm C Cs)) (update (fun _ => none) lockCell (some lock))) (fun r => ind r.1) ≤
      mean (run last fun _ => none) fun r => ind r.1 + ind (Bad C Cs cap lock r.2) := by
    have a := Blur.run (blur_part C Cs cap) {} (update (fun _ => none) lockCell (some lock)) _ E ind ind_le_one
    have away (c) (h : c ≠ lockCell) : update (fun _ => none : Cells R) lockCell (some lock) c = none := update_of_ne h _ _
    have set' : update (fun _ => none : Cells R) lockCell (some lock) lockCell = some lock := update_self ..
    have b := (sim_open (C := C) (Cs := Cs) (cap := cap) lock).under (s := ({}, update (fun _ => none) lockCell (some lock))) (t := ({}, fun _ => none))
      ⟨rfl, inv_start, fun c f => away c f.1, set', fun κ => ⟨fun _ => ⟨away _ fun e => (by cases e), rfl⟩,
        fun _ _ _ _ d => d.1.elim fun _ h => absurd h (notMem_empty _)⟩⟩ _ E ind ind_le_one
    have c := Blur.run (blur_open C Cs cap (an₂ C Cs lock)) {} (fun _ => none) _ E ind ind_le_one
    exact a.trans (b.trans (c.trans (until_bad (fun x s t => step_answer fine.rings.circ lock x s t) (bad_stays lock) E
      (.inr ⟨rfl, inv_start, fun _ _ => rfl, fun _ _ => rfl⟩))))
  have whole : lazy (Cell.law R) (Prod.fst <$> E.serve (board C Cs cap (partForm C Cs)) {}) (fun _ => none) True ≤
      lazy (Cell.law R) (Prod.fst <$> E.serve last {}) (fun _ => none) True + ((cap : ℕ) / Fintype.card R.L + (cap + 1 : ℕ) / Fintype.card R.K) := by
    rw [← Blur.touch lockCell, ro_none _ rfl, PMF.bind_map, ← mean_ind_true, mean_bind, form last]
    refine (mean_mono (unif (R.L × R.K)) fun lock _ => ((mean_ind_true _).trans (form _ _)).trans_le (each lock)).trans ?_
    simp only [mean_add, mean_const]
    rw [mean_comm]
    exact add_le_add le_rfl (mean_le _ fun r _ => bad_le fine.rings.up r.2)
  have k (n : ℕ) (X : Type) [Fintype X] [Nonempty X] {δ : ℝ} (h : 1 / (Fintype.card X : ℝ) ≤ δ) : (n : ℝ≥0∞) / Fintype.card X ≤ .ofReal (n * δ) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast (Fintype.card X), ← ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
    exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_one_div]; gcongr)
  have e₁ : 0 ≤ ε := le_trans (by positivity) fine.rings.large.1
  have e₂ : 0 ≤ ε' := le_trans (by positivity) fine.rings.large.2.2.2
  simp only [odds, screen_eq]
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) (whole.trans (add_le_add le_rfl ?_))
  rw [add_comm, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (by simpa using k (cap + 1) R.K fine.rings.large.1) (k cap R.L fine.rings.large.2.2.2)

end OutsideTables.Wire
