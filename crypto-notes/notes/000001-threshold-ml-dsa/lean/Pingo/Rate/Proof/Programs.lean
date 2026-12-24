import Pingo.Rate.Statement.Programs
import Pingo.Programs.Main

/-! # The claims under the integer programs, with the numbers for the rate -/
noncomputable section
namespace Pingo.Rate
open Finset Real Common Common.Threshold Coin JointTest Game Game.Programs

theorem rounded_programs : RoundedPrograms := by
  intro _ ρ h C U some N k n K shape ample ramp hC hU Γ κ A fit hN B
  have row := Written.row_of ample
  refine figures_of_rate ENNReal.toReal_nonneg (ramp_rate ρ row ramp).1 fun R rate => ?_
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [K, shape, z] at rate
  obtain ⟨proper, key⟩ := (rampKey ρ h Scores.printed K shape C (7.2, 1.475) row
    ((rampRows.1 ρ row ramp).2.2.1 _ (by norm_num) le_rfl (by norm_num) le_rfl)).2 U hC hU
  have hp := proper Scores.printedHolds.2.1 ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have s0 : 0 < Ramp.scale ρ := lcm_pos _
  have D0 : (0 : ℤ) < 1024 * Ramp.scale ρ := by positivity
  have := Programs.whole' Γ _ _ κ C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (K.deal ρ shape) (AllPass ρ) R A N k n
    ⟨hp, rfl, ⟨D0, fun d hd T i hi j t => on_scale D0 (ramp_scale (mem_given hd) T.2 hi j t)⟩, Scores.printedTurns, fun _ => id⟩
    Scores.printedHolds.2.2 fit rate hN ample _ (key B).1
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
    PMF.map_comp _ _ _
  exact e ▸ this

theorem ranged_programs : RangedPrograms := by
  intro _ ρ h C U some N k n K shape ample ramp hC hU Γ κ A fit cover
  exact figures_of_rate ENNReal.toReal_nonneg (ranged_rate ρ (Written.row_of ample) ramp) fun R rate =>
    Programs.onRamp ρ h shape C U _ some R N k n ample ramp hC hU (fun _ _ p A hA i hi => (p A hA i hi).1) rate κ A fit cover

theorem stock_programs : StockPrograms := by
  intro _ ρ h C x some N k n K ample stock hC Γ κ A fit cover
  have row := Written.row_of ample
  obtain ⟨few, meet, apart⟩ := stock_sets row hC
  exact figures_of_rate ENNReal.toReal_nonneg (stock_rate ρ row stock) fun R rate =>
    Programs.onStock ρ h K C x some R N k n ample few meet apart rate κ A fit cover

theorem program_bits : ProgramBits := by
  intro N ρ R x y fig b hb hR
  have := in_bits N ρ R _ y fig (b.1, b.2 - 0.044) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl <;> norm_num) hR
  have up {a c : ℝ} (h : (x - 1 / 2 ^ 122) / 2 ^ (0.044 : ℝ) ≤ 2 ^ a + 2 ^ c * max y (1 / 2 ^ 192)) :
      x ≤ 1 / 2 ^ 122 + 2 ^ (a + 0.044) + 2 ^ (c + 0.044) * max y (1 / 2 ^ 192) := by
    rw [div_le_iff₀ (by positivity)] at h
    rw [rpow_add two_pos, rpow_add two_pos]; linarith
  refine ⟨fun c => ?_, fun c => ?_⟩
  · convert up (this.1 c) using 4 <;> norm_num
  · convert up (this.2 c) using 4
    · norm_num
    · ring
end Pingo.Rate
