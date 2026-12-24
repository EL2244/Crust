import Pingo.Game.Ramp.Rows
import Pingo.Witness.Proper
import Common.Tools.GaussMass

/-! # Pingo: the premises on a ramp key can be met, and they are needed

On each of the ten rows the premises of `UnforgeableRamp` hold together, for each set of at most `f` corrupt parties. With noises whose
variances are 1% smaller, the hidden sum is narrower than the MLWE secret on each row. And `T'` stores give the key. -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Common Coin Scores Ramp Game.Ramp
variable {ρ : Row} {K : Ramp} {a : ℝ × ℝ}

/-- The deal of zero pieces and zero noises passes. -/
theorem ramp_passes (row : ρ ∈ rows) (keep : K.Keeps ρ a) : ∃ d ∈ (K.deal ρ flat).support, AllPass ρ d := by
  obtain ⟨-, -, v1, v2, w1, w2⟩ := keep.pos
  have zero {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) : wide x 0 ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨⟨0, 0⟩, (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨0, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, rfl⟩, fun A _ i hi => ?_⟩
  · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => zero v1 v2
  · rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun _ _ => by simpa [map_add_apply] using zero w1 w2
  · let d : K.Draw ρ := ⟨0, 0⟩
    have s : (d.part flat i A).share = 0 := funext fun c => by simp [Draw.part, d]
    have r : (d.part flat i A).rest = 0 := funext₂ fun p k => by simp [Draw.part, d, coeff_zero]
    have e : d.store flat i A = empty := (if_pos hi).trans (congr (congr (congrArg Part.mk s) r) (congrArg flat r) :)
    exact (congrArg (Part.Passes ρ) e).mpr (empty_passes row)
/-- On each row on a ramp and for each set of at most `f` corrupt parties, the premises of `RampKey` and `UnforgeableRamp` hold together, at the
widths 7.2 and 1.475 and at those of K7 in `proofs/pingo-keys.md`, and the design is proper. -/
theorem ramp_met (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) :
    let K := rampOf ρ
    let Γ := design ρ (few_signers row) still Pair ((given (K.deal ρ flat) (AllPass ρ)).map Prod.swap)
    ∃ (U : Finset (Fin ρ.N)) (R Z t : ℝ), 0 < ρ.active ∧ C ⊆ U ∧ #U = ρ.f ∧ still.Fit ∧ K.Keeps ρ (7.2, 1.475) ∧
      K.Keeps ρ (√(7.2 ^ 2 - 2⁻¹ ^ 18), √(1.475 ^ 2 - 2⁻¹ ^ 18)) ∧ ((K.deal ρ flat).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧
      1 ≤ Z ∧ 0 ≤ t ∧ Lacks Γ C Z ∧ Tails Γ C t ∧ Γ.Proper C (K.handed flat U C) (given (K.deal ρ flat) (AllPass ρ)) := by
  intro K Γ
  have all := (rampRows.1 ρ row ramp).2.2.1
  have keep := all (7.2, 1.475) (by norm_num) le_rfl (by norm_num) le_rfl
  have some := ramp_passes row keep
  obtain ⟨first, rest⟩ := rampKey ρ (few_signers row) still K flat C _ row keep
  obtain ⟨U, hC, hU⟩ := first few
  refine ⟨U, _, _, 1, by have := (Coin.Proof.rowSizes.2 ρ row).active; omega, hC, hU, still_fit, keep,
    all _ (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num)) (Real.sqrt_pos.2 (by norm_num))
      (Real.sqrt_le_iff.2 (by norm_num)), mul_inv_cancel₀ ?_, ?_, zero_le_one, lacks (Γ := Γ) row few still_fit, tails,
    (rest U hC hU).1 still_fit some⟩
  · exact ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 (some.imp fun _ h => h.symm), mean_ind _ _ ▸ mean_ind_ne_top _ _⟩
  · exact le_add_of_nonneg_right (by positivity)

/-- The same numbers, with the variances of the noises 1% smaller and rounded up. -/
def narrower (K : Ramp) : Ramp := { K with noise := ((99 * K.noise.1 + 99) / 100, (99 * K.noise.2 + 99) / 100) }
/-- Control: narrower noise leaves the hidden sum under the width in both parts, so the premise fails. -/
theorem narrower_fails (row : ρ ∈ rows) (ramp : ρ.key = .ramp) : let K := narrower (rampOf ρ)
    (K.onRow ρ spread).1 < (1024 * 7.2) ^ 2 ∧ (K.onRow ρ spread).2 < (1024 * 1.475) ^ 2 ∧ ¬ K.Keeps ρ (7.2, 1.475) := by
  intro K
  have h : ∀ ρ ∈ rows, ρ.key = .ramp → let K := narrower (rampOf ρ)
      let p := precise ((ρ.N - ρ.f).choose (holders ρ)) ((ρ.N - ρ.f).choose K.s) ((holders ρ).choose K.s)
      (p K.piece.1 K.noise.1).1⁻¹ < (1024 * 7.2) ^ 2 ∧ (p K.piece.2 K.noise.2).1⁻¹ < (1024 * 1.475) ^ 2 := by decide +kernel
  obtain ⟨h1, h2⟩ := h ρ row ramp
  have h1 := (Rat.cast_lt (K := ℝ)).2 h1; have h2 := (Rat.cast_lt (K := ℝ)).2 h2
  rw [← spread_cast] at h1 h2
  push_cast at h1 h2
  exact ⟨h1, h2, fun k => (k.room.1.trans_lt h1).not_ge (by norm_num)⟩
/-- Control: if `T'` parties hand out their pieces, no piece stays hidden, and the key is a function of what is shown. -/
theorem many_give_key (row : ρ ∈ rows) (keep : K.Keeps ρ a) (shape : Shape) {U : Finset (Fin ρ.N)} (many : ρ.active ≤ #U) :
    ∀ d ∈ (K.deal ρ shape).support, d.2 = int (K.seen U d.1).1.total := by
  intro d hd
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hd
  have size := Coin.Proof.rowSizes.2 ρ row
  have := size.active; have := size.corrupt
  rw [seen_deal shape s keep.size (by omega) (by omega)]
  exact congrArg int (sum_congr rfl fun V _ => (if_neg fun h => by have := card_le_card h; rw [V.2] at this; omega).symm)
end Pingo.Witness
