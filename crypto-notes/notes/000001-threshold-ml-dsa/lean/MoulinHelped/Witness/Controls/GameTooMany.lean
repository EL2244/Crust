import MoulinHelped.Witness.Controls.GameFour
import MoulinHelped.Witness.Controls.GamePass
import MoulinHelped.Witness.Controls.GameSmall
open Shared.Gauss Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem right_at (σ : (U4 G4).σ) (h1 : σ.1 = none) (h2 : σ.2 = false) :
    worthC own true ρ0 (μ4 false (·.redraw ρ0) 0) (pay4 G4) A4 σ = 1 := by
  obtain ⟨L, hL, hT⟩ := worth_form false (·.redraw ρ0) 0 σ
  have hL1 : L = fun _ => 1 := funext fun T => by
    obtain ⟨w, m, k, a, κ, h, hsp, hk, hκ, hLT⟩ := hT T
    rw [hLT]; exact pass_right h hsp _ (fun _ => lineOf_self _) hk hκ σ h1 h2
  rw [hL, hL1]; exact Tool.Hyb.avg_const _ _

theorem wrong_at (σ : (U4 G4).σ) (h1 : σ.1 = none) (h2 : σ.2 = false) :
    worthC own true ρ0 (μ4 true (·.redraw ρ0) 1) (pay4 G4) A4 σ ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  obtain ⟨L, hL, hT⟩ := worth_form true (·.redraw ρ0) 1 σ
  rw [hL]
  calc avg (unif (Table G4)) L ≤ avg (unif (Table G4)) fun _ => (Fintype.card Fp : ℝ≥0∞)⁻¹ :=
        Tool.Hyb.avg_mono _ fun T => by
          obtain ⟨w, m, k, a, κ, h, hsp, hk, -, hLT⟩ := hT T
          rw [hLT]; exact pass_wrong h hsp _ (fun _ => lineOf_self _) hk σ h1 h2
    _ = _ := Tool.Hyb.avg_const _ _

theorem tooMany_fails : ¬ OpensC (okC true) own true := by
  intro h
  have h' := h G4 Fp ρ0 (U4 G4) (pay4 G4) A4 ((none, false) : (U4 G4).σ) admits4.1 (fits0 G4 (small_of G4 (by decide))) (above4 G4)
  have key : (1 : ℝ≥0∞) ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ + (G4.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) :=
    calc (1 : ℝ≥0∞) = _ := (right_at ((none, false) : (U4 G4).σ) rfl rfl).symm
      _ ≤ _ := h'
      _ ≤ _ := add_le_add (wrong_at ((none, false) : (U4 G4).σ) rfl rfl) le_rfl
  exact absurd key (not_le.2 small_lt)

theorem tooManyGame_of (opens : EarlyOpenings) : TooManyGame := ⟨opensC_iff'.2 opens, tooMany_fails⟩
end MoulinHelped.Ablation.Game
