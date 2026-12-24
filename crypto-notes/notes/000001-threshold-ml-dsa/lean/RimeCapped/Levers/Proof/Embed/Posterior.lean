import RimeCapped.Levers.Statement.Bound
import RimeCapped.Proof.Embed.Rounded
/-! # The piece given its noisy copy

Given the copy V, a Gaussian piece on the grid around σ² y is exactly the grid Gaussian of variance σ̂² around σ̂² (y + V). -/
noncomputable section
namespace RimeCapped.Levers.Embed
open Classical MeasureTheory ProbabilityTheory Real Finset Common Common.Gauss RimeCapped.Embed
open JointTest (around)
open Pingo.Game.Ramp (measurable_around)
open scoped ENNReal
variable (ρ : Row)
/-- The centre 2^10 σ² y of a piece before the copy shows, the centre 2^10 σ̂² (y + V) after it, and the widths 2^10 σ̂, in steps of the grid. -/
def start (y : Centre) : Centre := (fun i => 1024 * (ρ.σ1 ^ 2 * y.1 i), fun i => 1024 * (ρ.σ2 ^ 2 * y.2 i))
def centre (y V : Centre) : Centre :=
  (fun i => 1024 * (kept ρ.σ1 ρ.pool1 * (y.1 i + V.1 i)), fun i => 1024 * (kept ρ.σ2 ρ.pool2 * (y.2 i + V.2 i)))
def widths : ℝ × ℝ := (1024 * √(kept ρ.σ1 ρ.pool1), 1024 * √(kept ρ.σ2 ρ.pool2))
theorem measurable_centre (y : Centre) : Measurable (centre ρ y) := by unfold centre; fun_prop
theorem measurable_noisy (x : Centre) : Measurable (noisy ρ x) := by unfold noisy; fun_prop
variable {ρ}
/-- The vector √Π ω. -/
def stretch (ρ : Row) (ω : Centre) : Centre := (√ρ.pool1 • ω.1, √ρ.pool2 • ω.2)
theorem bayes (s1 : 0 < ρ.σ1) (s2 : 0 < ρ.σ2) (p1 : 0 ≤ ρ.pool1) (p2 : 0 ≤ ρ.pool2) (y ω : Centre) : ∃ z, ∀ x,
    around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y) x * (tilt (stretch ρ (real x)).1 ω.1 * tilt (stretch ρ (real x)).2 ω.2) =
      z * around (widths ρ) (centre ρ y (stretch ρ ω)) x := by
  obtain ⟨z1, h1⟩ := bayes_part s1 p1 y.1 ω.1
  obtain ⟨z2, h2⟩ := bayes_part s2 p2 y.2 ω.2
  refine ⟨z1 * z2, fun x => ?_⟩
  rw [around, around, indep₂_apply, indep₂_apply, mul_mul_mul_comm, mul_mul_mul_comm z1]
  simp only [stretch, real, start, centre, widths, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2]
/-- **The posterior of a piece.** -/
theorem posterior (s1 : 0 < ρ.σ1) (s2 : 0 < ρ.σ2) (p1 : 0 ≤ ρ.pool1) (p2 : 0 ≤ ρ.pool2) (y : Centre) (F : Centre → Pair → ℝ≥0∞)
    (hF : ∀ x, Measurable (F · x)) :
    (mean (around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y)) fun x => ∫⁻ ω, F (noisy ρ (real x) ω) x ∂standard) =
      mean (around (1024 * ρ.σ1, 1024 * ρ.σ2) (start ρ y)) fun x =>
        ∫⁻ ω, mean (around (widths ρ) (centre ρ y (noisy ρ (real x) ω))) (F (noisy ρ (real x) ω)) ∂standard := by
  have hS : Measurable (stretch ρ) := by unfold stretch; fun_prop
  have e (x ω : Centre) : noisy ρ x ω = stretch ρ (stretch ρ x + ω) := by
    simp only [noisy, stretch, Prod.fst_add, Prod.snd_add, smul_add, smul_smul, mul_self_sqrt p1, mul_self_sqrt p2]
  have w1 : (widths ρ).1 ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.2 (kept_pos s1 p1)).ne'
  have w2 : (widths ρ).2 ≠ 0 := mul_ne_zero (by norm_num) (sqrt_pos.2 (kept_pos s2 p2)).ne'
  refine resample standard _ (fun x ω => noisy ρ (real x) ω) (fun x ω => tilt (stretch ρ (real x)).1 ω.1 * tilt (stretch ρ (real x)).2 ω.2)
    (fun x => (measurable_tilt₁ _).mul (measurable_tilt₂ _)) hS (measurable_centre ρ y) (measurable_around w1 w2) (fun x G hG => ?_)
    (bayes s1 s2 p1 p2 y) F hF
  simp only [e]
  exact shift_standard _ (hG.comp hS)
end RimeCapped.Levers.Embed
