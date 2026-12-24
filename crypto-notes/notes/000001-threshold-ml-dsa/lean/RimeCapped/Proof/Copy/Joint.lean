import RimeCapped.Proof.Copy.Split
import RimeCapped.Proof.Copy.Lift
import RimeCapped.Proof.Copy.Pool
/-! # Opening and closing a slot, in both parts -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Row
open scoped ENNReal MatrixOrder
variable {ρ : Row} {κ : Choice} {b : Books ρ} {ℓ : ℕ}

section
variable {A B Z W : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f₁ g₁ : A → A → Z} {f₂ g₂ : B → B → W} {G : Z × W → ℝ≥0∞}
/-- The lift with no weights. -/
theorem lift_plain (hf₁ : Measurable (uncurry f₁)) (hg₁ : Measurable (uncurry g₁)) (hf₂ : Measurable (uncurry f₂))
    (hg₂ : Measurable (uncurry g₂))
    (h₁ : ∀ G : Z → ℝ≥0∞, Measurable G → ∫⁻ ξ, ∫⁻ ω, G (f₁ ξ ω) ∂μ ∂μ = ∫⁻ ξ, ∫⁻ ω, G (g₁ ξ ω) ∂μ ∂μ)
    (h₂ : ∀ G : W → ℝ≥0∞, Measurable G → ∫⁻ ξ, ∫⁻ ω, G (f₂ ξ ω) ∂ν ∂ν = ∫⁻ ξ, ∫⁻ ω, G (g₂ ξ ω) ∂ν ∂ν) (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (f₁ ξ.1 ω.1, f₂ ξ.2 ω.2) ∂μ.prod ν ∂μ.prod ν = ∫⁻ ξ, ∫⁻ ω, G (g₁ ξ.1 ω.1, g₂ ξ.2 ω.2) ∂μ.prod ν ∂μ.prod ν := by
  simpa using lift_two (μ := μ) (ν := ν) (w₁ := fun _ _ => 1) (w₂ := fun _ _ => 1) (c₁ := 1) (c₂ := 1) measurable_const hf₁ hg₁
    measurable_const hf₂ hg₂ (by simpa using h₁) (by simpa using h₂) hG
end

section
variable {n : ℕ} (S S' : Square n) (x : Vec n ℝ) (X : Part ρ n) (b : Books ρ)
theorem measurable_joined : Measurable (uncurry fun ξ ω => noised S x ξ + noised S' x ω) :=
  ((measurable_noised S x).comp measurable_fst).add ((measurable_noised S' x).comp measurable_snd)
theorem measurable_first : Measurable (uncurry fun ξ (_ : Vec n ℝ) => noised S x ξ) := (measurable_noised S x).comp measurable_fst
theorem measurable_paired : Measurable (uncurry fun ξ ω => (noised S x ξ, noised S' x ω)) :=
  (measurable_noised S x).prodMap (measurable_noised S' x)
theorem Part.measurable_parted :
    Measurable (uncurry fun ξ ω => (noised S x ξ - X.split b (noised S x ξ) ω, X.split b (noised S x ξ) ω)) :=
  have m := (measurable_noised S x).comp (measurable_fst (β := Vec n ℝ))
  (m.sub (X.measurable_split b m measurable_snd)).prodMk (X.measurable_split b m measurable_snd)
end

/-- Precisions add, in both parts. -/
theorem add_joint {S₁ S₁' : Square 5} {S₂ S₂' : Square 6} (h₁ : S₁.PosSemidef) (h₁' : S₁'.PosSemidef) (h₂ : S₂.PosSemidef)
    (h₂' : S₂'.PosSemidef) (x : Centre) {G : Centre → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G ((noised S₁ x.1 ξ.1, noised S₂ x.2 ξ.2) + (noised S₁' x.1 ω.1, noised S₂' x.2 ω.2)) ∂standard ∂standard =
      ∫⁻ ξ, G (noised (S₁ + S₁') x.1 ξ.1, noised (S₂ + S₂') x.2 ξ.2) ∂standard := by
  have := lift_plain (μ := normal 5 1) (ν := normal 6 1) (measurable_joined S₁ S₁' x.1) (measurable_first (S₁ + S₁') x.1)
    (measurable_joined S₂ S₂' x.2) (measurable_first (S₂ + S₂') x.2)
    (fun G hG => by simp only [lintegral_const, measure_univ, mul_one]; exact add_law h₁ h₁' x.1 hG)
    (fun G hG => by simp only [lintegral_const, measure_univ, mul_one]; exact add_law h₂ h₂' x.2 hG) hG
  simp only [lintegral_const, measure_univ, mul_one] at this
  simp only [Prod.mk_add_mk]
  exact this
theorem open_joint (F : Fit ρ κ) (hb : ∀ ℓ ∈ b.slots, ℓ < b.next) (h : b.Holds 1) (x : Centre) {G : Centre × Centre → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (poolOf x b ξ - splitOf b (poolOf x b ξ) ω, splitOf b (poolOf x b ξ) ω) ∂standard ∂standard =
      ∫⁻ ξ, ∫⁻ ω, G (poolOf x (b.opened 1) ξ, slotOf ρ x ω) ∂standard ∂standard := by
  rw [Books.holds_iff, Nat.cast_one, one_mul, one_mul] at h
  have := lift_plain (μ := normal 5 1) (ν := normal 6 1) (G := fun v => G ((v.1.1, v.2.1), v.1.2, v.2.2))
    ((part1 ρ).measurable_parted ((part1 ρ).left b) x.1 b) (measurable_paired ((part1 ρ).left b - (part1 ρ).p • 1) ((part1 ρ).p • 1) x.1)
    ((part2 ρ).measurable_parted ((part2 ρ).left b) x.2 b) (measurable_paired ((part2 ρ).left b - (part2 ρ).p • 1) ((part2 ρ).p • 1) x.2)
    (fun G hG => Part.split_law F.part1 h.1 x.1 hG) (fun G hG => Part.split_law F.part2 h.2 x.2 hG)
    (hG.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  simp only [poolOf, splitOf, slotOf, Prod.mk_sub_mk, Part.left_opened _ hb, Nat.cast_one, one_mul]
  exact this
theorem close_joint (F : Fit ρ κ) (h : b.Holds 0) (hℓ : ℓ ∈ b.slots) (x : Centre) {G : Centre → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (poolOf x b ξ + slotOf ρ x ω) ∂standard ∂standard = ∫⁻ ξ, G (poolOf x (b.closed {ℓ}) ξ) ∂standard := by
  rw [Books.holds_zero] at h
  simp only [poolOf, slotOf, Part.left_closed _ hℓ]
  exact add_joint h.1 (PosSemidef.one.smul F.part1.p_nonneg) h.2 (PosSemidef.one.smul F.part2.p_nonneg) x hG
end RimeCapped
