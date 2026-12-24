import RimeCapped.Levers.Proof.Copy.Split
import RimeCapped.Proof.Copy.Joint
import RimeCapped.Levers.Proof.Copy.Pool
/-! # Opening and closing a slot, in both parts -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open scoped ENNReal MatrixOrder
variable {ρ : Row} {κ : Choice} {b : Books ρ} {ℓ : ℕ}

theorem Part.measurable_parted {n : ℕ} (X : Part ρ n) (S : Square n) (x : Vec n ℝ) (b : Books ρ) :
    Measurable (uncurry fun ξ ω => (noised S x ξ - X.split b (noised S x ξ) ω, X.split b (noised S x ξ) ω)) :=
  have m := (measurable_noised S x).comp (measurable_fst (β := Vec n ℝ))
  (m.sub (X.measurable_split b m measurable_snd)).prodMk (X.measurable_split b m measurable_snd)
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
end RimeCapped.Levers
