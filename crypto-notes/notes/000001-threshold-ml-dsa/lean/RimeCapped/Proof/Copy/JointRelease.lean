import RimeCapped.Proof.Copy.Release
import RimeCapped.Proof.Copy.Lift
import RimeCapped.Proof.Copy.Split
import RimeCapped.Proof.Copy.Pool
import RimeCapped.Proof.Prices.Cosets
/-! # A release, in both parts -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Row
open scoped ENNReal MatrixOrder
variable {ρ : Row} {κ : Choice} {b : Books ρ} {ℓ : ℕ} {c : Challenge}

/-- What is left of a slot after a response on (I, c). -/
def restOf (I : Places ρ.m) (c : Challenge) (x ω : Centre) : Centre :=
  (noised ((part1 ρ).p • 1 - (part1 ρ).charge I c) x.1 ω.1, noised ((part2 ρ).p • 1 - (part2 ρ).charge I c) x.2 ω.2)
theorem ofReal_bell (V y : Centre) :
    ENNReal.ofReal (bell V y) = .ofReal (∏ i, dens (V.1 i) (y.1 i)) * .ofReal (∏ p, dens (V.2 p) (y.2 p)) :=
  ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg _ _)
theorem Part.measurable_rest {n : ℕ} (X : Part ρ n) (x u : Vec n ℝ) :
    Measurable (uncurry fun ω _ : Vec n ℝ => noised (X.p • 1) x ω - u) := ((measurable_noised _ x).comp measurable_fst).sub_const u
theorem Part.measurable_seen {n : ℕ} (X : Part ρ n) (c : Challenge) (x φ w : Vec n ℝ) (z : Vec n ℤ) :
    Measurable (uncurry fun ω ω' : Vec n ℝ => ENNReal.ofReal (∏ i, dens (w i) (z i - X.centre c φ (noised (X.p • 1) x ω) ω' i))) :=
  X.measurable_weight c φ w z ((measurable_noised _ x).comp measurable_fst) measurable_snd

theorem release_slot (F : Fit ρ κ) (hc : Peak ρ.P c) (I : Places ρ.m) (x φ : Centre) (z : Pair) {G : Centre → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ ω', .ofReal (bell (lowered ρ.η I) (cast z - centreOf ρ c φ (slotOf ρ x ω) ω')) *
      G (slotOf ρ x ω - usedOf I c φ z) ∂standard ∂standard =
    .ofReal (bell (lowered 0 I) (cast z - (turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ))) * ∫⁻ ω, G (restOf I c x ω) ∂standard := by
  have := lift_one ((part1 ρ).measurable_seen c x.1 φ.1 (fun i => (part1 ρ).var I i - (part1 ρ).D) z.1)
    ((part1 ρ).measurable_rest x.1 _) (measurable_noised _ x.1)
    ((part2 ρ).measurable_seen c x.2 φ.2 (fun i => (part2 ρ).var I i - (part2 ρ).D) z.2) ((part2 ρ).measurable_rest x.2 _)
    (measurable_noised _ x.2) (fun _ => Part.release_law F.part1 hc I x.1 φ.1 z.1) (fun _ => Part.release_law F.part2 hc I x.2 φ.2 z.2) hG
  have e1 : lowered ρ.η I = (fun i => (part1 ρ).var I i - (part1 ρ).D, fun i => (part2 ρ).var I i - (part2 ρ).D) :=
    Prod.ext (funext fun _ => one_sub_mul _ _) rfl
  have e0 : lowered 0 I = ((part1 ρ).var I, (part2 ρ).var I) := by simp [lowered, part1, part2]
  have e2 : turn 1 1 c φ = (scale c φ.1, scale c φ.2) := by simp [turn]
  simp only [e1, e0, e2, ofReal_bell]
  exact this

theorem join_rest (F : Fit ρ κ) (h : b.Holds 0) (hℓ : ℓ ∈ b.slots) (hc : Peak ρ.P c) (I : Places ρ.m) (x : Centre)
    {G : Centre → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, G (poolOf x b ξ + restOf I c x ω) ∂standard ∂standard = ∫⁻ ξ, G (poolOf x (b.answered ℓ I c) ξ) ∂standard := by
  have m {n : ℕ} (S S' : Square n) (y : Vec n ℝ) : Measurable (uncurry fun ξ ω => noised S y ξ + noised S' y ω) :=
    ((measurable_noised _ y).comp measurable_fst).add ((measurable_noised _ y).comp measurable_snd)
  have law {n : ℕ} {S S' : Square n} (hS : S.PosSemidef) (hS' : S'.PosSemidef) (y : Vec n ℝ) (G : Vec n ℝ → ℝ≥0∞) (hG : Measurable G) :
      ∫⁻ ξ, ∫⁻ ω, 1 * G (noised S y ξ + noised S' y ω) ∂normal n 1 ∂normal n 1 = 1 * ∫⁻ ξ, G (noised (S + S') y ξ) ∂normal n 1 := by
    simp only [one_mul]; exact add_law hS hS' y hG
  rw [Books.holds_zero] at h
  have := lift_one (w₁ := fun _ _ => 1) (w₂ := fun _ _ => 1) measurable_const (m _ _ x.1) (measurable_noised _ x.1) measurable_const
    (m _ _ x.2) (measurable_noised _ x.2) (law h.1 (F.part1.rest_psd hc I) x.1) (law h.2 (F.part2.rest_psd hc I) x.2) hG
  simp only [one_mul, ← Part.left_answered _ hℓ] at this
  exact this

theorem release_joint (F : Fit ρ κ) (h : b.Holds 0) (hℓ : ℓ ∈ b.slots) {c : Challenge} (hc : Peak ρ.P c) (I : Places ρ.m)
    (x φ : Centre) (z : Pair) {G : Centre → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, ∫⁻ ω, ∫⁻ ω', .ofReal (bell (lowered ρ.η I) (cast z - centreOf ρ c φ (slotOf ρ x ω) ω')) *
      G (poolOf x b ξ + slotOf ρ x ω - usedOf I c φ z) ∂standard ∂standard ∂standard =
    .ofReal (bell (lowered 0 I) (cast z - (turn ρ.υ1 ρ.υ2 c x - turn 1 1 c φ))) *
      ∫⁻ ξ, G (poolOf x (b.answered ℓ I c) ξ) ∂standard := by
  simp only [add_sub_assoc]
  rw [lintegral_congr fun ξ => release_slot F hc I x φ z (G := fun W => G (poolOf x b ξ + W)) (hG.comp (measurable_const_add _)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, join_rest F h hℓ hc I x hG]
end RimeCapped
