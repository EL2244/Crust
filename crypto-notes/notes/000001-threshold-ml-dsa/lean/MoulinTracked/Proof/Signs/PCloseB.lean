import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.AsmSpec
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {P : Type} [Fintype P] {𝔄 : Type} [Fintype 𝔄]

noncomputable def s0G (n a2 : ℕ) (ρ0 : ℝ) (c : StepC) (η μ mc : ℝ) (ns : ℕ) (t : ℕ → P → ℝ)
    (d : ℕ → ℝ) (z Qa R : ℝ) : ℝ :=
  1 + d 0 + (a2 + 2) * (n * (((1 + η) * c.m2c + mc) * z) + (1 + 2 * ∑ π, t ns π) * d ns) +
      (a2 + 2) * (a2 + 1) / 2 *
        ((Qa + R * (1 + Dsh (∑ π, t 0 π) μ 0) *
            (n * (((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c) * z))) *
            (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2 +
          ∑ i ∈ range ns, d i * (1 + ∑ π, t (i + 1) π) *
            Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 *
            (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2)

noncomputable def epsG (n : ℕ) (c : StepC) (η μ eb : ℝ) (ns : ℕ) (t : ℕ → P → ℝ) (Wc : ℕ → ℝ)
    (θ : ℕ → ℕ) (tt : P → ℝ) (dns z : ℝ) : ℝ :=
  (1 + η) * ((1 + μ + 2 * ∑ π, t ns π) * dns +
        (∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
      n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * z))

section
variable (n a2 : ℕ) (ρ0 : ℝ) (c : StepC) (η μ mc : ℝ) (ns : ℕ) (t : ℕ → P → ℝ) (R : ℝ)

noncomputable def s0Cz : ℝ :=
  (a2 + 2) * (n * ((1 + η) * c.m2c + mc)) + (a2 + 2) * (a2 + 1) / 2 *
    (R * (1 + Dsh (∑ π, t 0 π) μ 0) * (n * ((1 + η) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * η * c.m2c))) *
    (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2
noncomputable def s0Cq : ℝ :=
  (a2 + 2) * (a2 + 1) / 2 * (1 + Dsh (∑ π, t 0 π) μ (η + n * mc)) ^ a2
noncomputable def s0Cw (i : ℕ) : ℝ :=
  (a2 + 2) * (a2 + 1) / 2 * ((1 + ∑ π, t (i + 1) π) *
    Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 * (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2)

lemma s0G_aff (d : ℕ → ℝ) (z Qa : ℝ) :
    s0G n a2 ρ0 c η μ mc ns t d z Qa R = 1 + d 0 + s0Cz n a2 ρ0 c η μ mc t R * z +
      (a2 + 2) * (1 + 2 * ∑ π, t ns π) * d ns + s0Cq n a2 η μ mc t * Qa +
      ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d i := by
  have hs : (a2 + 2) * (a2 + 1) / 2 * ∑ i ∈ range ns, d i * (1 + ∑ π, t (i + 1) π) *
      Dsh (∑ π, t (i + 1) π) μ (η + n * mc) ^ 2 * (1 + Dsh (∑ π, t (i + 1) π) μ (η + n * mc)) ^ a2 =
      ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by unfold s0Cw; ring
  unfold s0G s0Cz s0Cq
  linear_combination hs

lemma s0G_E (u : 𝔄 → ℝ) (hu : ∑ x, u x = 1) (d : 𝔄 → ℕ → ℝ) (z Qa : 𝔄 → ℝ) :
    ∑ x, u x * s0G n a2 ρ0 c η μ mc ns t (d x) (z x) (Qa x) R =
      s0G n a2 ρ0 c η μ mc ns t (fun i => ∑ x, u x * d x i) (∑ x, u x * z x) (∑ x, u x * Qa x) R := by
  simp only [s0G_aff]
  have e : ∀ x, u x * (1 + d x 0 + s0Cz n a2 ρ0 c η μ mc t R * z x +
      (a2 + 2) * (1 + 2 * ∑ π, t ns π) * d x ns + s0Cq n a2 η μ mc t * Qa x +
      ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d x i) =
      u x + u x * d x 0 + s0Cz n a2 ρ0 c η μ mc t R * (u x * z x) +
      (a2 + 2) * (1 + 2 * ∑ π, t ns π) * (u x * d x ns) + s0Cq n a2 η μ mc t * (u x * Qa x) +
      ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * (u x * d x i) := fun x => by
    have h : u x * ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d x i =
        ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * (u x * d x i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    linear_combination h
  simp only [e, sum_add_distrib, ← mul_sum, hu]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [mul_sum]

lemma s0G_mono {d d' : ℕ → ℝ} {z z' Qa Qa' : ℝ} (hz : z ≤ z') (hQ : Qa ≤ Qa')
    (hd : ∀ i ≤ ns, d i ≤ d' i) (cz : 0 ≤ s0Cz n a2 ρ0 c η μ mc t R) (cq : 0 ≤ s0Cq n a2 η μ mc t)
    (cns : 0 ≤ 1 + 2 * ∑ π, t ns π) (cw : ∀ i < ns, 0 ≤ s0Cw n a2 η μ mc t i) :
    s0G n a2 ρ0 c η μ mc ns t d z Qa R ≤ s0G n a2 ρ0 c η μ mc ns t d' z' Qa' R := by
  rw [s0G_aff, s0G_aff]
  have h1 := hd 0 (Nat.zero_le _)
  have h2 := mul_le_mul_of_nonneg_left hz cz
  have h3 := mul_le_mul_of_nonneg_left (hd ns le_rfl)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (a2 : ℝ) + 2) cns)
  have h4 := mul_le_mul_of_nonneg_left hQ cq
  have h5 : ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d i ≤ ∑ i ∈ range ns, s0Cw n a2 η μ mc t i * d' i :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i (mem_range.1 hi).le) (cw i (mem_range.1 hi))
  linarith

end

lemma epsG_E (u : 𝔄 → ℝ) (hu : ∑ x, u x = 1) (n : ℕ) (c : StepC) (η μ eb : ℝ) (ns : ℕ)
    (t : ℕ → P → ℝ) (Wc : ℕ → ℝ) (θ : ℕ → ℕ) (tt : P → ℝ) (dns z : 𝔄 → ℝ) :
    ∑ x, u x * epsG n c η μ eb ns t Wc θ tt (dns x) (z x) =
      epsG n c η μ eb ns t Wc θ tt (∑ x, u x * dns x) (∑ x, u x * z x) := by
  unfold epsG
  have e : ∀ x, u x * ((1 + η) * ((1 + μ + 2 * ∑ π, t ns π) * dns x +
        (∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
      n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π) + c.m2t * z x))) =
      (1 + η) * (1 + μ + 2 * ∑ π, t ns π) * (u x * dns x) +
      ((1 + η) * ((∑ π, t ns π) * (eb ^ ((θ ns + 1) * (θ ns + 2) / 2) / Wc ns ^ θ ns)) +
        n * ((1 + η) * (c.m1t * (1 + μ + ∑ π, tt π)))) * u x +
      n * (1 + η) * c.m2t * (u x * z x) := fun x => by ring
  simp only [e, sum_add_distrib, ← mul_sum, hu]
  ring

lemma epsG_mono (n : ℕ) (c : StepC) (η μ eb : ℝ) (ns : ℕ) (t : ℕ → P → ℝ) (Wc : ℕ → ℝ)
    (θ : ℕ → ℕ) (tt : P → ℝ) {dns dns' z z' : ℝ} (hd : dns ≤ dns') (hz : z ≤ z') (hη : 0 ≤ 1 + η)
    (cns : 0 ≤ 1 + μ + 2 * ∑ π, t ns π) (cm : 0 ≤ c.m2t) :
    epsG n c η μ eb ns t Wc θ tt dns z ≤ epsG n c η μ eb ns t Wc θ tt dns' z' := by
  unfold epsG
  have h1 := mul_le_mul_of_nonneg_left hd cns
  have h2 := mul_le_mul_of_nonneg_left hz cm
  have h3 := mul_le_mul_of_nonneg_left h1 hη
  have h4 := mul_le_mul_of_nonneg_left h2 hη
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

end MoulinTracked.Proof.Signs
