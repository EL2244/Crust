import Graupel.Seeded.Witness.Scheme
import Graupel.Seeded.Proof.Noise
/-! # The bound of Lemma 1 of proofs/graupel-seeded.md is reached, its figures, and controls -/
noncomputable section
namespace Graupel.Seeded.Witness
open Common Classical Finset Polynomial MeasureTheory ProbabilityTheory
variable {N f : ℕ}

/-- At `N = 3f + 1` with guaranteed output the degree is `f`, so the ratio of Lemma 1 is `C(N, f)`. -/
theorem degree_forced {e : ℕ} (h1 : f ≤ e) (h2 : e + f + 1 ≤ 3 * f + 1 - f) : e = f := by omega
theorem ratios : [1, 2, 3, 4, 5, 6, 8].map (fun f => (3 * f + 1).choose f / f.choose f) =
    [4, 21, 120, 715, 4368, 27132, 1081575] := by
  simp only [List.map, Nat.choose_self, Nat.div_one, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- A fair coin. -/
def fair : Measure Bool := (unif Bool).toMeasure
instance : IsProbabilityMeasure fair := PMF.toMeasure.isProbabilityMeasure _
/-- The sign 1 or -1, placed on the polynomial that vanishes on `B`. -/
def signed (B : Finset (Fin N)) (b : Bool) : Fin 1 → (ZMod q)[X] := fun _ => C (if b then 1 else -1) * g q B
theorem form_signed (B : Finset (Fin N)) (b : Bool) : form 1 (signed B b) = if b then 1 else -1 := by
  have h1 : (1 : ZMod q).valMinAbs = 1 := by decide +kernel
  have h2 : (-1 : ZMod q).valMinAbs = -1 := by decide +kernel
  cases b <;> simp [form, signed, valueAt, g_zero, h1, h2]
theorem large_q (hN : N ≤ 128) : Large N q := large_prime (by norm_num [q]) (by simp only [q]; omega)
theorem signed_placed (hN : N ≤ 128) (B : Finset (Fin N)) (b a) :
    (signed B b a).natDegree ≤ #B ∧ ∀ i ∈ B, (signed B b a).eval (place i) = 0 :=
  ⟨(natDegree_C_mul_le _ _).trans (g_natDegree B), fun i hi => by simp [signed, g_mem (large_q hN) hi]⟩
theorem variance_sign : Var[fun b => if b then (1 : ℝ) else -1; fair] = 1 := by
  rw [variance_eq_sub (MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1
    (.of_forall fun b => by cases b <;> simp)), fair, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp

/-- The sets of `f` parties. -/
abbrev Sets (N f : ℕ) := {B : Finset (Fin N) // #B = f}
/-- The bound of Lemma 1 is reached at `e = f`. One independent sign for each set of `f` parties meets the premises with `v = 1`,
and the sum has variance `C(N, f)`. -/
theorem noise_tight (hN : N ≤ 128) :
    let μ := Measure.pi fun _ : Sets N f => fair
    let c := fun (B : Sets N f) (ω : Sets N f → Bool) => signed B.1 (ω B)
    Large N q ∧ (∀ k ω a, (c k ω a).natDegree ≤ f ∧ ∀ i ∈ k.1, (c k ω a).eval (place i) = 0) ∧
      (∀ k, Measurable fun ω => form 1 (c k ω)) ∧ iIndepFun (fun k ω => form 1 (c k ω)) μ ∧
      (∀ C : Finset (Fin N), #C = f → 1 ≤ Var[fun ω => ∑ k with C ⊆ k.1, form 1 (c k ω); μ]) ∧
      Var[fun ω => ∑ k, form 1 (c k ω); μ] = N.choose f := by
  intro μ c
  have hm : ∀ k, Measurable fun ω => form 1 (c k ω) := fun k => measurable_of_finite _
  have hi : iIndepFun (fun k ω => form 1 (c k ω)) μ :=
    iIndepFun_pi (X := fun (B : Sets N f) b => form 1 (signed B.1 b)) fun _ => (measurable_of_finite _).aemeasurable
  have hv : ∀ k, Var[fun ω => form 1 (c k ω); μ] = 1 := fun k => by
    simp only [c, form_signed]
    exact ((measurePreserving_eval (fun _ : Sets N f => fair) k).variance_fun_comp
      (f := fun b => if b then (1 : ℝ) else -1) (measurable_of_finite _).aemeasurable).trans variance_sign
  have split := variance_terms hm (fun k ω => abs_form_le 1 (c k ω)) hi
  refine ⟨large_q hN, fun k ω a => ⟨(signed_placed hN k.1 _ a).1.trans k.2.le, (signed_placed hN k.1 _ a).2⟩, hm, hi, fun C hC => ?_, ?_⟩
  · rw [split]
    simp only [hv, sum_const, nsmul_eq_mul, mul_one, Nat.one_le_cast]
    exact card_pos.2 ⟨⟨C, hC⟩, by simp⟩
  · rw [split]
    simp [hv]

/-- Control for Lemma 1: on a polynomial of degree 4, one sign is hidden from all four parties, and the variance is 1 and not 4. -/
theorem high_degree :
    let c := fun (_ : Unit) b => signed (univ : Finset (Fin 4)) b
    (∀ k ω a, ∀ i ∈ (univ : Finset (Fin 4)), (c k ω a).eval (place i) = 0) ∧ iIndepFun (fun k ω => form 1 (c k ω)) fair ∧
      (∀ C : Finset (Fin 4), #C = 1 → 1 ≤ Var[fun ω => ∑ k with C ⊆ univ, form 1 (c k ω); fair]) ∧
      ¬ (1 : ℝ) * (4 : ℕ).choose 1 ≤ (1 : ℕ).choose 1 * Var[fun ω => ∑ k, form 1 (c k ω); fair] := by
  intro c
  refine ⟨fun _ ω a => (signed_placed (by norm_num) _ ω a).2, iIndepFun.of_subsingleton, fun C _ => ?_, ?_⟩
  all_goals simp [c, form_signed, variance_sign]

/-- Control for Lemma 1: four signs from one coin. Each party lacks one term of variance 1, and the terms cancel. -/
theorem dependent :
    let c := fun (k : Fin 4) b => signed {k} (if k < 2 then b else !b)
    (∀ k ω a, (c k ω a).natDegree ≤ 1 ∧ ∀ i ∈ ({k} : Finset (Fin 4)), (c k ω a).eval (place i) = 0) ∧
      (∀ C : Finset (Fin 4), #C = 1 → 1 ≤ Var[fun ω => ∑ k with C ⊆ {k}, form 1 (c k ω); fair]) ∧
      Var[fun ω => ∑ k, form 1 (c k ω); fair] = 0 := by
  intro c
  refine ⟨fun k ω a => signed_placed (by norm_num) {k} _ a, fun C hC => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hC
    have : ({k | ({i} : Finset (Fin 4)) ⊆ {k}} : Finset (Fin 4)) = {i} := by ext k; simp [eq_comm]
    simp only [this, sum_singleton, c, form_signed]
    by_cases h : i < 2
    · simp [h, variance_sign]
    · have : (fun b : Bool => if (if i < 2 then b else !b) = true then (1 : ℝ) else -1) =
          fun b : Bool => -if b then (1 : ℝ) else -1 := by funext b; cases b <;> simp [h]
      rw [this, variance_fun_neg, variance_sign]
  · have : (fun ω => ∑ k, form 1 (c k ω)) = 0 := by
      funext b
      cases b <;> simp [c, form_signed, Fin.sum_univ_four]
    rw [this, variance_zero]
end Graupel.Seeded.Witness
