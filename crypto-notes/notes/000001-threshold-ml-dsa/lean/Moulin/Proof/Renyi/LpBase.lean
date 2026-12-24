import Moulin.Proof.Renyi.HermOrth
import Moulin.Proof.Renyi.LpSpec

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma nrm_nonneg (p : ℝ) (g : α → ℝ) : 0 ≤ nrm μ p g :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma nrm_eq_lpNorm {p : ℝ} (hp : 0 < p) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    nrm μ p g = lpNorm g (ENNReal.ofReal p) μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, nrm, one_div]
  simp [Real.norm_eq_abs]

lemma nrm_even {n : ℕ} (hn : Even n) (g : α → ℝ) :
    nrm μ n g = (∫ x, g x ^ n ∂μ) ^ (1 / (n : ℝ)) := by
  unfold nrm
  congr 2
  funext x
  rw [Real.rpow_natCast, hn.pow_abs]

lemma nrm_pow_nat {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) (g : α → ℝ) :
    nrm μ n g ^ n = ∫ x, g x ^ n ∂μ := by
  rw [nrm_even hn, one_div, Real.rpow_inv_natCast_pow (integral_nonneg fun x => hn.pow_nonneg _) hn0]

namespace AllMom

variable {f g : α → ℝ}

lemma memLp (hf : AllMom μ f) (p : ℝ) : MemLp f (ENNReal.ofReal p) μ := hf _ ENNReal.ofReal_ne_top

lemma aesm (hf : AllMom μ f) : AEStronglyMeasurable f μ := (hf 1 ENNReal.one_ne_top).aestronglyMeasurable

lemma integrable (hf : AllMom μ f) : Integrable f μ :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

lemma const [IsFiniteMeasure μ] (c : ℝ) : AllMom μ fun _ => c := fun _ _ => memLp_const c

lemma add (hf : AllMom μ f) (hg : AllMom μ g) : AllMom μ fun x => f x + g x :=
  fun p hp => (hf p hp).add (hg p hp)

lemma sub (hf : AllMom μ f) (hg : AllMom μ g) : AllMom μ fun x => f x - g x :=
  fun p hp => (hf p hp).sub (hg p hp)

lemma const_mul (hf : AllMom μ f) (c : ℝ) : AllMom μ fun x => c * f x :=
  fun p hp => (hf p hp).const_mul c

lemma mul (hf : AllMom μ f) (hg : AllMom μ g) : AllMom μ fun x => f x * g x := by
  intro p hp
  have h2 : 2 * p ≠ ⊤ := ENNReal.mul_ne_top (by simp) hp
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← add_mul, ENNReal.inv_two_add_inv_two,
      one_mul]⟩
  exact MemLp.mul' (hf _ h2) (hg _ h2)

lemma pow [IsFiniteMeasure μ] (hf : AllMom μ f) (n : ℕ) : AllMom μ fun x => f x ^ n := by
  induction n with
  | zero => simpa using const (μ := μ) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma sum {κ : Type*} (s : Finset κ) {F : κ → α → ℝ} (hF : ∀ i ∈ s, AllMom μ (F i)) :
    AllMom μ fun x => ∑ i ∈ s, F i x :=
  fun p hp => memLp_finsetSum s fun i hi => hF i hi p hp

end AllMom

lemma allMom_h (k : ℕ) : AllMom γ1 (h k) := by
  intro p hp
  lift p to ℝ≥0 using hp
  exact (herm_hmem k p).2

lemma nrm_const_mul {p : ℝ} (hp : 0 < p) (c : ℝ) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    nrm μ p (fun x => c * g x) = |c| * nrm μ p g := by
  rw [nrm_eq_lpNorm hp (hg.const_mul c), nrm_eq_lpNorm hp hg]
  have := lpNorm_const_smul (p := ENNReal.ofReal p) c g μ
  simpa [Pi.smul_def, Real.norm_eq_abs] using this

lemma nrm_const [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (c : ℝ) :
    nrm μ p (fun _ => c) = |c| := by
  unfold nrm
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

lemma nrm_sum_le {p : ℝ} (hp : 1 ≤ p) {κ : Type*} (s : Finset κ) {F : κ → α → ℝ}
    (hF : ∀ i ∈ s, MemLp (F i) (ENNReal.ofReal p) μ) :
    nrm μ p (fun x => ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, nrm μ p (F i) := by
  have hp0 : 0 < p := by linarith
  rw [nrm_eq_lpNorm hp0 (memLp_finsetSum s hF).aestronglyMeasurable,
    Finset.sum_congr rfl fun i hi => nrm_eq_lpNorm hp0 (hF i hi).aestronglyMeasurable]
  have := lpNorm_sum_le hF (by simpa using hp)
  convert this using 2
  funext x; simp

lemma nrm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    nrm μ p (fun x => f x + g x) ≤ nrm μ p f + nrm μ p g := by
  have hp0 : 0 < p := by linarith
  rw [nrm_eq_lpNorm hp0 (g := fun x => f x + g x) (hf.add hg).aestronglyMeasurable, nrm_eq_lpNorm hp0 hf.aestronglyMeasurable,
    nrm_eq_lpNorm hp0 hg.aestronglyMeasurable]
  exact lpNorm_add_le hf (by simpa using hp)

lemma measurable_h (k : ℕ) : Measurable (h k) := by
  unfold h He
  exact ((Polynomial.continuous_aeval _).measurable).div_const _

end Moulin.Proof.Renyi
