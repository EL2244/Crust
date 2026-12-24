import Sylvanite.Spec.Oracle
/-!
# Discrete Gaussians, the smoothing error of ℤ and the tail bound for s1(R M)

Widths follow the lattice convention: width s means weight exp(-π x² / s²).
-/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators

/-- The Gaussian weight exp(-π x); x is a squared, scaled length. -/
noncomputable def rho (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-Real.pi * x))

open Classical in
/-- The law proportional to w. If the total weight is 0 or ∞ it is a point mass at 0. -/
noncomputable def weighted {α : Type*} [Zero α] (w : α → ℝ≥0∞) : PMF α :=
  if h : ∑' a, w a ≠ 0 ∧ ∑' a, w a ≠ ∞ then PMF.normalize w h.1 h.2 else PMF.pure 0

theorem tsum_pi_prod {ι : Type} [Fintype ι] {α : ι → Type*} (f : ∀ i, α i → ℝ≥0∞) :
    ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a := by
  revert α
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {α : ι → Type _}
    (f : ∀ i, α i → ℝ≥0∞), ∑' x : ∀ i, α i, ∏ i, f i (x i) = ∏ i, ∑' a, f i a) ?_ ?_ ?_ ι
  · intro ι κ _ e ih α f
    let _ : Fintype ι := Fintype.ofEquiv κ e.symm
    rw [← (Equiv.piCongrLeft α e).tsum_eq, ← e.prod_comp, ← ih (fun i => f (e i))]
    refine tsum_congr fun x => ?_
    rw [← e.prod_comp]; simp
  · intro α f; simp
  · intro ι _ ih α f
    rw [← (Equiv.piOptionEquivProd (β := α)).symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option,
      ← ih (fun i => f (some i)), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp [Fintype.prod_option]

/-- Independent samples, one from each P i. -/
noncomputable def piPMF {ι : Type} [Fintype ι] {α : ι → Type*} (P : ∀ i, PMF (α i)) :
    PMF (∀ i, α i) :=
  ⟨fun x => ∏ i, P i (x i), by
    have h := tsum_pi_prod fun i => (P i : α i → ℝ≥0∞)
    simp only [PMF.tsum_coe, Finset.prod_const_one] at h
    exact h ▸ ENNReal.summable.hasSum⟩

@[simp] theorem piPMF_apply {ι : Type} [Fintype ι] {α : ι → Type*} (P : ∀ i, PMF (α i))
    (x : ∀ i, α i) : piPMF P x = ∏ i, P i (x i) := rfl

/-- Discrete Gaussian on ℤ^ι with width s i and centre c i in coordinate i. -/
noncomputable def dGaussVec {ι : Type*} [Fintype ι] (s c : ι → ℝ) : PMF (ι → ℤ) :=
  weighted fun x => rho (∑ i, (x i - c i) ^ 2 / s i ^ 2)

/-- The smoothing error of ℤ at width η: 2 ∑_{j ≥ 1} exp(-π η² j²). -/
noncomputable def eps1 (η : ℝ) : ℝ :=
  2 * ∑' j : ℕ, Real.exp (-Real.pi * η ^ 2 * ((j : ℝ) + 1) ^ 2)

/-- The tail bound for s1(R M): ∏_{i<k} (J + 2i)(F² + 2i s²) / (2 (1 + 2i) u²). -/
noncomputable def binTail (J k : ℕ) (F2 s2 u2 : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, ((J + 2 * i) * (F2 + 2 * i * s2) / (2 * (1 + 2 * i) * u2))

end Sylvanite.Privacy
