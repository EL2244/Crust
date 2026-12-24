import Sylvanite.Spec.Math.Projection.Main
/-!
The projection lemma with a mask: for long `s`, `R s + y` has a short lift with probability at most `2 ^ -lam`.
-/
namespace Sylvanite.Math.Projection
open Real Finset

section
variable {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {e : Ω → ℤ} {lam q B2 T2 : ℕ} {c x : ℚ}

/-- Let the number of rows, `lam`, `c` and `x` be `Valid`. If `‖s mod± q‖² ≥ B2`, `q² ≥ c² B2` and
`T2 ≤ x B2`, then for every mask `y`, with probability at most `2 ^ -lam` over `R` some integer vector
`z ≡ R s + y (mod q)` has `‖z‖² ≤ T2`. -/
theorem masked_projection (he : IsBin1 e) (hv : Valid (Fintype.card κ) lam c x) (hB : 0 < B2)
    (hq : c ^ 2 * B2 ≤ q ^ 2) (hT : T2 ≤ x * B2) (s : ι → ZMod q) (hs : (B2 : ℤ) ≤ normSq s)
    (y : κ → ZMod q) :
    prob (fun ρ : κ → ι → Ω => ∃ z : κ → ℤ,
        (∀ i, (z i : ZMod q) = project e ρ s y i) ∧ ∑ i, z i ^ 2 ≤ T2) ≤ ((2 : ℝ) ^ lam)⁻¹ := by
  obtain ⟨hc, t, μ, ht, hG, hx⟩ := hv
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hB' : (0 : ℝ) < B2 := by exact_mod_cast hB
  have hsq : √(B2 : ℝ) ^ 2 = B2 := sq_sqrt hB'.le
  have hq' : (c : ℝ) * √(B2 : ℝ) ≤ q := by
    refine le_of_sq_le_sq ?_ (Nat.cast_nonneg _)
    rw [mul_pow, hsq]; exact_mod_cast hq
  have : NeZero q := ⟨by
    have : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos hc' (sqrt_pos.2 hB')) hq'
    exact_mod_cast this.ne'⟩
  refine le_trans (prob_mono ?_) ((projection_bound he ht hc' hG (sqrt_pos.2 hB') hq' x s
    (by rw [hsq]; exact_mod_cast hs) y).trans hx)
  rintro ρ ⟨z, hz, hzT⟩
  have h1 := normSq_le_of_lift (q := q) z
  rw [show (fun i => (z i : ZMod q)) = project e ρ s y from funext hz] at h1
  have h2 : (normSq (project e ρ s y) : ℝ) ≤ T2 := by exact_mod_cast h1.trans hzT
  have h3 : (T2 : ℝ) ≤ x * B2 := by exact_mod_cast hT
  rw [hsq]; linarith

/-- `masked_projection` for the uniform `PMF`. -/
theorem masked_projection_pmf [Nonempty Ω] (he : IsBin1 e) (hv : Valid (Fintype.card κ) lam c x)
    (hB : 0 < B2) (hq : c ^ 2 * B2 ≤ q ^ 2) (hT : T2 ≤ x * B2) (s : ι → ZMod q)
    (hs : (B2 : ℤ) ≤ normSq s) (y : κ → ZMod q) :
    Pr (PMF.uniformOfFintype (κ → ι → Ω)) (fun ρ => ∃ z : κ → ℤ,
        (∀ i, (z i : ZMod q) = project e ρ s y i) ∧ ∑ i, z i ^ 2 ≤ T2) ≤ ((2 : ENNReal) ^ lam)⁻¹ := by
  rw [Pr_uniform_eq_prob]
  refine (ENNReal.ofReal_le_ofReal (masked_projection he hv hB hq hT s hs y)).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp

end

theorem Sound.projection_pmf {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Nonempty Ω] {e : Ω → ℤ} {lam q B2 T2 : ℕ}
    (h : Sound (Fintype.card κ) lam q B2 T2) (he : IsBin1 e) (s : ι → ZMod q)
    (hs : (B2 : ℤ) ≤ normSq s) (y : κ → ZMod q) :
    Pr (PMF.uniformOfFintype (κ → ι → Ω)) (fun ρ => ∃ z : κ → ℤ,
        (∀ i, (z i : ZMod q) = project e ρ s y i) ∧ ∑ i, z i ^ 2 ≤ T2) ≤ ((2 : ENNReal) ^ lam)⁻¹ := by
  obtain ⟨c, x, hv, hB, hq, hT⟩ := h
  exact masked_projection_pmf he hv hB hq hT s hs y

end Sylvanite.Math.Projection
