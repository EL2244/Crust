import Common.Ladder.Proof.Soft
import Common.HintMlwe.Proof.Covariance
import Common.Tools.Ring
/-! # The exact posterior of a Gaussian secret given Gaussian hints -/
noncomputable section
namespace Common.Ladder
open Classical Finset Matrix Common.Lattice Common.Gauss
open scoped ENNReal

/-- Drawing the secret anew from its posterior keeps the joint distribution. -/
theorem resample {α β : Type} (χ : PMF α) (f : α → PMF β) (post : β → PMF α)
    (h : ∀ s y, χ s * f s y = (χ.bind f) y * post y s) (Φ : α → β → ℝ≥0∞) :
    mean χ (fun s => mean (f s) (Φ s)) = mean (χ.bind f) fun y => mean (post y) (Φ · y) := by
  simp only [mean, ← ENNReal.tsum_mul_left, ← mul_assoc, h]
  exact ENNReal.tsum_comm
theorem both_apply {α β : Type} (p : PMF α) (p' : PMF β) (x : α × β) :
    (do pure (← p, ← p') : PMF (α × β)) x = p x.1 * p' x.2 := by
  rw [← mean_ind_eq, mean_bind', ← mean_ind_eq p, ← mean_ind_eq p', ← mean_mul_const]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_bind', ← mean_mul]
  exact congrArg _ (funext fun b => by rw [mean_pure', ← ind_and]; exact ind_congr Prod.ext_iff)
theorem hint_apply (ν : PMF Pair) (s : Pair) (y : Hint) : (do
      let o ← unif Out; let r ← ν
      pure (o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2) : PMF Hint) y =
    unif Out y.1 * ν (y.2.1 - scale (sampleInBall y.1) s.1, y.2.2 - scale (sampleInBall y.1) s.2) := by
  generalize unif Out = u
  rw [← mean_ind_eq, mean_bind', ← mean_ind_eq u, ← mean_ind_eq ν, ← mean_mul_const]
  refine congrArg _ (funext fun o => ?_)
  rw [mean_bind', ← mean_mul]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_pure', ← ind_and]
  refine ind_congr ⟨fun e => ?_, fun ⟨e, e'⟩ => ?_⟩
  · subst e; simp
  · subst e' e; simp

variable {N n : ℕ} {π σ B : ℝ} (o : Fin N → Out)
theorem form_precision (x : Vec n ℝ) :
    form (precision n π σ o) x = 1 / π ^ 2 * (x ⬝ᵥ x) + 1 / σ ^ 2 * (stack n o *ᵥ x ⬝ᵥ stack n o *ᵥ x) := by
  rw [precision, form_add, form_smul, form_smul, form_one, form, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
theorem precision_pd (hπ : π ≠ 0) : PD (precision n π σ o) := by
  refine ⟨(isSymm_one.smul _).add (IsSymm.smul (by rw [IsSymm, transpose_mul, transpose_transpose]) _), fun x hx => ?_⟩
  rw [form_precision]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (dot_self_pos hx))
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_self_nonneg _))
theorem exponent (hπ : π ≠ 0) (z : Fin N → Vec n ℤ) : ∃ κ : ℝ, ∀ s : Vec n ℤ,
    ∑ k, (s k : ℝ) ^ 2 / π ^ 2 + ∑ i, ∑ k, ((z i - scale (sampleInBall (o i)) s) k : ℝ) ^ 2 / σ ^ 2 =
      form (precision n π σ o) (fun k => s k - centre n π σ o z k) + κ := by
  let zr : Fin N × Fin (n * 256) → ℝ := fun p => z p.1 p.2
  refine ⟨1 / σ ^ 2 * (zr ⬝ᵥ zr) - form (precision n π σ o) (centre n π σ o z), fun s => ?_⟩
  let sr : Vec n ℝ := fun k => s k
  have hP := precision_pd (n := n) (σ := σ) o hπ
  have hc : precision n π σ o *ᵥ centre n π σ o z = (1 / σ ^ 2) • ((stack n o)ᵀ *ᵥ zr) := by
    rw [centre, mulVec_mulVec, mul_nonsing_inv _ hP.isUnit_det, one_mulVec]
  have e1 : ∑ k, (s k : ℝ) ^ 2 / π ^ 2 = 1 / π ^ 2 * (sr ⬝ᵥ sr) := by
    rw [← sum_div, div_eq_inv_mul, ← one_div]; simp only [dotProduct, ← sq, sr]
  have e2 : ∑ i, ∑ k, ((z i - scale (sampleInBall (o i)) s) k : ℝ) ^ 2 / σ ^ 2 =
      1 / σ ^ 2 * ((zr - stack n o *ᵥ sr) ⬝ᵥ (zr - stack n o *ᵥ sr)) := by
    rw [dotProduct, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, Gauss.stack_mulVec, Int.cast_sub, cast_scale]
    simp only [zr, sr]; ring
  have e3 : zr ⬝ᵥ stack n o *ᵥ sr = sr ⬝ᵥ (stack n o)ᵀ *ᵥ zr := by
    rw [dotProduct_mulVec sr, vecMul_transpose, dotProduct_comm]
  change _ = form _ (sr - centre n π σ o z) + _
  rw [e1, e2, form_diff hP.symm, hc, form_precision o sr]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm (stack n o *ᵥ sr) zr, e3]
  ring
theorem gauss_prod {ι : Type} [Fintype ι] {a : ℝ} (ha : a ≠ 0) (x : ι → ℤ) :
    ∏ k, gauss a 0 (x k) = .ofReal (Real.exp (-(∑ k, (x k : ℝ) ^ 2 / a ^ 2) / 2) * (theta a 0)⁻¹ ^ Fintype.card ι) := by
  simp only [gauss_apply ha]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg (rho_pos _ _).le (theta_pos' ha _).le]
  rw [prod_div_distrib, prod_const, card_univ, div_eq_mul_inv, ← inv_pow]
  simp only [rho, ← Real.exp_sum]
  congr 3
  rw [← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun k _ => by rw [sub_zero]; ring
/-- On one part, the joint mass of secret and hints is a function of the hints times the posterior weight. -/
theorem part_mass (hπ : π ≠ 0) (hσ : σ ≠ 0) (z : Fin N → Vec n ℤ) : ∃ g : ℝ≥0∞, g ≠ 0 ∧ ∀ s : Vec n ℤ,
    (∏ k, gauss π 0 (s k)) * ∏ i, ∏ k, gauss σ 0 ((z i - scale (sampleInBall (o i)) s) k) =
      g * wt (precision n π σ o) (centre n π σ o z) s := by
  obtain ⟨κ, hκ⟩ := exponent (σ := σ) o hπ z
  have t1 := theta_pos' hπ 0
  have t2 := theta_pos' hσ 0
  refine ⟨.ofReal (Real.exp (-κ / 2) * ((theta π 0)⁻¹ ^ Fintype.card (Fin (n * 256)) *
    (theta σ 0)⁻¹ ^ Fintype.card (Fin N × Fin (n * 256)))), (ENNReal.ofReal_pos.2 (by positivity)).ne', fun s => ?_⟩
  rw [← Fintype.prod_prod_type' (f := fun i k => gauss σ 0 ((z i - scale (sampleInBall (o i)) s) k)), gauss_prod hπ,
    gauss_prod hσ, Fintype.sum_prod_type, wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm, ← Real.exp_add, mul_right_comm (Real.exp (-κ / 2)), ← Real.exp_add]
  congr 3
  linarith [hκ s]

namespace Hinting
variable (H : Hinting)
/-- The posterior of one part, and of the pair. -/
def post₁ (h : Fin H.N → Hint) := gaussMat (precision 5 H.π₁ H.σ₁ fun i => (h i).1)
  (centre 5 H.π₁ H.σ₁ (fun i => (h i).1) fun i => (h i).2.1)
def post₂ (h : Fin H.N → Hint) := gaussMat (precision 6 H.π₂ H.σ₂ fun i => (h i).1)
  (centre 6 H.π₂ H.σ₂ (fun i => (h i).1) fun i => (h i).2.2)
def post (h : Fin H.N → Hint) : PMF Pair := do pure (← H.post₁ h, ← H.post₂ h)
/-- The distribution of the hints. -/
def seen : PMF (Fin H.N → Hint) := H.secret.bind (hintsOf H.N H.noise)
theorem weights {α β γ : Type} {χ : PMF (α × β)} {f : α × β → PMF γ} {y : γ} {g : ℝ≥0∞} {w₁ : α → ℝ≥0∞} {w₂ : β → ℝ≥0∞}
    (g0 : g ≠ 0) (h1 : tsum w₁ ≠ 0) (h2 : tsum w₂ ≠ 0) (h : ∀ s, χ s * f s y = g * (w₁ s.1 * w₂ s.2)) :
    tsum w₁ ≠ ⊤ ∧ tsum w₂ ≠ ⊤ ∧ ∀ s, χ s * f s y = (χ.bind f) y * (w₁ s.1 / tsum w₁ * (w₂ s.2 / tsum w₂)) := by
  have e : (χ.bind f) y = g * (tsum w₁ * tsum w₂) := by
    rw [PMF.bind_apply, tsum_congr h, ENNReal.tsum_mul_left, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    simp only [ENNReal.tsum_mul_left]
  have t := (χ.bind f).apply_ne_top y
  rw [e] at t
  have t1 : tsum w₁ ≠ ⊤ := fun a => t (by rw [a, ENNReal.top_mul h2, ENNReal.mul_top g0])
  have t2 : tsum w₂ ≠ ⊤ := fun a => t (by rw [a, ENNReal.mul_top h1, ENNReal.mul_top g0])
  refine ⟨t1, t2, fun s => ?_⟩
  rw [h, e, mul_assoc, mul_mul_mul_comm, ENNReal.mul_div_cancel h1 t1, ENNReal.mul_div_cancel h2 t2]
theorem posterior (p1 : H.π₁ ≠ 0) (p2 : H.π₂ ≠ 0) (s1 : H.σ₁ ≠ 0) (s2 : H.σ₂ ≠ 0) (h : Fin H.N → Hint) :
    lattice (precision 5 H.π₁ H.σ₁ fun i => (h i).1) (centre 5 H.π₁ H.σ₁ (fun i => (h i).1) fun i => (h i).2.1) ≠ ⊤ ∧
    lattice (precision 6 H.π₂ H.σ₂ fun i => (h i).1) (centre 6 H.π₂ H.σ₂ (fun i => (h i).1) fun i => (h i).2.2) ≠ ⊤ ∧
    ∀ s, H.secret s * hintsOf H.N H.noise s h = H.seen h * H.post h s := by
  obtain ⟨g1, g10, e1⟩ := part_mass (n := 5) (fun i => (h i).1) p1 s1 fun i => (h i).2.1
  obtain ⟨g2, g20, e2⟩ := part_mass (n := 6) (fun i => (h i).1) p2 s2 fun i => (h i).2.2
  have u0 : ∏ i, unif Out (h i).1 ≠ 0 := prod_ne_zero_iff.2 fun i _ => (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)
  unfold post post₁ post₂ seen
  generalize precision 5 H.π₁ H.σ₁ (fun i => (h i).1) = P1, precision 6 H.π₂ H.σ₂ (fun i => (h i).1) = P2,
    centre 5 H.π₁ H.σ₁ (fun i => (h i).1) (fun i => (h i).2.1) = c1,
    centre 6 H.π₂ H.σ₂ (fun i => (h i).1) (fun i => (h i).2.2) = c2 at e1 e2 ⊢
  obtain ⟨t1, t2, e⟩ := weights (χ := H.secret) (f := hintsOf H.N H.noise) (y := h) (w₁ := wt P1 c1) (w₂ := wt P2 c2)
    (mul_ne_zero u0 (mul_ne_zero g10 g20)) (lattice_ne_zero P1 c1) (lattice_ne_zero P2 c2) fun s => by
      rw [hintsOf, each_apply]
      simp only [hint_apply, gauss₂_apply, prod_mul_distrib]
      rw [mul_assoc (∏ i, unif Out (h i).1), mul_mul_mul_comm g1, ← e1, ← e2]
      ring
  rw [← lattice_eq] at t1 t2
  refine ⟨t1, t2, fun s => ?_⟩
  rw [e, both_apply, gaussMat_apply t1, gaussMat_apply t2, lattice_eq, lattice_eq]
end Hinting
end Common.Ladder
