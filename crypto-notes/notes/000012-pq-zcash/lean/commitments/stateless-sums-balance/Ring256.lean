import NegacyclicNorm
/-! The ring of Section D, with its lengths and its values at the roots of X^256 + 1. -/
open Finset Polynomial
namespace Ring256
set_option maxRecDepth 4000

noncomputable irreducible_def poly : ℤ[X] := X ^ 256 + 1
/-- R = Z[X]/(X^256 + 1) -/
abbrev R := AdjoinRoot poly
/-- the class of X -/
noncomputable abbrev x : R := AdjoinRoot.root _

instance : IsDomain R := by
  have h := (NegacyclicNormBound.ring_ok 8).1
  rwa [show (X ^ 2 ^ 8 + 1 : ℤ[X]) = poly by rw [poly_def]; norm_num] at h
theorem monic : poly.Monic := by rw [poly_def]; exact monic_X_pow_add_C 1 (by norm_num)
noncomputable def pb : PowerBasis ℤ R := AdjoinRoot.powerBasis' monic
theorem pb_dim : pb.dim = 256 := by rw [pb, AdjoinRoot.powerBasis'_dim, poly_def]; exact natDegree_X_pow_add_C (r := 1)
theorem x_pow : x ^ 256 = -1 := by
  have : eval₂ (AdjoinRoot.of poly) x (X ^ 256 + 1) = 0 := poly_def ▸ AdjoinRoot.eval₂_root poly
  rw [eval₂_add, eval₂_X_pow, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

/-- the basis 1, X, ..., X^255 -/
noncomputable def basis : Module.Basis (Fin 256) ℤ R := pb.basis.reindex (finCongr pb_dim)
theorem basis_apply (i : Fin 256) : basis i = x ^ (i : ℕ) := by simp [basis, pb]; rfl

/-- the coefficients of u -/
noncomputable def coef (u : R) (i : Fin 256) : ℤ := basis.repr u i
/-- |u|² -/
noncomputable def nsq (u : R) : ℤ := ∑ i, coef u i ^ 2
/-- |v|, the Euclidean norm of all the coefficients of a vector over R -/
noncomputable def len {ι : Type} [Fintype ι] (v : ι → R) : ℝ := √(∑ j, nsq (v j))
/-- rms(v) = |v| / √(dim v) -/
noncomputable def rms {ι : Type} [Fintype ι] (v : ι → R) : ℝ := len v / √(256 * Fintype.card ι)

/-- u(ζ) for a root ζ of X^256 + 1 -/
noncomputable def ev (ζ : ℂ) (h : ζ ^ 256 = -1) : R →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) ζ (by rw [poly_def]; simp [h])
/-- the spectral norm of c is at most Γ -/
def Spec (c : R) (Γ : ℝ) : Prop := ∀ ζ h, ‖ev ζ h c‖ ≤ Γ

theorem norm_root {ζ : ℂ} (h : ζ ^ 256 = -1) : ‖ζ‖ = 1 := by
  have := congrArg norm h; rw [norm_pow, norm_neg, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this

theorem coef_x_mul (c : R) (i : Fin 256) : |coef (x * c) (i + 1)| = |coef c i| := by
  have h : ∀ j : Fin 256, x * basis j = (if j = 255 then -1 else 1 : ℤ) • basis (j + 1) := fun j => by
    rw [basis_apply, basis_apply, ← pow_succ']; split_ifs with e
    · subst e; simpa using x_pow
    · rw [one_smul]; congr 1; omega
  conv_lhs => rw [← basis.sum_repr c]
  simp only [coef, mul_sum, mul_smul_comm, h, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, add_left_inj, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  split_ifs <;> simp

theorem nsq_nonneg (u : R) : 0 ≤ nsq u := sum_nonneg fun _ _ => sq_nonneg _
theorem nsq_eq_zero {u : R} (h : nsq u = 0) : u = 0 :=
  basis.repr.injective (Finsupp.ext fun i => by
    simpa [coef] using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h i (mem_univ i))

theorem norm_sq_le (c : R) : Algebra.norm ℤ c ^ 2 ≤ nsq c ^ 256 := by
  have := NegacyclicNormBound.norm_sq_le_pb pb (by rw [pb_dim]; exact x_pow) c
  rwa [show ∑ i, pb.basis.repr c i ^ 2 = nsq c from
    Fintype.sum_equiv (finCongr pb_dim) _ _ fun i => by simp [coef, basis], pb_dim] at this

theorem ev_eq (ζ h) (u : R) : ev ζ h u = ∑ i, (coef u i : ℂ) * ζ ^ (i : ℕ) := by
  conv_lhs => rw [← basis.sum_repr u]
  simp [map_sum, basis_apply, ev, coef]

/-! Parseval's identity over the roots ω^(2j+1), where ω = exp(2πi/512) -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))
theorem ω_prim : IsPrimitiveRoot ω 512 := Complex.isPrimitiveRoot_exp 512 (by norm_num)
theorem root_pow (j : ℕ) : (ω ^ (2 * j + 1)) ^ 256 = -1 := by
  have h : ω ^ 256 = -1 := (ω_prim.pow (by norm_num) (show 512 = 256 * 2 by norm_num)).eq_neg_one_of_two_right
  rw [← pow_mul, mul_comm, pow_mul, h]; exact Odd.neg_one_pow ⟨j, rfl⟩

theorem orth (a b : Fin 256) : ∑ j ∈ range 256, (ω ^ (2 * j + 1)) ^ (a : ℕ) * (starRingEnd ℂ) ((ω ^ (2 * j + 1)) ^ (b : ℕ))
    = if a = b then 256 else 0 := by
  have h0 : ω ≠ 0 := ω_prim.ne_zero (by norm_num)
  have hc : (starRingEnd ℂ) ω = ω⁻¹ := (Complex.inv_eq_conj (ω_prim.norm'_eq_one (by norm_num))).symm
  have e : ∀ j, (ω ^ (2 * j + 1)) ^ (a : ℕ) * (starRingEnd ℂ) ((ω ^ (2 * j + 1)) ^ (b : ℕ))
      = ω ^ ((a : ℤ) - b) * (ω ^ (2 * ((a : ℤ) - b))) ^ j := by
    intro j
    rw [map_pow, map_pow, hc]
    simp only [← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_neg, ← zpow_add₀ h0]
    congr 1; push_cast; ring
  simp only [e, ← mul_sum]
  split_ifs with h
  · simp [h]
  · have h1 : ω ^ (2 * ((a : ℤ) - b)) ≠ 1 := by
      rw [Ne, ω_prim.zpow_eq_one_iff_dvd]; intro hd; apply h; ext; omega
    rw [geom_sum_eq h1, ← zpow_natCast, ← zpow_mul,
      (ω_prim.zpow_eq_one_iff_dvd (2 * ((a : ℤ) - b) * (256 : ℕ))).2 ⟨(a : ℤ) - b, by push_cast; ring⟩]
    simp

theorem parseval (u : R) : ∑ j ∈ range 256, ‖ev _ (root_pow j) u‖ ^ 2 = 256 * nsq u := by
  have : ((∑ j ∈ range 256, ‖ev _ (root_pow j) u‖ ^ 2 : ℝ) : ℂ) = (256 * nsq u : ℝ) := by
    push_cast
    simp only [← Complex.mul_conj', ev_eq, map_sum, sum_mul_sum, map_mul, map_intCast]
    rw [sum_comm]
    simp only [fun a => sum_comm (s := range 256) (t := (univ : Finset (Fin 256))) (f := a)]
    simp only [mul_mul_mul_comm _ (_ ^ _), ← mul_sum, orth, nsq]
    simp [mul_sum, pow_two, mul_comm]
  exact_mod_cast this

theorem nsq_mul_le {c : R} {Γ : ℝ} (h : Spec c Γ) (u : R) : (nsq (c * u) : ℝ) ≤ Γ ^ 2 * nsq u := by
  have h1 := parseval (c * u)
  have h2 := parseval u
  have : ∑ j ∈ range 256, ‖ev _ (root_pow j) (c * u)‖ ^ 2 ≤ Γ ^ 2 * ∑ j ∈ range 256, ‖ev _ (root_pow j) u‖ ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun j _ => ?_
    rw [map_mul, norm_mul, mul_pow]; gcongr; exact h _ _
  nlinarith

theorem nsq_mul_eq {c : R} {t : ℝ} (h : ∀ ζ h, ‖ev ζ h c‖ ^ 2 = t) (u : R) : (nsq (c * u) : ℝ) = t * nsq u := by
  have h1 := parseval (c * u)
  simp only [map_mul, norm_mul, mul_pow, h, ← mul_sum, parseval] at h1
  linarith

theorem nsq_one : nsq 1 = 1 := by
  have := parseval 1
  simp at this; exact_mod_cast this

section
variable {ι : Type} [Fintype ι]
noncomputable def emb (v : ι → R) : EuclideanSpace ℝ (ι × Fin 256) := WithLp.toLp 2 fun p => (coef (v p.1) p.2 : ℝ)
theorem len_eq (v : ι → R) : len v = ‖emb v‖ := by
  rw [EuclideanSpace.norm_eq, len, Fintype.sum_prod_type]; simp [emb, nsq]
theorem len_sub (v w : ι → R) : len (v - w) ≤ len v + len w := by
  have : emb (v - w) = emb v - emb w := by ext p; simp [emb, coef]
  simp only [len_eq, this]; exact norm_sub_le _ _
theorem rms_sub {v w : ι → R} {a b : ℝ} (hv : rms v ≤ a) (hw : rms w ≤ b) : rms (v - w) ≤ a + b := by
  refine le_trans ?_ (add_le_add hv hw)
  rw [rms, rms, rms, ← add_div]; gcongr; exact len_sub v w
theorem rms_smul {c : R} {Γ a : ℝ} (h : Spec c Γ) {v : ι → R} (hv : rms v ≤ a) : rms (c • v) ≤ Γ * a := by
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans (h _ (root_pow 0))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hΓ)
  rw [rms, rms, ← mul_div_assoc]; gcongr
  rw [len, len, ← Real.sqrt_sq hΓ, ← Real.sqrt_mul (sq_nonneg _)]
  gcongr; push_cast; rw [mul_sum]; exact sum_le_sum fun j _ => nsq_mul_le h _
end

theorem rms_single (f : R) : rms ![f] = len ![f] / 16 := by
  rw [rms, show √(256 * (Fintype.card (Fin (Nat.succ 0)) : ℝ)) = 16 by
    rw [show (256 * (Fintype.card (Fin (Nat.succ 0)) : ℝ)) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

theorem Spec.sub {c c' : R} {Γ : ℝ} (h : Spec c Γ) (h' : Spec c' Γ) : Spec (c - c') (2 * Γ) := fun ζ hζ => by
  rw [map_sub]; linarith [norm_sub_le (ev ζ hζ c) (ev ζ hζ c'), h ζ hζ, h' ζ hζ]
end Ring256
#print axioms Ring256.parseval
#print axioms Ring256.rms_smul
