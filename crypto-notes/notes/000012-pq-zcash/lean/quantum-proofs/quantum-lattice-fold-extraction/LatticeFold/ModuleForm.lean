import LatticeFold.Negacyclic
import LatticeFold.NormalForm
/-! Ring matrices as matrices of coefficients, the conjugate transpose, and Module-LWE. -/
open Finset Polynomial Matrix
noncomputable section
namespace LatticeFold
open Classical
variable {K : Type} [CommRing K] [Nontrivial K] {h : ℕ} [NeZero h] {ν μ : Type} [Fintype ν] [Fintype μ]

/-- The basis of powers of X. -/
def powers (K : Type) [CommRing K] [Nontrivial K] (h : ℕ) [NeZero h] : Module.Basis (Fin (2 * h)) K (Neg K h) :=
  (AdjoinRoot.powerBasis' (neg_monic K (NeZero.pos h))).basis.reindex (finCongr (natDegree_X_pow_add_C (r := 1)))
theorem powers_eq (i : Fin (2 * h)) : powers K h i = AdjoinRoot.root _ ^ (i : ℕ) := by simp [powers]; rfl
theorem root_pow : (AdjoinRoot.root _ : Neg K h) ^ (2 * h) = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ (2 * h) + 1 : K[X])
  rw [eval₂_add, eval₂_X_pow, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this
/-- X⁻¹ = −X^(d−1). -/
def xinv (K : Type) [CommRing K] (h : ℕ) : Neg K h := -AdjoinRoot.root _ ^ (2 * h - 1)
theorem root_xinv : AdjoinRoot.root _ * xinv K h = 1 := by
  have := NeZero.pos h
  rw [xinv, mul_neg, ← pow_succ', show 2 * h - 1 + 1 = 2 * h by omega, root_pow, neg_neg]
theorem xinv_pow : xinv K h ^ (2 * h) = -1 := by
  have := congrArg (· ^ (2 * h)) (root_xinv (K := K) (h := h))
  simp only [mul_pow, root_pow, one_pow] at this
  linear_combination -this
/-- Conjugation, X ↦ X⁻¹. -/
def bar : Neg K h →+* Neg K h :=
  AdjoinRoot.lift (AdjoinRoot.of _) (xinv K h) (by rw [eval₂_add, eval₂_X_pow, eval₂_one, xinv_pow, neg_add_cancel])
theorem bar_root : bar (AdjoinRoot.root _ : Neg K h) = xinv K h := AdjoinRoot.lift_root _
theorem bar_smul (c : K) (a : Neg K h) : bar (c • a) = c • bar a := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]; congr 1; exact AdjoinRoot.lift_of _
theorem bar_xinv : bar (xinv K h) = AdjoinRoot.root _ := by
  have a := congrArg bar (root_xinv (K := K) (h := h))
  rw [map_mul, bar_root, map_one] at a
  linear_combination (AdjoinRoot.root _) * a - bar (xinv K h) * root_xinv (K := K) (h := h)
theorem bar_bar (a : Neg K h) : bar (bar a) = a := by
  rw [← (powers K h).sum_repr a]
  simp only [map_sum, bar_smul, powers_eq, map_pow, bar_root, bar_xinv]
/-- The constant coefficient. -/
def const (a : Neg K h) : K := (powers K h).repr a ⟨0, by have := NeZero.pos h; omega⟩
theorem const_pow {k : ℕ} (hk : k < 2 * h) : const (AdjoinRoot.root _ ^ k : Neg K h) = if k = 0 then 1 else 0 := by
  rw [const, ← powers_eq ⟨k, hk⟩, Module.Basis.repr_self, Finsupp.single_apply]; simp [Fin.ext_iff]
theorem const_basis (i j : Fin (2 * h)) : const (bar (powers K h i) * powers K h j) = if i = j then 1 else 0 := by
  have u : ∀ k, xinv K h ^ k * AdjoinRoot.root _ ^ k = 1 := fun k => by rw [← mul_pow, mul_comm (xinv K h), root_xinv, one_pow]
  rw [powers_eq, powers_eq, map_pow, bar_root]
  rcases le_or_gt (i : ℕ) j with l | l
  · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le l
    rw [e, pow_add, ← mul_assoc, u, one_mul, const_pow (by omega)]
    exact if_congr ⟨fun z => Fin.ext (by omega), fun z => by have := congrArg Fin.val z; omega⟩ rfl rfl
  · have e : xinv K h ^ (i : ℕ) * AdjoinRoot.root _ ^ (j : ℕ) = -AdjoinRoot.root _ ^ (2 * h + j - i) := by
      have : (AdjoinRoot.root _ : Neg K h) ^ (i : ℕ) * AdjoinRoot.root _ ^ (2 * h + j - i) = -AdjoinRoot.root _ ^ (j : ℕ) := by
        rw [← pow_add, show (i : ℕ) + (2 * h + j - i) = 2 * h + j by omega, pow_add, root_pow, neg_one_mul]
      linear_combination xinv K h ^ (i : ℕ) * this - AdjoinRoot.root _ ^ (2 * h + j - i) * u i
    have c := const_pow (K := K) (h := h) (k := 2 * h + j - i) (by omega)
    rw [if_neg (by omega)] at c
    rw [e, if_neg fun z => by have := congrArg Fin.val z; omega, const, map_neg, Finsupp.neg_apply, neg_eq_zero]
    exact c
theorem coeff_eq (a : Neg K h) (i) : (powers K h).repr a i = const (bar (powers K h i) * a) := by
  conv_rhs => rw [← (powers K h).sum_repr a]
  have := const_basis (K := K) i
  simp only [const] at this ⊢
  simp only [mul_sum, mul_smul_comm, map_sum, _root_.map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, this,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
theorem const_bar (a : Neg K h) : const (bar a) = const a := by
  have z : powers K h ⟨0, by have := NeZero.pos h; omega⟩ = 1 := by rw [powers_eq, pow_zero]
  have := fun i => const_basis (K := K) (h := h) i ⟨0, by have := NeZero.pos h; omega⟩
  conv_lhs => rw [← (powers K h).sum_repr a]
  simp only [const, z, mul_one] at this ⊢
  simp only [map_sum, bar_smul, _root_.map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, this,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

/-- The coefficients of a vector over the ring. -/
def coef : (ν → Neg K h) ≃ (ν × Fin (2 * h) → K) :=
  (Equiv.piCongrRight fun _ => (powers K h).equivFun.toEquiv).trans (Equiv.curry _ _ _).symm
theorem coef_ap (v : ν → Neg K h) (k) : coef v k = (powers K h).repr (v k.1) k.2 := rfl
theorem coef_add (v w : ν → Neg K h) : coef (v + w) = coef v + coef w := by ext k; simp [coef_ap]
/-- The matrix of B on coefficients. -/
def cmat (B : Matrix ν μ (Neg K h)) : Matrix (ν × Fin (2 * h)) (μ × Fin (2 * h)) K :=
  Matrix.of fun i j => (powers K h).repr (B i.1 j.1 * powers K h j.2) i.2
/-- The conjugate transpose B*. -/
def adj (B : Matrix ν μ (Neg K h)) : Matrix μ ν (Neg K h) := Matrix.of fun j i => bar (B i j)
theorem cmat_mulVec (B : Matrix ν μ (Neg K h)) (v : μ → Neg K h) : cmat B *ᵥ coef v = coef (B *ᵥ v) := by
  ext k
  simp only [coef_ap, mulVec, dotProduct, cmat, of_apply, Fintype.sum_prod_type, map_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← (powers K h).sum_repr (v j)]
  simp only [mul_sum, mul_smul_comm, map_sum, _root_.map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem cmat_adj (B : Matrix ν μ (Neg K h)) : (cmat B)ᵀ = cmat (adj B) := by
  ext i j
  simp only [transpose_apply, cmat, adj, of_apply, coeff_eq]
  rw [← const_bar, map_mul, map_mul, bar_bar]; congr 1; ring
theorem adj_adj (B : Matrix ν μ (Neg K h)) : adj (adj B) = B := by ext i j; exact bar_bar _

variable {p : ℕ} [Fact p.Prime] [Fintype (Neg (ZMod p) h)]
/-- The advantage of the test D against Module-LWE: (C, Cs + ε) against (C, u), where the ring matrix C and u are
uniform, the secret has the weights wS, and the coefficients of ε are drawn from χ_σ. -/
def mlweAdv (wS : (ν → Neg (ZMod p) h) → ℝ) (σ : ℝ) (D : Matrix μ ν (Neg (ZMod p) h) → (μ → Neg (ZMod p) h) → ℝ) : ℝ :=
  |unif (fun C => mean wS fun s => mean (prodw (chiMod σ)) fun ε => D C (C *ᵥ s + coef.symm ε)) - unif fun C => unif (D C)|
theorem unif_equiv {α γ : Type} {_ : Fintype α} {_ : Fintype γ} (e : α ≃ γ) (f : γ → ℝ) : unif (fun a => f (e a)) = unif f := by
  rw [unif, unif, Equiv.sum_comp e f, Fintype.card_congr e]
theorem sum_eqv {α γ : Type} {_ : Fintype α} {_ : Fintype γ} (e : α ≃ γ) {f : α → ℝ} {g : γ → ℝ} (k : ∀ a, f a = g (e a)) :
    ∑ a, f a = ∑ c, g c := Fintype.sum_equiv e _ _ k
theorem module_core (wS : (ν → Neg (ZMod p) h) → ℝ) (σ : ℝ)
    (D : Matrix ν μ (Neg (ZMod p) h) → (μ × Fin (2 * h) → ZMod p) → ℝ) :
    lweAdv (flat _) cmat (fun s => wS (coef.symm s)) σ D = mlweAdv wS σ fun C u => D (adj C) (coef u) := by
  let e : Matrix ν μ (Neg (ZMod p) h) ≃ Matrix μ ν (Neg (ZMod p) h) := ⟨adj, adj, adj_adj, adj_adj⟩
  rw [lweAdv, lweReal, lweUnif, mean_flat, mean_flat, mlweAdv]
  refine congrArg abs (congrArg₂ _ ?_ ?_) <;> refine Eq.trans (congrArg unif (funext fun B => ?_)) (unif_equiv e _)
  · refine (sum_eqv coef fun s => ?_).symm
    simp only [e, Equiv.coe_fn_mk, adj_adj, Equiv.symm_apply_apply, cmat_adj, cmat_mulVec, coef_add, Equiv.apply_symm_apply]
    congr!
  · simp only [e, Equiv.coe_fn_mk, adj_adj]
    exact (unif_equiv coef (D B)).symm
end LatticeFold
