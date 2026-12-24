import Mathlib
/-! The norm of an element of Z[X]/(X^d + 1): a bound by its length, and the size of the quotient. -/
open Finset Polynomial
namespace NegacyclicNormBound
theorem hadamard {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    M.det ^ 2 ≤ ∏ j, ∑ i, M i j ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let w : Fin d → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 fun i => M i j
  have h := b.toBasis.orientation.abs_volumeForm_apply_le w
  rw [Orientation.volumeForm_robust _ b rfl, Module.Basis.det_apply] at h
  have e : b.toBasis.toMatrix w = M := by ext i j; simp [b, w, Module.Basis.toMatrix_apply]
  rw [e] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, ← prod_pow] at h2
  refine h2.trans (le_of_eq (prod_congr rfl fun j _ => ?_))
  rw [EuclideanSpace.real_norm_sq_eq]

variable {R : Type*} [CommRing R]

/-- basis closed under products up to sign -/
theorem norm_sq_le {d : ℕ} (b : Module.Basis (Fin d) ℤ R) (σ : Fin d → Equiv.Perm (Fin d))
    (ε : Fin d → Fin d → ℤ) (hε : ∀ j k, ε j k ^ 2 = 1) (h : ∀ j k, b k * b j = ε j k • b (σ j k))
    (c : R) : Algebra.norm ℤ c ^ 2 ≤ (∑ i, b.repr c i ^ 2) ^ d := by
  rw [Algebra.norm_eq_matrix_det b]
  have col : ∀ j, ∑ i, Algebra.leftMulMatrix b c i j ^ 2 = ∑ i, b.repr c i ^ 2 := by
    intro j
    rw [← Equiv.sum_comp (σ j)]
    refine sum_congr rfl fun k _ => ?_
    have : Algebra.leftMulMatrix b c (σ j k) j = b.repr c k * ε j k := by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      conv_lhs => rw [← b.sum_repr c, sum_mul]
      simp only [smul_mul_assoc, h, map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul]
      simp
    rw [this, mul_pow, hε, mul_one]
  have := hadamard ((Algebra.leftMulMatrix b c).map (Int.cast : ℤ → ℝ))
  rw [← Int.cast_det] at this
  simp only [Matrix.map_apply] at this
  have h2 : (Algebra.leftMulMatrix b c).det ^ 2 ≤ ∏ j, ∑ i, Algebra.leftMulMatrix b c i j ^ 2 := by
    exact_mod_cast this
  simpa [col] using h2

/-- negacyclic ring: Norm(c)² ≤ (‖c‖²)^d -/
theorem norm_sq_le_pb (pb : PowerBasis ℤ R) (h : pb.gen ^ pb.dim = -1) (c : R) :
    Algebra.norm ℤ c ^ 2 ≤ (∑ i, pb.basis.repr c i ^ 2) ^ pb.dim := by
  rcases Nat.eq_zero_or_pos pb.dim with h0 | h0
  · refine norm_sq_le pb.basis (fun _ => 1) (fun _ _ => 1) (by simp) (fun j => ?_) c
    exact absurd j.2 (by omega)
  have : NeZero pb.dim := ⟨h0.ne'⟩
  refine norm_sq_le pb.basis (fun j => Equiv.addRight j)
    (fun j k => (-1) ^ ((k.1 + j.1) / pb.dim)) (fun j k => ?_) (fun j k => ?_) c
  · rw [← pow_mul, mul_comm, pow_mul]; simp
  · simp only [PowerBasis.coe_basis, Equiv.coe_addRight, Fin.val_add, ← pow_add]
    conv_lhs => rw [← Nat.div_add_mod (k.1 + j.1) pb.dim, pow_add, pow_mul, h]
    simp

/-- Z[X]/(X^(2^k)+1) meets the hypotheses, in dimension 2^k -/
theorem ring_ok (k : ℕ) : IsDomain (AdjoinRoot (X ^ 2 ^ k + 1 : ℤ[X])) ∧
    ∃ pb : PowerBasis ℤ (AdjoinRoot (X ^ 2 ^ k + 1 : ℤ[X])), pb.dim = 2 ^ k ∧ pb.gen ^ pb.dim = -1 := by
  have e : (X ^ 2 ^ k + 1 : ℤ[X]) = cyclotomic (2 ^ (k + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [sum_range_succ, add_comm]
  have hm : (X ^ 2 ^ k + 1 : ℤ[X]).Monic := e ▸ cyclotomic.monic _ _
  have hd : (X ^ 2 ^ k + 1 : ℤ[X]).natDegree = 2 ^ k := by
    simp
  refine ⟨AdjoinRoot.isDomain_of_prime (e ▸ (cyclotomic.irreducible (by positivity)).prime),
    AdjoinRoot.powerBasis' hm, hd, ?_⟩
  have := AdjoinRoot.eval₂_root (X ^ 2 ^ k + 1 : ℤ[X])
  rw [eval₂_add, eval₂_X_pow, eval₂_one] at this
  rw [AdjoinRoot.powerBasis'_dim, hd, AdjoinRoot.powerBasis'_gen]
  exact eq_neg_of_add_eq_zero_left this

/-- R/g has |Norm g| elements -/
theorem card_quot [IsDomain R] {d : ℕ} (b : Module.Basis (Fin d) ℤ R) {g : R} (hg : g ≠ 0) :
    Nat.card (R ⧸ Ideal.span {g}) = (Algebra.norm ℤ g).natAbs := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have := Submodule.natAbs_det_basis_change b ((Ideal.span {g}).restrictScalars ℤ)
    (Ideal.basisSpanSingleton b hg)
  refine Eq.trans (Eq.symm this) ?_
  have e1 := b.det_comp (Algebra.lmul ℤ R g) b
  rw [b.det_self, mul_one] at e1
  rw [Algebra.norm_apply]
  refine congrArg Int.natAbs (Eq.trans (congrArg b.det ?_) e1)
  ext i; exact Ideal.basisSpanSingleton_apply b hg i
end NegacyclicNormBound
#print axioms NegacyclicNormBound.norm_sq_le_pb
#print axioms NegacyclicNormBound.card_quot
