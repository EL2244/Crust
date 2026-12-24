import Sylvanite.Spec.Lemmas.Math.Privacy.Embed
import Sylvanite.Spec.Ring
import Sylvanite.Proof.Math.Privacy.Defs
/-!
# Complex embeddings of ℤ[X]/(X^N + 1)

Parseval's identity, and bounds at every embedding imply operator and Frobenius bounds.
-/

namespace Sylvanite.Privacy

open Complex Sylvanite.Neg Matrix
open scoped BigOperators ComplexConjugate

variable {N : ℕ}

@[simp] theorem emb_x (w : ℂ) (hw : w ^ N = -1) : emb w hw (x ℤ N) = w := by
  simp [evalAt, x]

theorem emb_ofCoeff (w : ℂ) (hw : w ^ N = -1) (c : Fin N → ℤ) :
    emb w hw (ofCoeff c) = ∑ i, (c i : ℂ) * w ^ (i : ℕ) := by
  change emb w hw (∑ i, c i • x ℤ N ^ (i : ℕ)) = _
  simp [map_sum]

theorem emb_eq_sum [NeZero N] (w : ℂ) (hw : w ^ N = -1) (a : Neg ℤ N) :
    emb w hw a = ∑ i, ((coeff a i : ℤ) : ℂ) * w ^ (i : ℕ) := by
  conv_lhs => rw [← ofCoeff_coeff a]
  exact emb_ofCoeff w hw _

theorem norm_root [NeZero N] {w : ℂ} (hw : w ^ N = -1) : ‖w‖ = 1 := by
  have h : ‖w‖ ^ N = 1 := by rw [← norm_pow, hw]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N)).1 h

/-- The root exp(iπ(2k+1)/N) of X^N + 1. -/
noncomputable def root (N : ℕ) (k : ℕ) : ℂ := exp (Real.pi * I * (2 * k + 1) / N)

theorem root_eq (k : ℕ) : root N k = root N 0 * exp (2 * Real.pi * I / N) ^ k := by
  rw [root, root, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring

theorem root_pow [NeZero N] (k : ℕ) : root N k ^ N = -1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [root, ← exp_nat_mul,
    show (N : ℂ) * (Real.pi * I * (2 * k + 1) / N) = (k : ℕ) * (2 * Real.pi * I) + Real.pi * I by
      field_simp,
    exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

theorem exists_root [NeZero N] {w : ℂ} (hw : w ^ N = -1) : ∃ k : Fin N, w = root N k := by
  have h0 : root N 0 ≠ 0 := exp_ne_zero _
  have h : (w / root N 0) ^ N = 1 := by rw [div_pow, hw, root_pow]; simp
  obtain ⟨k, hk, e⟩ := (isPrimitiveRoot_exp N (NeZero.ne N)).eq_pow_of_pow_eq_one h
  exact ⟨⟨k, hk⟩, by rw [root_eq, e]; field_simp⟩

theorem sum_root_pow [NeZero N] (i j : Fin N) :
    ∑ k : Fin N, root N k ^ (i : ℕ) * conj (root N k) ^ (j : ℕ) = if i = j then (N : ℂ) else 0 := by
  have hc : ∀ {w : ℂ}, ‖w‖ = 1 → w * conj w = 1 := fun h => by
    rw [mul_conj, normSq_eq_norm_sq, h]; simp
  split_ifs with h
  · subst h
    simp [← mul_pow, hc (norm_root (root_pow _))]
  · set ω : ℂ := exp (2 * Real.pi * I / N) with hω
    have hp : IsPrimitiveRoot ω N := isPrimitiveRoot_exp N (NeZero.ne N)
    have hn : ω * conj ω = 1 := hc (hp.norm'_eq_one (NeZero.ne N))
    set u : ℂ := ω ^ (i : ℕ) * conj ω ^ (j : ℕ) with hu
    have huN : u ^ N = 1 := by
      rw [hu, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (j : ℕ), pow_mul, pow_mul,
        ← map_pow, hp.pow_eq_one]; simp
    have hu1 : u ≠ 1 := fun e => h <| Fin.ext <| hp.pow_inj i.2 j.2 <| by
      calc ω ^ (i : ℕ) = ω ^ (i : ℕ) * (ω * conj ω) ^ (j : ℕ) := by rw [hn]; simp
        _ = u * ω ^ (j : ℕ) := by rw [hu]; ring
        _ = _ := by rw [e, one_mul]
    have hs : ∑ k : Fin N, u ^ (k : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => u ^ k), geom_sum_eq hu1, huN]; simp
    calc _ = ∑ k : Fin N, (root N 0 ^ (i : ℕ) * conj (root N 0) ^ (j : ℕ)) * u ^ (k : ℕ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [root_eq k, hu, map_mul, map_pow, ← hω]; ring
      _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

/-- Parseval's identity. -/
theorem parseval [NeZero N] (a : Neg ℤ N) :
    ∑ k : Fin N, ‖emb (root N k) (root_pow k) a‖ ^ 2 = N * (nsq a : ℝ) := by
  apply ofReal_injective
  push_cast
  calc _ = ∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N, ((coeff a i : ℤ) : ℂ) * (coeff a j : ℤ) *
        (root N k ^ (i : ℕ) * conj (root N k) ^ (j : ℕ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_conj', emb_eq_sum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, map_intCast, map_pow]; ring
    _ = ∑ i : Fin N, ∑ j : Fin N, ((coeff a i : ℤ) : ℂ) * (coeff a j : ℤ) * if i = j then (N : ℂ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_root_pow]
    _ = _ := by simp [nsq, Finset.mul_sum, sq, mul_comm]

theorem nsq_nonneg [NeZero N] (a : Neg ℤ N) : 0 ≤ nsq a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem emb_conj [NeZero N] (w : ℂ) (hw : w ^ N = -1) (hw' : conj w ^ N = -1) (a : Neg ℤ N) :
    emb (conj w) hw' a = conj (emb w hw a) := by
  simp [emb_eq_sum, map_sum]

/-- For even N the embeddings come in conjugate pairs, so each carries at most half. -/
theorem emb_sq_le [NeZero N] (hN : Even N) (w : ℂ) (hw : w ^ N = -1) (a : Neg ℤ N) :
    ‖emb w hw a‖ ^ 2 ≤ (N / 2 : ℝ) * nsq a := by
  have hw' : conj w ^ N = -1 := by rw [← map_pow, hw]; simp
  obtain ⟨k, hk⟩ := exists_root hw
  obtain ⟨k', hk'⟩ := exists_root hw'
  have hne : k ≠ k' := by
    rintro rfl
    obtain ⟨r, hr⟩ := conj_eq_iff_real.1 (hk'.trans hk.symm)
    have h : r ^ N = -1 := by rw [hr] at hw; exact_mod_cast hw
    have := hN.pow_nonneg r
    linarith
  have h := Finset.add_le_sum (s := Finset.univ)
    (f := fun k : Fin N => ‖emb (root N k) (root_pow k) a‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k) (Finset.mem_univ k') hne
  rw [parseval] at h
  have e1 : emb (root N k) (root_pow k) a = emb w hw a := by subst hk; rfl
  have e2 : ‖emb (root N k') (root_pow k') a‖ = ‖emb w hw a‖ := by
    rw [← norm_conj (emb w hw a), ← emb_conj w hw hw']; congr 2; simp [hk']
  simp only [e1, e2] at h
  linarith

theorem nsq_eq_of_emb [NeZero N] {a b : Neg ℤ N}
    (h : ∀ w hw, ‖emb w hw a‖ = ‖emb w hw b‖) : nsq a = nsq b := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have : (N : ℝ) * nsq a = N * nsq b := by simp only [← parseval, h]
  exact_mod_cast mul_left_cancel₀ hN this

theorem nsq_x_pow_mul [NeZero N] (i : ℕ) (a : Neg ℤ N) : nsq (x ℤ N ^ i * a) = nsq a :=
  nsq_eq_of_emb fun w hw => by simp [norm_root hw]

theorem nsq_neg [NeZero N] (a : Neg ℤ N) : nsq (-a) = nsq a := nsq_eq_of_emb fun w hw => by simp

@[simp] theorem nsq_zero [NeZero N] : nsq (0 : Neg ℤ N) = 0 := by simp [nsq]

/-! ### Coordinates -/

/-- Integer coordinates of a vector of ring elements. -/
noncomputable def coordV (ι : Type) (N : ℕ) [NeZero N] : (ι → Neg ℤ N) ≃+ (ι × Fin N → ℤ) where
  toFun v p := coeff (v p.1) p.2
  invFun c j := ofCoeff fun i => c (j, i)
  left_inv v := by funext j; simp
  right_inv c := by funext p; simp
  map_add' a b := by funext p; simp

variable {ι κ : Type} [NeZero N]

@[simp] theorem coordV_apply (v : ι → Neg ℤ N) (p : ι × Fin N) :
    coordV ι N v p = coeff (v p.1) p.2 := rfl

theorem sqNorm_coordV [Fintype ι] (v : ι → Neg ℤ N) : sqNorm (coordV ι N v) = nsqV v := by
  simp [sqNorm, nsqV, nsq, Fintype.sum_prod_type]

/-! ### Operator and Frobenius bounds -/

theorem parsevalV [Fintype ι] (a : ι → Neg ℤ N) :
    ∑ k : Fin N, ∑ j, ‖emb (root N k) (root_pow k) (a j)‖ ^ 2 = N * (nsqV a : ℝ) := by
  rw [Finset.sum_comm]; simp [parseval, nsqV, Finset.mul_sum]

/-- A bound between two vectors at every embedding holds for their lengths. -/
theorem nsqV_le_of_emb [Fintype ι] [Fintype κ] {a : ι → Neg ℤ N} {b : κ → Neg ℤ N} {σ2 : ℝ}
    (h : ∀ w hw, ∑ i, ‖emb w hw (b i)‖ ^ 2 ≤ σ2 * ∑ j, ‖emb w hw (a j)‖ ^ 2) :
    (nsqV b : ℝ) ≤ σ2 * nsqV a := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_left_comm, ← parsevalV, ← parsevalV, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => h _ _

theorem op_of_emb [Fintype ι] [Fintype κ] (M : Matrix κ ι (Neg ℤ N)) {σ2 : ℝ}
    (h : ∀ w hw (z : ι → ℂ),
      ∑ i, ‖∑ j, emb (N := N) w hw (M i j) * z j‖ ^ 2 ≤ σ2 * ∑ j, ‖z j‖ ^ 2)
    (a : ι → Neg ℤ N) : (nsqV (M *ᵥ a) : ℝ) ≤ σ2 * nsqV a :=
  nsqV_le_of_emb fun w hw => by simpa [mulVec, dotProduct] using h w hw fun j => emb w hw (a j)

theorem norm_sum_mul_sq_le [Fintype ι] (f z : ι → ℂ) :
    ‖∑ j, f j * z j‖ ^ 2 ≤ (∑ j, ‖f j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  gcongr
  exact (norm_sum_le _ _).trans (by simp)

theorem frob_mul_le [Fintype ι] [Fintype κ] (M : κ → ι → ℂ) (z : ι → ℂ) :
    ∑ i, ‖∑ j, M i j * z j‖ ^ 2 ≤ (∑ i, ∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖z j‖ ^ 2 := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => norm_sum_mul_sq_le _ _

theorem op_of_frob [Fintype ι] [Fintype κ] (M : Matrix κ ι (Neg ℤ N)) {σ2 : ℝ}
    (h : ∀ w hw, ∑ i, ∑ j, ‖emb (N := N) w hw (M i j)‖ ^ 2 ≤ σ2) (a : ι → Neg ℤ N) :
    (nsqV (M *ᵥ a) : ℝ) ≤ σ2 * nsqV a :=
  op_of_emb M (fun w hw z => (frob_mul_le _ z).trans (by gcongr; exact h w hw)) a

theorem nsqV_le_of_emb_le [Fintype ι] {a : ι → Neg ℤ N} {σ2 : ℝ}
    (h : ∀ w hw, ∑ j, ‖emb w hw (a j)‖ ^ 2 ≤ σ2) : (nsqV a : ℝ) ≤ σ2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  refine le_of_mul_le_mul_left ?_ hN
  rw [← parsevalV]
  exact (Finset.sum_le_sum fun k _ => h _ _).trans (by simp)

theorem frob_of_emb [Fintype ι] [Fintype κ] (M : Matrix κ ι (Neg ℤ N)) {σ2 : ℝ}
    (h : ∀ w hw, ∑ i, ∑ j, ‖emb (N := N) w hw (M i j)‖ ^ 2 ≤ σ2) :
    ∑ i, ∑ j, (nsq (M i j) : ℝ) ≤ σ2 := by
  have := nsqV_le_of_emb_le (a := fun p : κ × ι => M p.1 p.2) (σ2 := σ2) fun w hw => by
    simpa [Fintype.sum_prod_type] using h w hw
  simpa [nsqV, Fintype.sum_prod_type] using this

/-- The squared Frobenius norm of M as an integer matrix is N times the sum over entries. -/
theorem sum_basis_nsqV [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix κ ι (Neg ℤ N)) :
    ∑ p : ι × Fin N, nsqV (M *ᵥ Pi.single p.1 (x ℤ N ^ (p.2 : ℕ))) =
      N * ∑ i, ∑ j, nsq (M i j) := by
  have : ∀ p : ι × Fin N, nsqV (M *ᵥ Pi.single p.1 (x ℤ N ^ (p.2 : ℕ))) = ∑ i, nsq (M i p.1) := by
    intro p
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsq_x_pow_mul p.2 (M i p.1)]
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [this, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp

theorem nsqV_smul_le [Fintype ι] {t : Neg ℤ N} {τ2 : ℝ} (h : ∀ w hw, ‖emb w hw t‖ ^ 2 ≤ τ2)
    (a : ι → Neg ℤ N) : (nsqV (t • a) : ℝ) ≤ τ2 * nsqV a :=
  nsqV_le_of_emb fun w hw => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_pow]
    gcongr; exact h w hw

/-! ### Consequences of the key condition (K1) -/

section K1
variable {n m τ : Type} [Fintype n] [Fintype m] [Fintype τ] [DecidableEq m]

omit [DecidableEq m] in
theorem k1_op {c : Type} [Fintype c] {tt : Neg ℤ N} {Pr Pu : Matrix n c (Neg ℤ N)} {σ1 : ℝ}
    (h : ∀ w hw, ‖emb w hw tt‖ ^ 2 * (∑ i, ∑ j, ‖emb w hw (Pr i j)‖ ^ 2 +
      ∑ i, ∑ j, ‖emb w hw (Pu i j)‖ ^ 2) ≤ σ1 ^ 2) (a : c → Neg ℤ N) :
    (nsqV (Pr *ᵥ (tt • a)) : ℝ) + nsqV (Pu *ᵥ (tt • a)) ≤ σ1 ^ 2 * nsqV a := by
  have := op_of_frob (tt • Matrix.fromRows Pr Pu) (σ2 := σ1 ^ 2) (fun w hw => by
    refine le_trans (le_of_eq ?_) (h w hw)
    simp [Fintype.sum_sum_type, mul_pow, Finset.mul_sum, mul_add]) a
  rw [smul_mulVec, ← mulVec_smul, fromRows_mulVec] at this
  simpa [nsqV, Fintype.sum_sum_type] using this

omit [DecidableEq m] in
theorem k1_frob {c : Type} [Fintype c] {tt : Neg ℤ N} {Pr Pu : Matrix n c (Neg ℤ N)} {σ1 : ℝ}
    (h : ∀ w hw, ‖emb w hw tt‖ ^ 2 * (∑ i, ∑ j, ‖emb w hw (Pr i j)‖ ^ 2 +
      ∑ i, ∑ j, ‖emb w hw (Pu i j)‖ ^ 2) ≤ σ1 ^ 2) :
    ∑ i, ∑ j, (nsq (tt * Pr i j) : ℝ) + ∑ i, ∑ j, (nsq (tt * Pu i j) : ℝ) ≤ σ1 ^ 2 := by
  have := frob_of_emb (tt • Matrix.fromRows Pr Pu) (σ2 := σ1 ^ 2) (fun w hw => by
    refine le_trans (le_of_eq ?_) (h w hw)
    simp [Fintype.sum_sum_type, mul_pow, Finset.mul_sum, mul_add])
  simpa [Fintype.sum_sum_type] using this

/-- K = [k_b I]_b + t P_v. -/
noncomputable def keyMat (tt : Neg ℤ N) (k : τ → Neg ℤ N) (Pv : Matrix m (τ × m) (Neg ℤ N)) :
    Matrix m (τ × m) (Neg ℤ N) :=
  Matrix.of fun i p => (if i = p.2 then k p.1 else 0) + tt * Pv i p

theorem sqrt_sum_add_le (f g : ι → ℂ) [Fintype ι] :
    √(∑ i, ‖f i + g i‖ ^ 2) ≤ √(∑ i, ‖f i‖ ^ 2) + √(∑ i, ‖g i‖ ^ 2) := by
  have := norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℂ ι) (WithLp.toLp 2 g)
  simpa [EuclideanSpace.norm_eq] using this

omit [DecidableEq m] in
theorem key_complex (T : ℂ) (k : τ → ℂ) (P : m → τ × m → ℂ) (z : τ × m → ℂ) {σ2 : ℝ}
    (h : ‖T‖ * (‖T‖ * √(∑ i, ∑ j, ‖P i j‖ ^ 2) + √(∑ b, ‖k b‖ ^ 2)) ≤ σ2) :
    ∑ i, ‖T * ((∑ b, k b * z (b, i)) + T * ∑ j, P i j * z j)‖ ^ 2 ≤ σ2 ^ 2 * ∑ j, ‖z j‖ ^ 2 := by
  set Z := ∑ j, ‖z j‖ ^ 2 with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h1 : √(∑ i, ‖∑ b, k b * z (b, i)‖ ^ 2) ≤ √(∑ b, ‖k b‖ ^ 2) * √Z := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [hZ, Fintype.sum_prod_type_right, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => norm_sum_mul_sq_le _ _
  have h2 : √(∑ i, ‖T * ∑ j, P i j * z j‖ ^ 2) ≤ ‖T‖ * √(∑ i, ∑ j, ‖P i j‖ ^ 2) * √Z := by
    simp only [norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc,
      ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (frob_mul_le P z)) (norm_nonneg _)
  have h3 : √(∑ i, ‖T * ((∑ b, k b * z (b, i)) + T * ∑ j, P i j * z j)‖ ^ 2) ≤ σ2 * √Z := by
    simp only [norm_mul T, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sqrt_sum_add_le _ _).trans ?_) (norm_nonneg _)
    rw [add_mul, add_comm]
    exact add_le_add h2 h1
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt hZ0] at h4

theorem k1_key_op {tt : Neg ℤ N} {k : τ → Neg ℤ N} {Pv : Matrix m (τ × m) (Neg ℤ N)} {σ2 : ℝ}
    (h : ∀ w hw, ‖emb w hw tt‖ * (‖emb w hw tt‖ * √(∑ i, ∑ j, ‖emb w hw (Pv i j)‖ ^ 2) +
      √(∑ b, ‖emb w hw (k b)‖ ^ 2)) ≤ σ2) (a : τ × m → Neg ℤ N) :
    (nsqV (keyMat tt k Pv *ᵥ (tt • a)) : ℝ) ≤ σ2 ^ 2 * nsqV a := by
  refine nsqV_le_of_emb fun w hw => ?_
  have h' := h w hw
  generalize emb w hw = e at h' ⊢
  have e1 : ∀ i, e ((keyMat tt k Pv *ᵥ (tt • a)) i) =
      e tt * ((∑ b, e (k b) * e (a (b, i))) + e tt * ∑ j, e (Pv i j) * e (a j)) := by
    intro i
    simp only [keyMat, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      map_add, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hj; simp [hj.symm]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e1]
  exact key_complex _ _ (fun i j => e (Pv i j)) (fun j => e (a j)) h'

end K1

end Sylvanite.Privacy
