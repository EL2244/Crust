import RimeWider.Statement
/-! # Lemma 3, first half: the hidden sum for any family

`Θ` is symmetric with quadratic form at least `|x|²/v`, so it is invertible and `ϱ² = 1ᵀΘ⁻¹1 > 0`. With
`a = Θ⁻¹1` and the direction `w = a/ϱ²`, write the pieces as `p = u + s* w`, where `s* = 1ᵀp`, so that `1ᵀu = 0`.
Then `Θw = 1/ϱ²`, so `pᵀΘp = uᵀΘu + s*²/ϱ²` and `pᵀb = uᵀb + s* m/ϱ²` with `m = aᵀb`, which completes the square. -/
noncomputable section
namespace RimeWider.Proof
open Finset RimeWider
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ℕ → Type} [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
  {v : ℝ} {ks : Finset ℕ} {P : ∀ k, Matrix (κ k) ι ℝ} {d : ∀ k, κ k → ℝ}

lemma theta_mulVec (x : ι → ℝ) :
    Theta v ks P d *ᵥ x = v⁻¹ • x + ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * (P k *ᵥ x)) := by
  unfold Theta
  rw [Matrix.add_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext K
  exact Matrix.mulVec_diagonal _ _ _

lemma dot_theta (x z : ι → ℝ) :
    x ⬝ᵥ (Theta v ks P d *ᵥ z) = v⁻¹ * (x ⬝ᵥ z) + ∑ k ∈ ks, ∑ K, d k K * ((P k *ᵥ x) K * (P k *ᵥ z) K) := by
  rw [theta_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, Pi.mul_apply]
  exact sum_congr rfl fun K _ => by ring

lemma dot_theta_comm (x z : ι → ℝ) : x ⬝ᵥ (Theta v ks P d *ᵥ z) = z ⬝ᵥ (Theta v ks P d *ᵥ x) := by
  rw [dot_theta, dot_theta, dotProduct_comm]
  congr 1
  exact sum_congr rfl fun k _ => sum_congr rfl fun K _ => by ring

lemma theta_symm : (Theta v ks P d)ᵀ = Theta v ks P d := by
  unfold Theta
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

lemma theta_inv_symm : (Theta v ks P d)⁻¹ᵀ = (Theta v ks P d)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, theta_symm]

lemma quad_ge (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) (x : ι → ℝ) :
    v⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Theta v ks P d *ᵥ x) := by
  rw [dot_theta]
  have : 0 ≤ ∑ k ∈ ks, ∑ K, d k K * ((P k *ᵥ x) K * (P k *ᵥ x) K) :=
    sum_nonneg fun k hk => sum_nonneg fun K _ => mul_nonneg (hd k hk K) (mul_self_nonneg _)
  linarith

lemma self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm fun h => hx (dotProduct_self_eq_zero.1 h))

lemma theta_isUnit (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) : IsUnit (Theta v ks P d).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := quad_ge (P := P) hv hd x
  rw [hx, dotProduct_zero] at h1
  have := mul_pos (inv_pos.2 hv) (self_pos hx0)
  linarith

lemma theta_inv_ones (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) :
    Theta v ks P d *ᵥ ((Theta v ks P d)⁻¹ *ᵥ fun _ => 1) = fun _ => 1 := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (theta_isUnit hv hd), Matrix.one_mulVec]

lemma spread_pos [Nonempty ι] (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) : 0 < spread v ks P d := by
  set a := (Theta v ks P d)⁻¹ *ᵥ fun _ => (1 : ℝ) with ha_def
  have ha : Theta v ks P d *ᵥ a = fun _ => 1 := theta_inv_ones hv hd
  have hsp : spread v ks P d = a ⬝ᵥ (Theta v ks P d *ᵥ a) := by
    unfold spread
    rw [ha, dotProduct_comm]
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Matrix.mulVec_zero] at ha
    have := congrFun ha (Classical.arbitrary ι)
    simp at this
  rw [hsp]
  have h1 := quad_ge (P := P) hv hd a
  have := mul_pos (inv_pos.2 hv) (self_pos ha0)
  linarith

lemma along_sum [Nonempty ι] (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) :
    (fun _ => 1) ⬝ᵥ along v ks P d = 1 := by
  unfold along
  rw [dotProduct_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (spread_pos hv hd).ne'

/-- The centre read through `a = Θ⁻¹1`. -/
lemma centre_eq_dot (y : ∀ k, κ k → ℝ) :
    centre v ks P d y = ((Theta v ks P d)⁻¹ *ᵥ fun _ => 1) ⬝ᵥ ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * y k) := by
  unfold centre
  rw [Matrix.dotProduct_mulVec]
  congr 1
  conv_lhs => rw [← theta_inv_symm (v := v) (ks := ks) (P := P) (d := d)]
  exact Matrix.vecMul_transpose _ _

/-- The exponent as a quadratic form in the pieces. -/
lemma exponent_quad (p : ι → ℝ) (y : ∀ k, κ k → ℝ) :
    anyExponent v ks P d p y = p ⬝ᵥ (Theta v ks P d *ᵥ p) - 2 * (p ⬝ᵥ ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * y k))
      + ∑ k ∈ ks, ∑ K, d k K * y k K ^ 2 := by
  have hb : p ⬝ᵥ ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * y k) = ∑ k ∈ ks, ∑ K, (P k *ᵥ p) K * (d k K * y k K) := by
    rw [dotProduct_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Pi.mul_apply]
  have hp : ∑ i, p i ^ 2 / v = v⁻¹ * (p ⬝ᵥ p) := by
    simp only [dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have e1 : ∑ k ∈ ks, ∑ K, d k K * (y k K - (P k *ᵥ p) K) ^ 2 =
      ∑ k ∈ ks, ∑ K, d k K * ((P k *ᵥ p) K * (P k *ᵥ p) K)
        - 2 * ∑ k ∈ ks, ∑ K, (P k *ᵥ p) K * (d k K * y k K) + ∑ k ∈ ks, ∑ K, d k K * y k K ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => by ring
  unfold anyExponent
  rw [hp, e1, dot_theta, hb]
  ring

lemma split_any [Nonempty ι] (hv : 0 < v) (hd : ∀ k ∈ ks, ∀ K, 0 ≤ d k K) (p : ι → ℝ) (y : ∀ k, κ k → ℝ) :
    anyExponent v ks P d p y =
      ((fun _ => 1) ⬝ᵥ p - centre v ks P d y) ^ 2 / spread v ks P d
        + anyExponent v ks P d (p - ((fun _ => 1) ⬝ᵥ p) • along v ks P d) y
        - centre v ks P d y ^ 2 / spread v ks P d := by
  set Θ := Theta v ks P d with hΘ
  set one : ι → ℝ := fun _ => 1 with hone
  set a := Θ⁻¹ *ᵥ one with ha_def
  have ha : Θ *ᵥ a = one := theta_inv_ones hv hd
  set r := spread v ks P d with hr
  have hr0 : r ≠ 0 := (spread_pos hv hd).ne'
  set w := along v ks P d with hw_def
  have hw : w = r⁻¹ • a := rfl
  set b := ∑ k ∈ ks, (P k)ᵀ *ᵥ (d k * y k) with hb_def
  set m := centre v ks P d y with hm_def
  have hm : m = a ⬝ᵥ b := centre_eq_dot y
  set s := one ⬝ᵥ p with hs_def
  set u := p - s • w with hu_def
  have h1w : one ⬝ᵥ w = 1 := along_sum hv hd
  have hp : p = u + s • w := by rw [hu_def, sub_add_cancel]
  have hΘw : Θ *ᵥ w = r⁻¹ • one := by rw [hw, Matrix.mulVec_smul, ha]
  have hu1 : u ⬝ᵥ one = 0 := by
    rw [dotProduct_comm, hu_def, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1w, ← hs_def]
    ring
  have hΘp : Θ *ᵥ p = Θ *ᵥ u + (s * r⁻¹) • one := by
    conv_lhs => rw [hp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hΘw, smul_smul]
  have hQ : p ⬝ᵥ (Θ *ᵥ p) = u ⬝ᵥ (Θ *ᵥ u) + r⁻¹ * s * s := by
    have h2 : p ⬝ᵥ (Θ *ᵥ u) = u ⬝ᵥ (Θ *ᵥ u) := by
      rw [hΘ, dot_theta_comm, ← hΘ, hΘp, dotProduct_add, dotProduct_smul, smul_eq_mul, hu1]
      ring
    rw [hΘp, dotProduct_add, h2, dotProduct_smul, smul_eq_mul, dotProduct_comm p one, ← hs_def]
    ring
  have hB : p ⬝ᵥ b = u ⬝ᵥ b + s * (r⁻¹ * m) := by
    conv_lhs => rw [hp]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hw, smul_dotProduct, smul_eq_mul, ← hm]
  rw [exponent_quad p y, exponent_quad u y, ← hΘ, ← hb_def, hQ, hB]
  field_simp
  ring

theorem hiddenSumAny : HiddenSum := by
  intro ι _ _ _ κ _ _ v ks P d hv hd
  exact ⟨⟨spread_pos hv hd, along_sum hv hd⟩, fun p y => split_any hv hd p y⟩

end RimeWider.Proof
