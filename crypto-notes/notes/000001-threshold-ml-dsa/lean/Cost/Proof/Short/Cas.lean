import Cost.Proof.Short.Sampler
import Common.Tools.ChallengePsd
import Common.Tools.ChallengeRoots
/-! # The basis of the products by a public polynomial

The matrix with entries `cas(π k (2 j + 1)/256)/16` is orthogonal, and in its basis each negacyclic product by `c` has a
diagonal square: `|c x|²` is the sum of `|c(ζ_j)|²` times the squares of the coordinates of `x`. -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Challenge Finset Matrix
variable {m : ℕ}

/-- The root index reflected: `ζ (rev j)` is the conjugate of `ζ j`. -/
def rev (j : Fin 256) : Fin 256 := ⟨255 - j, by omega⟩
theorem rev_rev (j : Fin 256) : rev (rev j) = j := Fin.ext (by simp [rev]; omega)
def revEquiv : Fin 256 ≃ Fin 256 := ⟨rev, rev, rev_rev, rev_rev⟩
def casAt (k j : Fin 256) : ℝ := cas ((k : ℕ) * (2 * j + 1))

theorem om_pow (n : ℕ) : om ^ n = Complex.exp ((Real.pi * n / 256 : ℝ) * Complex.I) := by
  rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem zeta_pow (j k : Fin 256) : zeta j ^ (k : ℕ) = Complex.exp ((Real.pi * ((k : ℕ) * (2 * j + 1) : ℕ) / 256 : ℝ) * Complex.I) := by
  rw [zeta, ← pow_mul, om_pow, mul_comm (2 * (j : ℕ) + 1)]
theorem casAt_eq (k j : Fin 256) : casAt k j = (zeta j ^ (k : ℕ)).re + (zeta j ^ (k : ℕ)).im := by
  rw [zeta_pow, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, casAt, cas]
theorem zeta_rev (j : Fin 256) : zeta (rev j) = (starRingEnd ℂ) (zeta j) := by
  rw [zeta, zeta, map_pow, conj_om, ← pow_mul]
  have h : 511 * (2 * (j : ℕ) + 1) = (2 * (rev j : ℕ) + 1) + 512 * (2 * j) := by simp [rev]; omega
  rw [h, pow_add (om) (2 * (rev j : ℕ) + 1), pow_mul om 512, om_pow_512, one_pow, mul_one]
theorem ev_rev (x : Fin 256 → ℝ) (j : Fin 256) : Challenge.ev x (rev j) = (starRingEnd ℂ) (Challenge.ev x j) := by
  simp only [Challenge.ev, zeta_rev, map_sum, map_mul, map_pow, Complex.conj_ofReal]

/-- The coordinates of `x` in the basis, and back. -/
def hat (x : Fin 256 → ℝ) (j : Fin 256) : ℝ := ∑ k, x k * casAt k j / 16
def unhat (y : Fin 256 → ℝ) (k : Fin 256) : ℝ := ∑ j, y j * casAt k j / 16
theorem hat_ev (x : Fin 256 → ℝ) (j : Fin 256) : hat x j = ((Challenge.ev x j).re + (Challenge.ev x j).im) / 16 := by
  simp only [hat, Challenge.ev, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, casAt_eq,
    ← sum_add_distrib, sum_div]
  exact sum_congr rfl fun k _ => by ring
theorem hat_rev (x : Fin 256 → ℝ) (j : Fin 256) : hat x (rev j) = ((Challenge.ev x j).re - (Challenge.ev x j).im) / 16 := by
  rw [hat_ev, ev_rev, Complex.conj_re, Complex.conj_im]; ring
/-- **Squares in the basis.** For weights that do not change under `rev`. -/
theorem sum_hat_sq (g : Fin 256 → ℝ) (hg : ∀ j, g (rev j) = g j) (x : Fin 256 → ℝ) :
    ∑ j, g j * hat x j ^ 2 = (1 / 256) * ∑ j, g j * ‖Challenge.ev x j‖ ^ 2 := by
  have e : ∑ j, g j * hat x j ^ 2 = ∑ j, g j * hat x (rev j) ^ 2 := by
    rw [← revEquiv.sum_comp (fun j => g j * hat x j ^ 2)]
    exact sum_congr rfl fun j _ => by simp only [revEquiv, Equiv.coe_fn_mk, hg]
  have two : 2 * ∑ j, g j * hat x j ^ 2 = ∑ j, g j * (hat x j ^ 2 + hat x (rev j) ^ 2) := by
    rw [two_mul]; nth_rewrite 2 [e]; rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have n : ∀ j, ‖Challenge.ev x j‖ ^ 2 = (Challenge.ev x j).re ^ 2 + (Challenge.ev x j).im ^ 2 := fun j => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have : ∑ j, g j * (hat x j ^ 2 + hat x (rev j) ^ 2) = (2 / 256) * ∑ j, g j * ‖Challenge.ev x j‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hat_ev, hat_rev, n]; ring
  linarith
theorem parseval_hat (x : Fin 256 → ℝ) : ∑ j, hat x j ^ 2 = ∑ k, x k ^ 2 := by
  have := sum_hat_sq (fun _ => 1) (fun _ => rfl) x
  simp only [one_mul] at this
  rw [this, parseval]; ring
theorem spec_rev (c : Fin 256 → ℤ) (j : Fin 256) : spec c (zeta (rev j)) = spec c (zeta j) := by
  rw [zeta_rev, Roots.spec_conj]
theorem conv_sq (c : Fin 256 → ℤ) (x : Fin 256 → ℝ) : ∑ e, conv c x e ^ 2 = ∑ j, spec c (zeta j) * hat x j ^ 2 := by
  rw [sum_hat_sq _ (spec_rev c) x]
  have := parseval (conv c x)
  simp_rw [ev_conv, norm_mul, mul_pow] at this
  simp only [spec] at *
  linarith

/-! ## The basis is orthogonal -/
theorem cas_mul (a b : ℂ) : (a.re + a.im) * (b.re + b.im) = (a * (starRingEnd ℂ) b).re + (a * b).im := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
theorem sum_zeta_im (e : ℕ) (he : e < 512) : (∑ j : Fin 256, zeta j ^ e).im = 0 := by
  by_cases h : e < 256
  · have := sum_zeta ⟨e, h⟩ 0
    simp only [Fin.val_zero, pow_zero, mul_one] at this
    rw [this]; split_ifs <;> simp
  · have s : ∀ j : Fin 256, zeta j ^ e = -(zeta j ^ (e - 256)) := fun j => by
      rw [show e = (e - 256) + 256 by omega, pow_add, zeta_pow_256]; simp
    have := sum_zeta ⟨e - 256, by omega⟩ 0
    simp only [Fin.val_zero, pow_zero, mul_one] at this
    simp only [s, sum_neg_distrib, Complex.neg_im, this]
    split_ifs <;> simp
theorem sum_cas (k l : Fin 256) : ∑ j, casAt k j * casAt l j = if k = l then 256 else 0 := by
  simp only [casAt_eq, cas_mul, sum_add_distrib]
  rw [← Complex.re_sum, ← Complex.im_sum]
  simp only [← pow_add]
  rw [show (∑ j : Fin 256, zeta j ^ ((k : ℕ) + l)).im = 0 from sum_zeta_im _ (by omega), add_zero]
  have := sum_zeta k l
  simp only [map_pow] at this ⊢
  rw [this]; split_ifs <;> simp
/-- The matrix of the basis. -/
def basis : Matrix (Fin 256) (Fin 256) ℝ := .of fun k j => casAt k j / 16
theorem basis_mul_transpose : basis * basisᵀ = 1 := by
  ext k l
  simp only [basis, mul_apply, transpose_apply, of_apply, one_apply]
  have := sum_cas k l
  rw [show ∑ j, casAt k j / 16 * (casAt l j / 16) = (∑ j, casAt k j * casAt l j) / 256 by rw [sum_div]; exact sum_congr rfl fun j _ => by ring,
    this]
  split_ifs <;> norm_num
theorem transpose_mul_basis : basisᵀ * basis = 1 := (mul_eq_one_comm_of_card_eq (Fin 256) (Fin 256) ℝ rfl).mp basis_mul_transpose
theorem hat_eq (x : Fin 256 → ℝ) : hat x = basisᵀ *ᵥ x := funext fun j => by
  simp only [hat, mulVec, dotProduct, transpose_apply, basis, of_apply]; exact sum_congr rfl fun k _ => by ring
theorem unhat_eq (y : Fin 256 → ℝ) : unhat y = basis *ᵥ y := funext fun k => by
  simp only [unhat, mulVec, dotProduct, basis, of_apply]; exact sum_congr rfl fun j _ => by ring
theorem unhat_hat (x : Fin 256 → ℝ) : unhat (hat x) = x := by
  rw [hat_eq, unhat_eq, mulVec_mulVec, basis_mul_transpose, one_mulVec]
theorem hat_unhat (y : Fin 256 → ℝ) : hat (unhat y) = y := by
  rw [hat_eq, unhat_eq, mulVec_mulVec, transpose_mul_basis, one_mulVec]
theorem dot_hat (x y : Fin 256 → ℝ) : ∑ j, hat x j * hat y j = ∑ k, x k * y k := by
  have e : ∀ v : Fin 256 → ℝ, ∑ j, hat v j ^ 2 = ∑ k, v k ^ 2 := parseval_hat
  have := e (x + y)
  have hx := e x; have hy := e y
  have lin : ∀ j, hat (x + y) j = hat x j + hat y j := fun j => by simp only [hat, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  simp only [lin, Pi.add_apply, add_sq, sum_add_distrib] at this
  simp only [mul_assoc, ← mul_sum] at this
  linarith

/-! ## Vectors of polynomials -/
/-- The coordinates of each polynomial of a vector. -/
def hatV (x : Vec m ℝ) : Vec m ℝ := fun i => hat (elt x i.divNat) i.modNat
def unhatV (y : Vec m ℝ) : Vec m ℝ := fun i => unhat (elt y i.divNat) i.modNat
theorem elt_hatV (x : Vec m ℝ) (p : Fin m) : elt (hatV x) p = hat (elt x p) := funext fun k => by
  simp only [elt, hatV, divNat_pair, modNat_pair]
theorem elt_unhatV (y : Vec m ℝ) (p : Fin m) : elt (unhatV y) p = unhat (elt y p) := funext fun k => by
  simp only [elt, unhatV, divNat_pair, modNat_pair]
theorem eq_of_elt {x y : Vec m ℝ} (h : ∀ p, elt x p = elt y p) : x = y := funext fun i => by
  have := congrFun (h i.divNat) i.modNat
  have e : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
  simpa only [elt, e] using this
theorem hatV_pair (x : Vec m ℝ) (p : Fin m) (k : Fin 256) : hatV x (finProdFinEquiv (p, k)) = hat (elt x p) k := by
  simp only [hatV, divNat_pair, modNat_pair]
theorem unhatV_hatV (x : Vec m ℝ) : unhatV (hatV x) = x := eq_of_elt fun p => by rw [elt_unhatV, elt_hatV, unhat_hat]
theorem hatV_unhatV (y : Vec m ℝ) : hatV (unhatV y) = y := eq_of_elt fun p => by rw [elt_hatV, elt_unhatV, hat_unhat]
theorem dot_hatV (x y : Vec m ℝ) : ∑ i, hatV x i * hatV y i = ∑ i, x i * y i := by
  rw [Negacyclic.sum_places, Negacyclic.sum_places]
  exact sum_congr rfl fun p _ => by simpa only [hatV_pair, elt] using dot_hat (elt x p) (elt y p)
theorem sq_hatV (x : Vec m ℝ) : ∑ i, hatV x i ^ 2 = ∑ i, x i ^ 2 := by
  simpa only [sq] using dot_hatV x x
/-- The sum of `|c(ζ_j)|²` over the challenges, at root `j`. -/
def specSum {n : ℕ} (cs : Fin n → Fin 256 → ℤ) (j : Fin 256) : ℝ := ∑ i, spec (cs i) (zeta j)
theorem scale_sq {n : ℕ} (cs : Fin n → Fin 256 → ℤ) (x : Vec m ℝ) :
    ∑ k, ∑ i, scale (cs k) x i ^ 2 = ∑ i, specSum cs i.modNat * hatV x i ^ 2 := by
  have one : ∀ (c : Fin 256 → ℤ) (p : Fin m), ∑ e, scale c x (finProdFinEquiv (p, e)) ^ 2 = ∑ j, spec c (zeta j) * hat (elt x p) j ^ 2 :=
    fun c p => by
      rw [← conv_sq]
      refine sum_congr rfl fun e _ => ?_
      simp only [scale, ringMul, Challenge.conv, divNat_pair, modNat_pair, elt]
  rw [Negacyclic.sum_places]
  simp only [Negacyclic.sum_places (f := fun i => scale _ x i ^ 2), one, specSum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by simp only [elt, hatV, divNat_pair, modNat_pair]
end Cost.Short
