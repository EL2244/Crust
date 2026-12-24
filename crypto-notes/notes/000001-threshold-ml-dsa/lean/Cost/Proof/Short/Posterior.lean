import Cost.Proof.Short.Cas
import Common.Ladder.Proof.Posterior
/-! # The share given its hints, in the basis of the products

Given the hints, each part of the share is a discrete Gaussian whose precision is diagonal in the basis of `Cas`: at
place `i` it is `1/s² + g/y²`, where `g` sums `|c(ζ)|²` over the challenges at the root of `i`. -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Challenge Common.Gauss Finset
open scoped ENNReal
variable {n m : ℕ}

/-- The precision at a place. -/
def prec (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (i : Fin (m * 256)) : ℝ := 1 / s ^ 2 + specSum cs i.modNat / y ^ 2
/-- `Cᵀ z` on the reals. -/
def backR (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) : Vec m ℝ :=
  ∑ k, scale (conj (cs k)) (fun i => (z (k, i) : ℝ))
/-- The centre in the basis. -/
def centreHat (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) (i : Fin (m * 256)) : ℝ :=
  hatV (backR cs z) i / (y ^ 2 * prec s y cs i)
/-- The weight of a part `x` of the share given the hints `z`. -/
def wpost (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) (x : Vec m ℤ) : ℝ≥0∞ :=
  .ofReal (Real.exp (-(∑ i, prec s y cs i * (hatV (fun i => (x i : ℝ)) i - centreHat s y cs z i) ^ 2) / 2))

theorem specSum_nonneg (cs : Fin n → Fin 256 → ℤ) (j : Fin 256) : 0 ≤ specSum cs j :=
  sum_nonneg fun _ _ => by unfold spec; positivity
theorem prec_pos {s y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) (cs : Fin n → Fin 256 → ℤ) (i : Fin (m * 256)) : 0 < prec s y cs i := by
  unfold prec; have := specSum_nonneg cs i.modNat; positivity
theorem cast_conj (c : Fin 256 → ℤ) : (fun k => ((conj c k : ℤ) : ℝ)) = conj fun k => (c k : ℝ) := funext fun k => by
  by_cases h : k = 0 <;> simp [conj, h]
/-- The adjoint of a product, on vectors. -/
theorem dot_scale_adjoint (c : Fin 256 → ℤ) (x v : Vec m ℝ) :
    ∑ i, x i * scale c v i = ∑ i, scale (conj c) x i * v i := by
  rw [sum_places, sum_places]
  refine sum_congr rfl fun p _ => ?_
  have := dot_mul_adjoint (elt x p) (fun k => (c k : ℝ)) (elt v p)
  rw [← cast_conj] at this
  simpa only [mul, elt, scale, ringMul, divNat_pair, modNat_pair] using this
theorem sum_sub_sq {ι : Type} [Fintype ι] (a b : ι → ℝ) : ∑ i, (a i - b i) ^ 2 = ∑ i, a i ^ 2 - 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]; ring_nf
/-- **Completing the square.** -/
theorem exponent {s y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) :
    ∃ κ : ℝ, ∀ x : Vec m ℤ, ∑ i, (x i : ℝ) ^ 2 / s ^ 2 + ∑ k, ∑ i, ((z (k, i) - scale (cs k) x i : ℤ) : ℝ) ^ 2 / y ^ 2 =
      ∑ i, prec s y cs i * (hatV (fun i => (x i : ℝ)) i - centreHat s y cs z i) ^ 2 + κ := by
  set b := hatV (backR cs z)
  refine ⟨(∑ k, ∑ i, ((z (k, i) : ℝ)) ^ 2) / y ^ 2 - ∑ i, prec s y cs i * centreHat s y cs z i ^ 2, fun x => ?_⟩
  set xr : Vec m ℝ := fun i => (x i : ℝ)
  have p := prec_pos (m := m) hs hy cs
  have e1 : ∀ k i, ((z (k, i) - scale (cs k) x i : ℤ) : ℝ) = z (k, i) - scale (cs k) xr i := fun k i => by
    rw [Int.cast_sub, cast_scale]
  simp only [e1]
  have a : ∀ k, ∑ i, ((z (k, i) : ℝ) - scale (cs k) xr i) ^ 2 =
      ∑ i, (z (k, i) : ℝ) ^ 2 - 2 * ∑ i, scale (conj (cs k)) (fun i => (z (k, i) : ℝ)) i * xr i + ∑ i, scale (cs k) xr i ^ 2 :=
    fun k => by rw [sum_sub_sq, dot_scale_adjoint]
  have bk : ∑ k, ∑ i, scale (conj (cs k)) (fun i => (z (k, i) : ℝ)) i * xr i = ∑ i, b i * hatV xr i := by
    rw [dot_hatV, sum_comm]; exact sum_congr rfl fun i _ => by simp only [backR, Finset.sum_apply, sum_mul]
  have A : ∑ i, (x i : ℝ) ^ 2 / s ^ 2 = (∑ i, hatV xr i ^ 2) / s ^ 2 := by rw [sq_hatV, sum_div]
  have Bv : ∑ k, ∑ i, ((z (k, i) : ℝ) - scale (cs k) xr i) ^ 2 / y ^ 2 =
      ((∑ k, ∑ i, (z (k, i) : ℝ) ^ 2) - 2 * ∑ i, b i * hatV xr i + ∑ i, specSum cs i.modNat * hatV xr i ^ 2) / y ^ 2 := by
    simp_rw [← sum_div]
    rw [sum_congr rfl fun k _ => a k, sum_add_distrib, sum_sub_distrib, ← mul_sum, bk, scale_sq]
  have e3 : ∀ i, prec s y cs i * centreHat s y cs z i = b i / y ^ 2 := fun i => by
    unfold centreHat; field_simp [(p i).ne']; rfl
  have e4 : ∑ i, prec s y cs i * (hatV xr i - centreHat s y cs z i) ^ 2 = ∑ i, prec s y cs i * hatV xr i ^ 2 -
      2 * ∑ i, b i / y ^ 2 * hatV xr i + ∑ i, prec s y cs i * centreHat s y cs z i ^ 2 := by
    simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum, ← e3]
    congr 1; congr 1; exact sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, prec s y cs i * hatV xr i ^ 2 = (∑ i, hatV xr i ^ 2) / s ^ 2 + (∑ i, specSum cs i.modNat * hatV xr i ^ 2) / y ^ 2 := by
    simp only [prec, add_mul, sum_add_distrib, sum_div]; congr 1 <;> exact sum_congr rfl fun i _ => by ring
  have e6 : ∑ i, b i / y ^ 2 * hatV xr i = (∑ i, b i * hatV xr i) / y ^ 2 := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [A, Bv, e4, e5, e6]
  ring

/-- On one part, the joint mass of share and hints is a number that the hints fix times the weight. -/
theorem part_mass {s y : ℝ} (hs : s ≠ 0) (hy : y ≠ 0) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) :
    ∃ g : ℝ≥0∞, g ≠ 0 ∧ ∀ x : Vec m ℤ, (∏ i, gauss s 0 (x i)) * ShortLived.Hints.real y cs x z = g * wpost s y cs z x := by
  obtain ⟨κ, hκ⟩ := exponent (m := m) hs hy cs z
  have t1 := theta_pos' hs 0
  have t2 := theta_pos' hy 0
  refine ⟨.ofReal (Real.exp (-κ / 2) * ((theta s 0)⁻¹ ^ Fintype.card (Fin (m * 256)) *
    (theta y 0)⁻¹ ^ Fintype.card (Fin n × Fin (m * 256)))), (ENNReal.ofReal_pos.2 (by positivity)).ne', fun x => ?_⟩
  rw [ShortLived.Hints.real, ← Fintype.prod_prod_type' (f := fun k i => gauss y 0 (z (k, i) - scale (cs k) x i)),
    Common.Ladder.gauss_prod hs, Common.Ladder.gauss_prod hy (fun p : Fin n × Fin (m * 256) => z p - scale (cs p.1) x p.2),
    Fintype.sum_prod_type, wpost, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm, ← Real.exp_add, mul_right_comm (Real.exp (-κ / 2)), ← Real.exp_add]
  congr 3
  have := hκ x
  linarith
end Cost.Short
