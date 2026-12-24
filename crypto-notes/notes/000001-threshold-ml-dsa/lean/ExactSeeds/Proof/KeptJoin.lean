import ExactSeeds.Proof.KeptPlan
/-! # The steps joined

A uniform matrix may be shifted by an independent uniform matrix on the three kept columns. The gap reads the fresh columns
only, so the shift moves the image of the kept polynomials alone. -/
noncomputable section
set_option exponentiation.threshold 2000
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] zeros freqs

/-- The matrix with its two fresh columns put to zero. -/
def cut (B : Mat) : Mat := fun r j => if j.val < 3 then B r j else 0

theorem ringMul_zero_left (v : Vec 5 Fq) (j : Fin 5) (k : Fin 256) : ringMul 0 v j k = 0 :=
  sum_eq_zero fun e _ => by simp only [Pi.zero_apply, neg_zero, ite_self, zero_mul]

theorem ringMul_zero_right (a : Fin 256 → Fq) {v : Vec 5 Fq} {j : Fin 5} (h : ∀ e, v (finProdFinEquiv (j, e)) = 0)
    (k : Fin 256) : ringMul a v j k = 0 := sum_eq_zero fun e _ => by rw [h, mul_zero]

theorem place_val (j : Fin 5) (e : Fin 256) : (finProdFinEquiv (j, e) : Fin (5 * 256)).val = e.val + 256 * j.val := rfl

theorem cut_kept (B : Mat) (k : Vec 3 Fq) : (cut B).app (glue k 0) = B.app (glue k 0) := by
  funext c
  refine sum_congr rfl fun j _ => ?_
  unfold cut
  split_ifs with h
  · rfl
  · rw [ringMul_zero_left, ringMul_zero_right]
    intro e
    rw [glue, dif_neg (by rw [place_val]; omega), Pi.zero_apply]

theorem cut_fresh (B : Mat) (f : Vec 2 Fq) : (cut B).app (glue 0 f) = 0 := by
  funext c
  refine sum_eq_zero fun j _ => ?_
  unfold cut
  split_ifs with h
  · refine ringMul_zero_right _ (fun e => ?_) _
    rw [glue, dif_pos (by rw [place_val]; have := e.isLt; omega), Pi.zero_apply]
  · exact ringMul_zero_left _ _ _

theorem gap_cut (A B : Mat) (b : Vec 6 Fq) : gap (A + cut B) b = gap A b := by
  simp only [gap, mass, Regularity.add_app, cut_fresh, add_zero]

/-- A uniform element of a group may be shifted by any independent element. -/
theorem expect_shift {M N : Type} [AddGroup M] [Fintype M] [Fintype N] [Nonempty N] (s : N → M) (G : M → ℝ) :
    𝔼 a, G a = 𝔼 a, 𝔼 b, G (a + s b) := by
  rw [expect_comm, expect_congr rfl fun b _ => Fintype.expect_equiv (Equiv.addRight (s b)) (fun a => G (a + s b)) G
    fun _ => rfl, Fintype.expect_const]

/-- A mean is at most the root of any bound on the mean square. -/
theorem expect_le_sqrt {M : Type} [Fintype M] [Nonempty M] (F : M → ℝ) {z : ℝ} (h : 𝔼 a, F a ^ 2 ≤ z) :
    𝔼 a, F a ≤ √z := by
  have c := expect_mul_sq_le_sq_mul_sq univ F fun _ => 1
  simp only [mul_one, one_pow, Fintype.expect_const] at c
  exact Real.le_sqrt_of_sq_le (c.trans h)

theorem zero_le_few (A : Mat) : 0 ≤ few A := by
  have c0 : 0 ≤ chi := by unfold chi; positivity
  have c1 : chi ≤ 1 := by unfold chi; norm_num [q]
  exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ =>
    add_nonneg (mul_nonneg (sub_nonneg.2 c1) (dir_nonneg _ _)) c0) (prod_nonneg fun _ _ => dir_nonneg _ _)

/-- The mean of the gap over the kept columns, for given fresh columns and kept polynomials. -/
theorem shifted_le (hF : Fourier) (hR : Reach) (A : Mat) (y : Vec 5 Fq) (c : Vec 6 Fq) :
    𝔼 B : Mat, gap A (c + B.app y) ≤ (if 4 ≤ #(zeros y) then 1 else 0) +
      (1 / 2 ^ 205 + few A + √(q ^ 18 * 8201 ^ 65 * many A)) := by
  obtain ⟨one, F, le, sq⟩ := hF A
  split_ifs with h
  · refine (expect_le univ_nonempty fun B _ => one _).trans (le_add_of_nonneg_right ?_)
    exact add_nonneg (add_nonneg (by positivity) (zero_le_few A)) (Real.sqrt_nonneg _)
  · have s0 : 0 ≤ 𝔼 b, F b ^ 2 := expect_nonneg fun b _ => sq_nonneg _
    have p : (q : ℝ) ^ (6 * #(zeros y)) ≤ q ^ 18 := pow_le_pow_right₀ (by norm_num [q]) (by omega)
    have m := (hR y c (fun b => F b ^ 2) fun b => sq_nonneg _).trans (mul_le_mul p sq s0 (by positivity))
    rw [← mul_assoc] at m
    refine (expect_le_expect fun B _ => le _).trans ?_
    rw [expect_add_distrib, Fintype.expect_const, zero_add]
    exact add_le_add le_rfl (expect_le_sqrt (fun B : Mat => F (c + B.app y)) m)

theorem sharp_of (hG : Given) (hF : Fourier) (hR : Reach) (hV : Vanish) (h1 : FewMean) (h2 : ManyMean) : Sharp := by
  have root := expect_sqrt_le h2.1 (k := q ^ 18 * 8201 ^ 65) (c := 1 / 2 ^ 207) (by positivity) (by positivity) h2.2
    (by norm_num [q])
  have each (A : Mat) : (𝔼 B : Mat, 𝔼 y : Vec 3 Digit, gap (A + cut B) ((A + cut B).app (glue (coeff y) 0))) ≤
      1 / 2 ^ 212 + (1 / 2 ^ 205 + few A + √(q ^ 18 * 8201 ^ 65 * many A)) := by
    simp only [gap_cut, Regularity.add_app, cut_kept]
    rw [expect_comm]
    refine (expect_le_expect fun y _ => shifted_le hF hR A _ _).trans ?_
    rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add hV le_rfl
  refine (expect_le_expect fun A _ => hG A).trans ?_
  rw [expect_shift cut]
  refine (expect_le_expect fun A _ => each A).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const]
  refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl h1) root)).trans ?_
  norm_num

end ExactSeeds.Proof.Kept
