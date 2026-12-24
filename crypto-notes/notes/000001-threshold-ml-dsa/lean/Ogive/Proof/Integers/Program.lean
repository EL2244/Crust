import Ogive.Proof.Integers.Total
import Ogive.Proof.Integers.Short
/-! # Lemma 1: the integers of Count fit their words -/
noncomputable section
namespace Ogive.Ints
open Real Finset Common
open AllLive (wt shift)

theorem wt_nonneg (W : Pair) : 0 ≤ wt W W :=
  add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _))
theorem abs_wt_le (y W : Pair) : |wt y W| ≤ wt |y| |W| := by
  have (n) (a b : Fin n → ℤ) : |∑ j, a j * b j| ≤ ∑ j, |a j| * |b j| :=
    (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
  refine (abs_add_le _ _).trans (add_le_add (this _ _ _) ?_)
  rw [abs_mul, abs_of_pos (a := (32 : ℤ)) (by norm_num)]
  exact mul_le_mul_of_nonneg_left (this _ _ _) (by norm_num)
/-- The inequality of the means, term by term. -/
theorem sizes_le {n : ℕ} {a : Fin n → ℤ} {A : ℤ} (h : ∀ i, a i ^ 2 ≤ A) (b : Fin n → ℤ) :
    13000 * ∑ j, |a j| * |b j| ≤ n * A + 6500 ^ 2 * ∑ j, b j * b j := by
  rw [mul_sum, mul_sum, show (n : ℤ) * A = ∑ _j : Fin n, A by simp, ← sum_add_distrib]
  exact sum_le_sum fun j _ => by nlinarith [h j, sq_nonneg (|a j| - 6500 * |b j|), sq_abs (a j), sq_abs (b j)]
theorem cross_le {y W : Pair} {V : ℤ} (hV : V ≤ 133300000) (h : (∀ i, y.1 i ^ 2 ≤ 32 ^ 2 * (32 * V)) ∧ ∀ i, y.2 i ^ 2 ≤ 32 ^ 2 * V)
    (hW : wt W W ≤ 285000000) : wt |y| |W| ≤ 1900000000000 := by
  have a := sizes_le h.1 W.1
  have b := sizes_le h.2 W.2
  push_cast at a b
  change ∑ j, |y.1 j| * |W.1 j| + 32 * ∑ j, |y.2 j| * |W.2 j| ≤ _
  unfold wt at hW
  linarith
theorem lt_words : (21 / 20 : ℝ) * 2 ^ 127 < 2 ^ (127.1 : ℝ) := by
  rw [show (127.1 : ℝ) = 0.1 + (127 : ℕ) by norm_num, rpow_add_natCast two_ne_zero, rpow_def_of_pos two_pos]
  exact mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (log 2 * 0.1), log_two_gt_d9]) (by positivity)

theorem toProgram : ToProgram := fun pad r m ξ y c X ⟨share, ⟨o, e, filter⟩, ⟨b, d, pads⟩, nonce⟩ => by
  subst e
  have S1 := shortShift r.ρ X o share filter
  obtain ⟨g1, g2, hk⟩ := pad b d ξ pads
  have h := pins r m
  have M := (by decide +kernel : ∀ r ∈ Three.rows, r.ρ.M0 < 2 ^ 55) r m
  have g2' : |ξ.2.1| < 2 ^ 62 := g2.trans_lt (by decide +kernel)
  have S0 := wt_nonneg (shift (sampleInBall o) X)
  have S2 : wt (shift (sampleInBall o) X) (shift (sampleInBall o) X) ≤ 285000000 := by linarith [h.energy]
  have cross := cross_le (by exact_mod_cast h.V.2) nonce S2
  have hP := (abs_wt_le ..).trans cross
  refine ⟨?_, totalNear r m _ _ _ _ (hP.trans_lt (by norm_num)) S0 S1 g2 hk⟩
  generalize r.ρ = ρ at *
  obtain ⟨s1, s2⟩ := square_mem h S0 S1
  have z : ρ.slope ξ.2.2 ≤ 2 ^ 124 := slope_le h.g hk
  have p (j) : series (ρ.slope ξ.2.2) j ≤ RL := (series_le _ j).trans (Nat.div_le_self ..)
  have rl : RL < 2 ^ 128 := constants.2.2.2.1
  have last := (mul_le_left _ (z.trans (by norm_num))).trans (p 19)
  have T : (ρ.root (wt (shift (sampleInBall o) X) (shift (sampleInBall o) X)) : ℤ) ≤ 13400000000000000000 := by
    have := Int.ofNat_le.2 (Nat.sqrt_le' (ρ.square (wt (shift (sampleInBall o) X) (shift (sampleInBall o) X))).toNat)
    rw [Nat.cast_pow] at this
    exact le_of_sq_le_sq (this.trans (by omega)) (by norm_num)
  have m1 : 100 * |wt y (shift (sampleInBall o) X) * ρ.K1| ≤ 1900000000000 * (106 * 2 ^ 80) := by
    rw [abs_mul, mul_left_comm, Nat.abs_cast]
    exact mul_le_mul hP (by exact_mod_cast h.sizes.2) (by omega) (by norm_num)
  have m2 : |ρ.root (wt (shift (sampleInBall o) X) (shift (sampleInBall o) X)) * ξ.2.1| ≤ 13400000000000000000 * padMax := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul T g2 (abs_nonneg _) (by norm_num)
  unfold padMax at g1 m2
  have t : |ρ.total (wt y (shift (sampleInBall o) X)) (wt (shift (sampleInBall o) X) (shift (sampleInBall o) X)) ξ.2.1 ξ.2.2 - ξ.1| ≤ 9 * 10 ^ 21 := by
    have := h.sizes.1
    rw [total_eq, Nat.shiftRight_eq_div_pow]
    generalize wt y (shift (sampleInBall o) X) * ρ.K1 = u, ρ.root _ * ξ.2.1 = v, mul _ _ = w at *
    have := abs_le.1 (show |u| ≤ 19000000000 * (106 * 2 ^ 80) by omega)
    rw [abs_le] at m2 g1 ⊢
    omega
  refine ⟨⟨g1.trans_lt (by norm_num), g2', hk, M⟩, ⟨S0, S2.trans_lt (by norm_num)⟩, cross.trans_lt (by norm_num), ⟨s1, lt_of_le_of_lt ?_ lt_words⟩, ⟨by omega, m2.trans_lt (by norm_num)⟩,
    ⟨?_, z.trans_lt (by norm_num), fun j _ => ⟨p j, ?_, mul_series_le (z.trans (by norm_num))⟩⟩, t.trans_lt (by norm_num), ?_⟩
  · have := (Int.cast_le (R := ℝ)).2 s2
    push_cast at this
    linarith
  · have : KAP ρ.g ≤ 2 ^ 124 := by unfold KAP; split <;> norm_num
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk.le) this).trans_lt (by norm_num)
  · exact (Nat.mul_le_mul ((p j).trans rl.le) z).trans_lt (by norm_num)
  · have g := h.g
    rw [Row.count, Int.shiftRight_eq_div_pow, abs_lt]
    rw [abs_le] at t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g
    rcases g with g | g <;> rw [g] <;> omega

/-- The lines of the vector files on the first row and on Total. -/
theorem vectors_score : ∀ r ∈ Three.rows.head?, let ρ := r.ρ
    (r.N, ρ.dist, ρ.V, ρ.hid, ρ.L, ρ.g, ρ.bits, ρ.a, ρ.bnd, ρ.level) = (3, .uniform, 129600000, 20000, 0, 3, 6, 2, 781, 1303) ∧
    (ρ.C0, ρ.K1, ρ.M0, ρ.K2) = (23280177836035020691, 1204170030965718138233549, 22766672332800000, 6072129292300766408835) ∧
    ρ.total (-1641103414720) 225208258 (-2571971852676607035) 18446744073709551615 = -6988059221067495144510 ∧
    ρ.total (-1046823015) 56967053 (-2242379796396920938) 12566774096673229136 = 61525709337130756584 := by
  rintro _ ⟨⟩
  exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
example (h : Vectors) : type_of% vectors_score := h.1
end Ogive.Ints
