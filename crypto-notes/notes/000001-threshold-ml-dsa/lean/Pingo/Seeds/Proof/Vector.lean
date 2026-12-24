import Pingo.Seeds.Proof.Piece
import Common.Tools.Renyi
import Common.Tools.Product

/-! # 80 bits modulo `q`: the Rényi divergence from uniform -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds
open scoped ENNReal

lemma exp_le_square {y : ℝ} (h : |y| ≤ 1 / 50) : Real.exp y ≤ 1 + y + 0.51 * y ^ 2 := by
  have e := (abs_le.1 (Real.exp_bound (h.trans (by norm_num)) (n := 3) (by norm_num))).2
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at e
  have a : |y| ^ 3 ≤ y ^ 2 / 50 := by
    rw [pow_succ, sq_abs]
    nlinarith [sq_nonneg y]
  norm_num at e
  nlinarith [sq_nonneg y]

/-- Masses that take two values, `(1 + A)/c` and `(1 - B)/c`, on a type of `c` elements. -/
lemma renyi_two {X : Type} [Fintype X] [Nonempty X] (p : PMF X) {a A B : ℝ} (ha : 1 ≤ a) (hA : |a * A| ≤ 1 / 50)
    (hB : |a * -B| ≤ 1 / 50) (h : ∀ x, Fintype.card X * (p x).toReal - 1 = A ∨ Fintype.card X * (p x).toReal - 1 = -B) :
    renyi a p (unif X) ≤ .ofReal (1 + 0.51 * a ^ 2 * (A * B)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Fintype.card X : ℝ) := ⟨_, rfl⟩
  rw [← hc] at h
  have c0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have one : ∑ x, (p x).toReal = 1 := by
    have := p.tsum_coe
    rw [tsum_fintype] at this
    rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, this, ENNReal.toReal_one]
  have term : ∀ x, p x ^ a / unif X x ^ (a - 1) = .ofReal (c⁻¹ * (c * (p x).toReal) ^ a) := fun x => by
    have u : unif X x = .ofReal c⁻¹ := by rw [unif_apply, ENNReal.ofReal_inv_of_pos c0, hc, ENNReal.ofReal_natCast]
    conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), u]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith), ENNReal.ofReal_rpow_of_pos (inv_pos.2 c0),
      ← ENNReal.ofReal_div_of_pos (by positivity), Real.mul_rpow c0.le ENNReal.toReal_nonneg, Real.inv_rpow c0.le,
      Real.rpow_sub_one c0.ne']
    congr 1
    field_simp
  have bound : ∀ x, (c * (p x).toReal) ^ a ≤
      1 + 0.51 * a ^ 2 * (A * B) + (a + 0.51 * a ^ 2 * (A - B)) * (c * (p x).toReal - 1) := fun x => by
    have e : (c * (p x).toReal) ^ a ≤ Real.exp (a * (c * (p x).toReal - 1)) := by
      rw [mul_comm a, Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (c * (p x).toReal - 1)]) (by linarith)
    rcases h x with z | z <;> rw [z] at e ⊢
    · exact e.trans ((exp_le_square hA).trans (le_of_eq (by ring)))
    · exact e.trans ((exp_le_square hB).trans (le_of_eq (by ring)))
  rw [renyi, tsum_fintype]
  simp only [term]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (inv_pos.2 c0).le).trans
    (le_of_eq ?_))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum, one]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← hc]
  field_simp
  ring

lemma mass_eq {n P : ℕ} [NeZero n] [NeZero P] (x : ZMod P) :
    piece (fun s : Fin n => (s.val : ZMod P)) x = (n / P + if x.val % P < n % P then 1 else 0 : ℕ) / n := by
  rw [piece_apply, mean_unif, Fintype.card_fin, ← Nat.count_modEq_card n (NeZero.pos P), Nat.count_eq_card_filter_range,
    Fin.sum_univ_eq_sum_range (fun s => ind ((s : ZMod P) = x)) n, card_filter]
  push_cast
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [ind, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  congr

lemma coefficient_moment : renyi (2 ^ 14) (piece fun s : Fin (2 ^ 80) => (s.val : Fq)) (unif Fq) ≤
    .ofReal (Real.exp ((2 ^ 14 - 1) * 2 ^ (-105.1 : ℝ))) := by
  refine (renyi_two _ (A := 7891015 / 2 ^ 80) (B := 489402 / 2 ^ 80) (by norm_num) (by norm_num [abs_le])
    (by norm_num [abs_le]) fun x => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [mass_eq, ZMod.card]
    split_ifs
    · left; norm_num [q]
    · right; norm_num [q]
  · have e : (0.93 : ℝ) ≤ 2 ^ (-0.1 : ℝ) := by
      refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 10 ≠ 0 by norm_num)).1 ?_
      rw [← Real.rpow_natCast (2 ^ (-0.1 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    have e' : (2 : ℝ) ^ (-105.1 : ℝ) = 2 ^ (-0.1 : ℝ) / 2 ^ 105 := by
      rw [← Real.rpow_natCast 2 105, ← Real.rpow_sub (by norm_num)]
      norm_num
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [e']
    have : (2 ^ 14 - 1 : ℝ) * (0.93 / 2 ^ 105) ≤ (2 ^ 14 - 1) * (2 ^ (-0.1 : ℝ) / 2 ^ 105) := by gcongr
    refine le_trans ?_ (add_le_add_left this 1)
    norm_num

lemma unif_each {n : ℕ} {B : Type} [Fintype B] [Nonempty B] : unif (Fin n → B) = Subgaussian.pi fun _ => unif B := by
  ext y
  simp [Subgaussian.pi_apply, ENNReal.inv_pow]

theorem vectorMoment : VectorMoment := by
  have e : piece vector = each (5 * 256) fun _ => piece fun s : Fin (2 ^ 80) => (s.val : Fq) := by
    rw [← Subgaussian.pi_eq_each, piece, unif_each]
    exact (Subgaussian.pi_map (fun _ => unif (Fin (2 ^ 80))) fun _ s => (s.val : Fq)).symm
  rw [VectorMoment, e, unif_each, Subgaussian.pi_eq_each]
  refine (renyi_each_pow (by norm_num) _ fun _ => coefficient_moment).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

end Pingo.Seeds.Proof
