import MoulinHelped.Model.CleanBound
import MoulinHelped.Proof.All
open MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.Clean
open Finset Shared.Games Moulin.Proof Common Real
open Moulin.Proof.Chain (law21 eTable eTable_le psibar psibar_le psibar_nonneg eCell swapped dithered)
open Common (Gains)
set_option exponentiation.threshold 6000

theorem hard_nonneg (G : Setup) (κ A) : 0 ≤ advantage G κ A := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
theorem psi_le : psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) ≤ 1.0001 := by
  refine (rpow_le_rpow (psibar_nonneg _) psibar_le (by positivity)).trans ?_
  rw [← exp_mul]
  exact (exp_le_exp.2 (show _ ≤ 1 / 100000 by norm_num)).trans (Chain.exp_le (by norm_num) (by norm_num) (by norm_num))
theorem outer_le {x X : ℝ} (h0 : 0 ≤ x) (h : x ≤ X) (hX : 1 / 2 ^ 134 ≤ X) : x ^ (1 - 1 / 4096 : ℝ) ≤ 1.024 * X := by
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  refine (rpow_le_rpow h0 h (by norm_num)).trans ?_
  rw [rpow_sub X0, rpow_one, div_le_iff₀ (rpow_pos_of_pos X0 _), mul_right_comm]
  refine le_mul_of_one_le_left X0.le ?_
  have a : ((1 / 1.024 : ℝ) ^ 4096) ^ (1 / 4096 : ℝ) ≤ X ^ (1 / 4096 : ℝ) :=
    rpow_le_rpow (by positivity) (le_trans (by norm_num) hX) (by norm_num)
  rw [one_div (4096 : ℝ), show (4096 : ℝ) = (4096 : ℕ) by norm_num, pow_rpow_inv_natCast (by positivity) (by norm_num)] at a
  rw [one_div (4096 : ℝ), show (4096 : ℝ) = (4096 : ℕ) by norm_num]
  linarith [show (1.024 : ℝ) * (1 / 1.024) = 1 by norm_num]
theorem inner_le {Y : ℝ} (hY : 0 ≤ Y) : (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) ≤ Y ^ (511 / 512 : ℝ) + 1 / 2 ^ 490 := by
  refine (rpow_add_le_add_rpow hY (by positivity) (by norm_num) (by norm_num)).trans (add_le_add le_rfl ?_)
  refine (rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (show ((10 : ℕ) : ℝ)⁻¹ ≤ 511 / 512 by norm_num)).trans_eq ?_
  rw [show (1 / 2 ^ 4900 : ℝ) = (1 / 2 ^ 490) ^ 10 by norm_num, pow_rpow_inv_natCast (by positivity) (by norm_num)]
theorem key_le {r x Y : ℝ} (hr : r ≤ 1.001) (hY : 0 ≤ Y) (h0 : 0 ≤ x)
    (h : x ≤ 1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) :
    r * (eTable + psibar 4096 ^ ((1 + (0 : ℕ)) / 4096 : ℝ) * x ^ (1 - 1 / 4096 : ℝ)) ≤ 1.07 * Y ^ (511 / 512 : ℝ) + 1 / 2 ^ 133 := by
  have y0 : 0 ≤ Y ^ (511 / 512 : ℝ) := rpow_nonneg hY _
  have a := outer_le h0 (h.trans (add_le_add (mul_le_mul_of_nonneg_left (inner_le hY) (by norm_num)) le_rfl))
    (le_add_of_nonneg_left (by positivity))
  have b := add_le_add eTable_le (mul_le_mul psi_le a (rpow_nonneg h0 _) (by norm_num))
  refine (mul_le_mul hr b (add_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (psibar_nonneg _) _) (rpow_nonneg h0 _)))
    (by norm_num)).trans ?_
  have t : (1.001 : ℝ) * (1 / 2 ^ 1000 + 1.0001 * (1.024 * (1.04 * (1 / 2 ^ 490) + 1 / 2 ^ 134))) ≤ 1 / 2 ^ 133 := by norm_num
  generalize (1 / 2 ^ 1000 : ℝ) = u at *; generalize (1 / 2 ^ 490 : ℝ) = u' at *; generalize (1 / 2 ^ 134 : ℝ) = u'' at *
  generalize (1 / 2 ^ 133 : ℝ) = w at *
  nlinarith
theorem bound_nonneg (G : Setup) (A) : 0 ≤ bound G A :=
  add_nonneg (by positivity) (sum_nonneg fun κ _ => add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (hard_nonneg ..) _)) (by positivity))
theorem sum_le {G : Setup} {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (A : Adversary G Win) (v : Gains)
    (hv : ∀ κ, coreBound G.caps law21 v (34 * (G.caps.opens + 32 * (M + 2)) + 74) (inner G κ A) ≤
      1.04 * (advantage G κ A + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) :
    checkError G + samplerFactor G * MoulinMajority.Reduction.bound G.caps law21 4096 v (32 * (M + 2)) ((simulator G).run A) ≤ bound G A := by
  refine add_le_add le_rfl ?_
  rw [MoulinMajority.Reduction.bound, mul_sum]
  exact sum_le_sum fun κ _ => key_le (ratio_le hR hB) (hard_nonneg ..) (core_nonneg ..) (hv κ)
theorem againstQuantum : AgainstQuantum := fun G M n d h A ok hs hn hA hM => by
  have c := sum_le (M := M) hs.1 hs.2.1 A.shadow ((Gains.quantum n d h).under id (1024 * (M + 2))) fun κ =>
    core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by have := hs.2.1; omega) hs.2.2.1 (n := n) (d := d) (h := h)
      (k := 34 * (G.maxAttempts + 32 * (M + 2)) + 74 + 1 * (1024 * (M + 2))) (by have := hs.2.2.1; have := hs.2.2.2; omega) _ le_rfl
  have b := (security.2.2.1 G 4096 ok (by norm_num) (by norm_num)).2.2 A n d h M hA hM
  exact ⟨b.1.trans c, b.2.trans (add_le_add c le_rfl)⟩
theorem core_counted (C : Box.Caps) (n k : ℕ) (D : MoulinMajority.Reduction.Inner) :
    coreBound C law21 (Gains.counted n) k D ≤ coreBound C law21 (Gains.quantum 0 0 n) k D := by
  have e : (Gains.counted n).freshE 1 k C.opens eCell = (Gains.quantum 0 0 n).freshE 1 k C.opens eCell := by
    simp only [Gains.counted, Gains.quantum]; push_cast; ring
  unfold coreBound
  rw [e]
  have x : (Gains.counted n).freshX 1 k C.opens eCell ≤ (Gains.quantum 0 0 n).freshX 1 k C.opens eCell := sqrt_nonneg _
  have z : (Gains.counted n).freshX 1 k C.opens eCell = 0 := rfl
  have d0 := Chain.dithered_nonneg
  have l0 : 0 ≤ law21.s0 ∧ 0 ≤ law21.σ := by unfold law21; constructor <;> positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ ?_ (add_le_add le_rfl x) 2) (by norm_num))
    (rpow_nonneg (mul_nonneg (pow_nonneg l0.1 _) (pow_nonneg l0.2 _)) _)) le_rfl) (pow_nonneg d0 _))
  rw [z, add_zero]; exact sqrt_nonneg _
theorem againstClassical : AgainstClassical := fun G M n A ok hs hn hA hM => by
  have c := sum_le (M := M) hs.1 hs.2.1 A ((Gains.counted n).under id (1024 * (M + 2))) fun κ => (core_counted G.caps n
    (34 * (G.maxAttempts + 32 * (M + 2)) + 74 + 1 * (1024 * (M + 2))) _).trans
    (core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by have := hs.2.1; omega) hs.2.2.1
      (by have := hs.2.2.1; have := hs.2.2.2; omega) _ le_rfl)
  have b := (security.2.2.1 G 4096 ok (by norm_num) (by norm_num)).2.1 A n M hA hM
  refine ⟨b.1.trans c, b.2.trans (add_le_add c ?_)⟩
  simp only [Gains.counted]
  push_cast
  have : (0 : ℝ) ≤ n + 1024 * (M + 2) := by positivity
  rw [one_mul, show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num]
  generalize (n + 1024 * (M + 2) : ℝ) = y at *
  rw [le_div_iff₀ (by positivity)]
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = P at *
  field_simp
  nlinarith
end MoulinHelped.Clean
