import Moulin.Proof.Lines.Chain.MoveNum
import Moulin.Proof.Lines.Chain.SpecLaw
import Moulin.Proof.Lines.Chain.TopJoin
open Shared.Gauss
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Shared.Games Common Moulin.Proof.Lines.Box Finset Real
set_option exponentiation.threshold 6000
theorem pow_le_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {N : ℝ} (h : n ≤ N) : (1 + x) ^ n ≤ exp (N * x) :=
  (pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) n).trans
    ((exp_nat_mul x n).symm.trans_le (exp_le_exp.2 (mul_le_mul_of_nonneg_right h hx)))
theorem exp_le {x y : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (h : 1 ≤ y * (1 - x)) : exp x ≤ y :=
  (exp_bound_div_one_sub_of_interval h0 h1).trans (by rwa [div_le_iff₀ (by linarith)])
theorem psibar_le : psibar 4096 ≤ exp (165 / 10 ^ 7) := by
  have l : Move.lam 4096 ≤ 536 / 10 ^ 18 := by rw [Move.lam, Move.sW_sq]; norm_num
  have l0 := (Move.lam_pos (a := 4096) (by norm_num)).le
  have x : 1 - 147 / 10 ^ 8 ≤ Move.ex 4096 := by unfold Move.ex; nlinarith
  have x0 : 0 < Move.ex 4096 := by linarith
  have a : Move.ex 4096 ^ (-1 / 2 : ℝ) ≤ exp (74 / 10 ^ 8) := by
    rw [rpow_def_of_pos x0]; refine exp_le_exp.2 ?_
    have := one_sub_inv_le_log_of_pos x0
    have : (Move.ex 4096)⁻¹ ≤ 1 + 148 / 10 ^ 8 := by rw [inv_le_iff_one_le_mul₀ x0]; nlinarith
    linarith
  have b : exp (Move.lam 4096 * (320 * 250040) / Move.ex 4096) ≤ exp (44 / 10 ^ 9) :=
    exp_le_exp.2 (by rw [div_le_iff₀ x0]; nlinarith)
  have c : Move.Psi 4096 ^ 21 ≤ exp (21 * (74 / 10 ^ 8 + 44 / 10 ^ 9)) := by
    rw [show (21 : ℝ) = (21 : ℕ) by norm_num, exp_nat_mul, exp_add]
    exact pow_le_pow_left₀ (mul_nonneg (rpow_nonneg x0.le _) (exp_pos _).le) (mul_le_mul a b (exp_pos _).le (exp_pos _).le) 21
  have d : exp (21 * (74 / 10 ^ 8 + 44 / 10 ^ 9)) + 1 / 2 ^ 100 ≤ exp (21 * (74 / 10 ^ 8 + 44 / 10 ^ 9)) * exp (1 / 2 ^ 100) := by
    have := add_one_le_exp (1 / 2 ^ 100 : ℝ)
    have := one_le_exp (x := 21 * (74 / 10 ^ 8 + 44 / 10 ^ 9)) (by norm_num)
    nlinarith
  rw [Move.psibar_eq]
  refine (mul_le_mul_of_nonneg_left ((add_le_add c le_rfl).trans d) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
theorem moves_le {k : ℕ} (h : k ≤ 2 ^ 22) : psibar 4096 ^ ((1 + k) / 4096 : ℝ) ≤ 1.02 := by
  have h : (k : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h
  refine (rpow_le_rpow (psibar_nonneg _) psibar_le (by positivity)).trans ?_
  rw [← exp_mul]
  exact (exp_le_exp.2 (show _ ≤ 17 / 1000 by nlinarith)).trans (exp_le (by norm_num) (by norm_num) (by norm_num))
theorem two_rpow {e : ℝ} (h : 104 ≤ e) : (2 : ℝ) ^ (-e) ≤ 1 / 2 ^ 104 :=
  (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)).trans_eq (by rw [rpow_neg (by norm_num), one_div]; norm_num)
theorem dithered_le {k : ℕ} (h : k ≤ 2 ^ 69) : dithered ^ k ≤ 1.00001 := by
  have a : dithered ≤ exp (1 / 2 ^ 87) := by
    have u : (1 + 2 ^ (-104.04 : ℝ)) ^ 21 * (1 + 2 ^ (-104.61 : ℝ)) ^ 20 ≤ (1 + 1 / 2 ^ 104 : ℝ) ^ 41 := by
      rw [show 41 = 21 + 20 from rfl, pow_add]
      have := two_rpow (e := 104.04) (by norm_num); have := two_rpow (e := 104.61) (by norm_num)
      gcongr
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) u 2816) (by linarith [add_one_le_exp (1 / 2 ^ 240 : ℝ)])
      (by positivity) (by positivity) : _ ≤ _ * exp (1 / 2 ^ 240)).trans ?_
    rw [← pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_exp (by positivity) (N := 115456) (by norm_num)) (exp_pos _).le).trans ?_
    rw [← exp_add]; exact exp_le_exp.2 (by norm_num)
  have h : ((k : ℕ) : ℝ) ≤ 2 ^ 69 := by exact_mod_cast h
  refine (pow_le_pow_left₀ dithered_nonneg a _).trans ?_
  rw [← exp_nat_mul]
  exact (exp_le_exp.2 (show _ ≤ 1 / 2 ^ 18 by nlinarith)).trans (exp_le (by norm_num) (by norm_num) (by norm_num))
theorem swapped_le {k : ℕ} (h : k ≤ 2 ^ 64) : swapped ^ k ≤ 1.000001 := by
  have a : swapped ≤ 1 + 1 / 2 ^ 238 := by rw [swapped, div_le_iff₀ (by norm_num)]; norm_num
  exact (pow_le_pow_left₀ swapped_nonneg a k).trans ((pow_le_exp (by positivity) (N := 2 ^ 64) (by exact_mod_cast h)).trans
    (exp_le (by norm_num) (by norm_num) (by norm_num)))
theorem tilted_le {k m : ℕ} (h : k ≤ 2 ^ 64) (h' : m ≤ 2 ^ 64) : (law21.s0 ^ k * law21.σ ^ m) ^ (1 / (law21.a : ℝ)) ≤ 1.037 := by
  rw [show (law21.a : ℝ) = 512 by norm_num [law21]]
  refine (rpow_le_rpow (by positivity) (mul_le_mul (pow_le_exp (by positivity) (N := 2 ^ 64) (by exact_mod_cast h))
    (pow_le_exp (by positivity) (N := 2 ^ 64) (by exact_mod_cast h')) (by positivity) (exp_pos _).le) (by norm_num)).trans ?_
  rw [← exp_add, ← exp_mul]; exact exp_le (by norm_num) (by norm_num) (by norm_num)
theorem eKey_le : eKey ≤ 1 / 2 ^ 5000 := by
  rw [eKey, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (9 : ℝ) ^ 1280 * 9 ^ 1536 * 2 ^ 5000 ≤ 32 ^ 1536 * 9 ^ 1536 * 16 ^ 1536 := by
        refine mul_le_mul (mul_le_mul ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
          (pow_le_pow_right₀ (by norm_num) (by norm_num))) (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
          (by positivity)) ?_ (by positivity) (by positivity)
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ _ := by rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num [q]) _
theorem eTable_le : eTable ≤ 1 / 2 ^ 1000 := by
  rw [eTable, exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (2 : ℝ) ^ 1000 ≤ exp 1 ^ 1000 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
    _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.2 (by norm_num)
theorem root_le {y e t : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) (h : e ≤ t) : (√(y + e) + √e) ^ 2 ≤ (1 + 1 / 2 ^ 20) * y + 2 ^ 21 * t := by
  have a := sq_sqrt (show 0 ≤ y + e by linarith); have b := sq_sqrt he
  nlinarith [sq_nonneg (√(y + e) / 2 ^ 10 - 2 ^ 10 * √e)]
theorem core_figure_gen {C : Caps} {L : Constants} (hL : Premises L) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 64)
    {n d h k : ℕ} (hn : n + (k + h) ≤ 2 ^ 300) (D : Inner) {Y t e : ℝ}
    (hY : mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) ≤ Y)
    (ht : (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) ≤ t) (he : L.charged C.blocks C.opens * L.eps ≤ e) :
    coreBound C L (Gains.quantum n d h) k D ≤
      1 / 2 ^ 198 + 1.00001 * (t * (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (((L.a : ℝ) - 1) / L.a) + e) := by
  obtain ⟨s1, σ1, e0, a2, -, -⟩ := hL.1
  have m0 : 0 ≤ mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have k0 : 0 ≤ eKey := by unfold eKey; positivity
  have ho' : (C.opens : ℝ) ≤ 2 ^ 64 := by exact_mod_cast ho
  have hn' : ((1 : ℕ) : ℝ) * n + (k + (1 : ℕ) * h) ≤ 2 ^ 300 := by push_cast; rw [one_mul, one_mul]; exact_mod_cast hn
  have ee : (((1 : ℕ) : ℝ) * n + (k + (1 : ℕ) * h)) * C.opens * eCell ≤ 1 / 2 ^ 4996 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul hn' ho' (by positivity) (by positivity)) (by unfold eCell; positivity)).trans
      (by norm_num [eCell])
  have y := root_le (mul_nonneg (pow_nonneg swapped_nonneg C.opens) (add_nonneg m0 k0)) (by unfold eCell; positivity) ee
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * (mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) + eKey)) +
      2 ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
    have := mul_le_mul (swapped_le ho) (add_le_add hY eKey_le) (add_nonneg m0 k0) (by norm_num)
    have Y0 := m0.trans hY
    have t : (1 + 1 / 2 ^ 20) * (1.000001 * (1 / 2 ^ 5000)) + 2 ^ 21 * (1 / 2 ^ 4996) ≤ (1.00001 * (1 / 2 ^ 4900) : ℝ) := by norm_num
    generalize (1 / 2 ^ 5000 : ℝ) = u at *; generalize (1 / 2 ^ 4996 : ℝ) = u' at *; generalize (1 / 2 ^ 4900 : ℝ) = u'' at *
    nlinarith
  have a0 : (2 : ℝ) ≤ L.a := by exact_mod_cast a2
  have ha : (0 : ℝ) ≤ ((L.a : ℝ) - 1) / L.a := div_nonneg (by linarith) (by linarith)
  have z := rpow_le_rpow (sq_nonneg _) (y.trans y') ha
  have T0 : 0 ≤ (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) := by
    have : 0 ≤ L.s0 := by linarith
    have : 0 ≤ L.σ := by linarith
    positivity
  have s := mul_le_mul (dithered_le hb) (add_le_add (mul_le_mul ht z (rpow_nonneg (sq_nonneg _) _) (T0.trans ht)) he)
    (add_nonneg (mul_nonneg T0 (rpow_nonneg (sq_nonneg _) _)) (mul_nonneg (Nat.cast_nonneg _) e0)) (by norm_num)
  have a : eMatrix ≤ 1 / 2 ^ 198 := by norm_num [eMatrix]
  exact add_le_add a s
theorem core_figure {C : Caps} (hL : Premises law21) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 64) {n d h k : ℕ}
    (hn : n + (k + h) ≤ 2 ^ 300) (D : Inner) {Y : ℝ} (hY : mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) ≤ Y) :
    coreBound C law21 (Gains.quantum n d h) k D ≤ 1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134 := by
  have m0 : 0 ≤ mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have N : min C.blocks C.opens ≤ 2 ^ 64 := (min_le_right ..).trans ho
  have w : ((law21.charged C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ 1 / 2 ^ 135 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N) (by unfold law21; positivity) : _ ≤ 2 ^ 64 * law21.eps).trans (by norm_num [law21])
  have c := core_figure_gen (d := d) hL hb ho hn D hY (tilted_le N ho) w
  have e : ((law21.a : ℝ) - 1) / law21.a = 511 / 512 := by norm_num [law21]
  rw [e] at c
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg (m0.trans hY) (by positivity)
  have z : (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (511 / 512 : ℝ) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) :=
    (mul_rpow (by norm_num) z0).trans_le (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (rpow_nonneg z0 _))
  refine c.trans ?_
  have := rpow_nonneg z0 (511 / 512)
  generalize (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) = Z at *
  generalize (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (511 / 512 : ℝ) = Z' at *
  norm_num; nlinarith
theorem core_nonneg (C v n D) : 0 ≤ coreBound C law21 v n D := by
  have := dithered_nonneg
  unfold coreBound eMatrix law21; dsimp only; positivity
theorem figure_of (met : Met) (quantum : Quantum) : Figure := fun C hh hb ho B n d h M Y hB hs hn hY => by
  refine (quantum C law21 4096 met.1 met.2.1 met.2.2 (by norm_num) (by norm_num) B n d h M hB hs).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul])
  have c := core_figure met.1 (by omega) ho (n := n) (d := d) (h := h) (k := 34 * (C.opens + M) + 74) (by omega) _ (hY κ (mem_range.1 hκ))
  refine add_le_add eTable_le (mul_le_mul (moves_le hh) ?_ (rpow_nonneg ?_ _) (by norm_num))
  · rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]; exact rpow_le_rpow (core_nonneg ..) c (by norm_num)
  · exact core_nonneg ..
end Moulin.Proof.Lines.Chain
