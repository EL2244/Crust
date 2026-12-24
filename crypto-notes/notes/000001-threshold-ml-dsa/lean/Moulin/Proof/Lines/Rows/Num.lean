import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Lines.Chain.TopNum
import Moulin.Proof.Lines.Rows.Top
open Common Common.Hop Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Shared.Games Common Moulin.Proof.Lines.Box Finset Real
open Common (Gains Sends)
set_option exponentiation.threshold 6000
theorem psibar_le_exp {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 2 ^ 16) : psibar a ≤ exp (a ^ 2 * (98 / 10 ^ 14)) := by
  have l0 := (Move.lam_pos h1).le
  have l1 := Move.lam_le h1 h2
  have l : Move.lam a ≤ a ^ 2 * (31913 / 10 ^ 27) := by
    rw [Move.lam, Move.sW_sq, div_le_iff₀ (by norm_num)]; nlinarith
  have x : 1 - Move.lam a * 2731061900 = Move.ex a := by unfold Move.ex; ring
  have x0 : 0 < Move.ex a := by nlinarith
  have i : (Move.ex a)⁻¹ ≤ 1 + Move.lam a * 2732200000 := by rw [inv_le_iff_one_le_mul₀ x0, ← x]; nlinarith
  have p : Move.ex a ^ (-1 / 2 : ℝ) ≤ exp (Move.lam a * 1366100000) := by
    rw [rpow_def_of_pos x0]; refine exp_le_exp.2 ?_
    have := one_sub_inv_le_log_of_pos x0
    linarith
  have b : exp (Move.lam a * (320 * 250040) / Move.ex a) ≤ exp (Move.lam a * 80050000) :=
    exp_le_exp.2 (by rw [div_le_iff₀ x0, ← x]; nlinarith)
  have c : Move.Psi a ^ 21 ≤ exp (21 * (Move.lam a * 1366100000 + Move.lam a * 80050000)) := by
    rw [show (21 : ℝ) = (21 : ℕ) by norm_num, exp_nat_mul, exp_add]
    exact pow_le_pow_left₀ (mul_nonneg (rpow_nonneg x0.le _) (exp_pos _).le) (mul_le_mul p b (exp_pos _).le (exp_pos _).le) 21
  have d : exp (21 * (Move.lam a * 1366100000 + Move.lam a * 80050000)) + 1 / 2 ^ 100 ≤
      exp (21 * (Move.lam a * 1366100000 + Move.lam a * 80050000)) * exp (1 / 2 ^ 100) := by
    have := add_one_le_exp (1 / 2 ^ 100 : ℝ)
    have := one_le_exp (x := 21 * (Move.lam a * 1366100000 + Move.lam a * 80050000)) (by positivity)
    nlinarith
  rw [Move.psibar_eq]
  refine (mul_le_mul_of_nonneg_left ((add_le_add c le_rfl).trans d) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by nlinarith)
theorem moves_le_exp {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 2 ^ 16) (k : ℕ) :
    psibar a ^ ((1 + k) / a : ℝ) ≤ exp ((1 + k) * a * (98 / 10 ^ 14)) := by
  refine (rpow_le_rpow (psibar_nonneg _) (psibar_le_exp h1 h2) (by positivity)).trans_eq ?_
  rw [← exp_mul]; congr 1; field_simp
theorem tilted_le60 {k m : ℕ} (h : k ≤ 2 ^ 60) (h' : m ≤ 2 ^ 60) : (law21.s0 ^ k * law21.σ ^ m) ^ (1 / (law21.a : ℝ)) ≤ 1.00221 := by
  rw [show (law21.a : ℝ) = 512 by norm_num [law21]]
  refine (rpow_le_rpow (by positivity) (mul_le_mul (pow_le_exp (by positivity) (N := 2 ^ 60) (by exact_mod_cast h))
    (pow_le_exp (by positivity) (N := 2 ^ 60) (by exact_mod_cast h')) (by positivity) (exp_pos _).le) (by norm_num)).trans ?_
  rw [← exp_add, ← exp_mul]; exact exp_le (by norm_num) (by norm_num) (by norm_num)
def Small (v : Gains) (n m : ℕ) : Prop :=
  0 ≤ v.freshE 1 n m eCell ∧ v.freshE 1 n m eCell ≤ 1 / 2 ^ 4996 ∧ 0 ≤ v.freshX 1 n m eCell ∧ v.freshX 1 n m eCell ≤ √(1 / 2 ^ 4996)
theorem core_figure_gen {C : Caps} {L : Constants} (hP : Premises L) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 60)
    {v : Gains} {n : ℕ} (hv : Small v n C.opens) {Y t e : ℝ} (m0 : 0 ≤ Y)
    (ht : (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) ≤ t)
    (he : L.charged C.blocks C.opens * L.eps ≤ e) :
    coreOf C L v n Y ≤ 1 / 2 ^ 198 + 1.00001 * (t * (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (((L.a : ℝ) - 1) / L.a) + e) := by
  obtain ⟨s1, σ1, e0, a2, -, -⟩ := hP.1
  obtain ⟨e0', e1, x0, x1⟩ := hv
  have s0 := mul_nonneg (pow_nonneg swapped_nonneg C.opens) m0
  have y := (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) x0) (add_le_add (sqrt_le_sqrt (add_le_add le_rfl e1)) x1) 2).trans
    (root_le s0 (by positivity) le_rfl)
  have y' : (1 + 1 / 2 ^ 20) * (swapped ^ C.opens * Y) + 2 ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
    have := mul_le_mul_of_nonneg_right (swapped_le (ho.trans (by norm_num))) m0
    have t : 2 ^ 21 * (1 / 2 ^ 4996) ≤ (1.00001 * (1 / 2 ^ 4900) : ℝ) := by norm_num
    generalize (1 / 2 ^ 4996 : ℝ) = u' at *; generalize (1 / 2 ^ 4900 : ℝ) = u'' at *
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
theorem core_figure {C : Caps} (hP : Premises law21) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 60) {v : Gains} {n : ℕ}
    (hv : Small v n C.opens) {Y : ℝ} (m0 : 0 ≤ Y) :
    coreOf C law21 v n Y ≤ 1.00225 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + (1 + C.opens) / 2 ^ 198 := by
  have N : min C.blocks C.opens ≤ 2 ^ 60 := (min_le_right ..).trans ho
  have w : ((law21.charged C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ C.opens * (1 / 2 ^ 199) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right ..) (by unfold law21; positivity)
  have c := core_figure_gen hP hb ho hv m0 (tilted_le60 N ho) w
  have e : ((law21.a : ℝ) - 1) / law21.a = 511 / 512 := by norm_num [law21]
  rw [e] at c
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg m0 (by positivity)
  have z : (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (511 / 512 : ℝ) ≤ 1.00001 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) :=
    (mul_rpow (by norm_num) z0).trans_le (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (rpow_nonneg z0 _))
  refine c.trans ?_
  have := rpow_nonneg z0 (511 / 512)
  have : (0 : ℝ) ≤ C.opens := by positivity
  generalize (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) = Z at *
  generalize (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (511 / 512 : ℝ) = Z' at *
  generalize (C.opens : ℝ) = K at *
  norm_num; nlinarith
theorem small_of {e : ℝ} {m : ℕ} (e0 : 0 ≤ e) (e1 : e ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : 0 ≤ e * m * eCell ∧ e * m * eCell ≤ 1 / 2 ^ 4996 :=
  ⟨by unfold eCell; positivity, (mul_le_mul_of_nonneg_right (mul_le_mul e1 (show (m : ℝ) ≤ 2 ^ 60 by exact_mod_cast hm)
    (by positivity) (by positivity)) (by unfold eCell; positivity)).trans (by norm_num [eCell])⟩
theorem small_counted {q n m : ℕ} (h : q + n ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : Small (Gains.counted q) n m := by
  have := small_of (e := ((1 : ℕ) : ℝ) * q + n) (by positivity) (by push_cast; rw [one_mul]; exact_mod_cast h) hm
  exact ⟨this.1, this.2, le_rfl, sqrt_nonneg _⟩
theorem small_quantum {q d h n m : ℕ} (hn : q + (n + h) ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : Small (Gains.quantum q d h) n m := by
  have := small_of (e := ((1 : ℕ) : ℝ) * q + (n + (1 : ℕ) * h)) (by positivity)
    (by push_cast; rw [one_mul, one_mul]; exact_mod_cast hn) hm
  exact ⟨this.1, this.2, sqrt_nonneg _, sqrt_le_sqrt this.2⟩
theorem signs_figure_gen (C : Caps) {L : Constants} (hP : Premises L) (hF : Fits) (hM : Matrices) {a : ℝ} (h1 : 1 < a)
    (h2 : a ≤ 2 ^ 16) (hb : Kit.m * C.blocks ≤ 2 ^ 69) (ho : C.opens ≤ 2 ^ 60)
    (B : Box.Caller) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOra B) (hs : Sends Call.isOra B M)
    (small : Small v (34 * C.opens + 6) C.opens) {Y t e : ℝ}
    (hY : (plain C fun A => keyLaw.map (Common.image A)).chance ((toCore C).run B) ≤ Y)
    (ht : (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) ≤ t)
    (he : L.charged C.blocks C.opens * L.eps ≤ e) :
    (signs (one C)).chance B ≤ 1 / 2 ^ 1000 + exp ((1 + C.resharings) * a * (98 / 10 ^ 14)) *
      (1 / 2 ^ 198 + 1.00001 * (t * (1.00001 * (Y + 1 / 2 ^ 4900)) ^ (((L.a : ℝ) - 1) / L.a) + e)) ^ (1 - 1 / a) := by
  have m0 := (chance_nonneg _ _).trans hY
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c0 : 0 ≤ coreOf C L v (34 * C.opens + 6) Y := by
    have := dithered_nonneg
    have : 0 ≤ L.s0 := zero_le_one.trans hP.1.1
    have : 0 ≤ L.σ := zero_le_one.trans hP.1.2.1
    have : 0 ≤ L.eps := hP.1.2.2.1
    unfold coreOf eMatrix; positivity
  exact (signs_le tools hP hF hM C h1 h2 B v M hv hs hY).trans (add_le_add eTable_le
    (mul_le_mul (moves_le_exp h1 h2 _) (rpow_le_rpow c0 (core_figure_gen hP hb ho small m0 ht he) θ) (rpow_nonneg c0 _)
      (exp_pos _).le))
theorem signs_figure (met : Met) (C : Caps) {a : ℝ} (h1 : 1 < a) (h2 : a ≤ 2 ^ 16) (hb : Kit.m * C.blocks ≤ 2 ^ 69)
    (ho : C.opens ≤ 2 ^ 60) (B : Box.Caller) (v : Gains) (M : ℕ) (hv : v.Bounds Call.isOra B) (hs : Sends Call.isOra B M)
    (small : Small v (34 * C.opens + 6) C.opens) {Y : ℝ}
    (hY : (plain C fun A => keyLaw.map (Common.image A)).chance ((toCore C).run B) ≤ Y) :
    (signs (one C)).chance B ≤ 1 / 2 ^ 1000 + exp ((1 + C.resharings) * a * (98 / 10 ^ 14)) *
      (1.00225 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + (1 + C.opens) / 2 ^ 198) ^ (1 - 1 / a) := by
  have m0 := (chance_nonneg _ _).trans hY
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c0 : 0 ≤ coreOf C law21 v (34 * C.opens + 6) Y := by
    have := dithered_nonneg
    unfold coreOf eMatrix law21; dsimp only; positivity
  exact (signs_le tools met.1 met.2.1 met.2.2 C h1 h2 B v M hv hs hY).trans (add_le_add eTable_le
    (mul_le_mul (moves_le_exp h1 h2 _) (rpow_le_rpow c0 (core_figure met.1 hb ho small m0) θ) (rpow_nonneg c0 _) (exp_pos _).le))
end Moulin.Proof.Lines.Rows
end
