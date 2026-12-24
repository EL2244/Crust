import MoulinUnaided.Proof.Released.Joined
import Moulin.IdealSigner.Proof.Released.Top
/-! # Late approval in numbers -/
noncomputable section
namespace MoulinUnaided.Released
open Common Common.Threshold Moulin
open IdealSigner.Released (late toLattices toForgery late_figure)
set_option exponentiation.threshold 4000

theorem added_small {Q : Caps} {n M : ℕ} (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22) (hb : Q.batches ≤ 2 ^ 55) (ha : Q.attempts ≤ 2 ^ 60)
    (hn : n + M ≤ 2 ^ 180) : 0 ≤ Q.extra n M ∧ Q.extra n M + 1 / 2 ^ 137 + 1 / 2 ^ 149 ≤ 1 / 2 ^ 71 ∧ 0 ≤ hashed n M ∧ hashed n M ≤ 2 ^ 193 := by
  have x : hashed n M ≤ 2 ^ 193 := by
    have : ((n + 462 * M + 64 * (96 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 193 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this; linarith
  have x0 : 1 ≤ hashed n M := by unfold hashed; have := n.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
  have y : hashed n M * (hashed n M - 1) ≤ 2 ^ 193 * 2 ^ 193 := mul_le_mul x (by linarith) (by linarith) (by positivity)
  have r : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast hr
  have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast hb
  have a : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast ha
  have c : Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / 16476570255361 ^ 3 := by
    rw [Caps.checks, h1, show ((Moulin.P : ℕ) : ℝ) = 16476570255361 by norm_num]
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
  have z : hashed n M * (hashed n M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 193 * 2 ^ 193 / 2 / 2 ^ 512 := by gcongr
  have p : 0 ≤ hashed n M * (hashed n M - 1) := mul_nonneg (by linarith) (by linarith)
  exact ⟨add_nonneg (by positivity) (by unfold Caps.checks; positivity),
    (add_le_add (add_le_add (add_le_add z c) le_rfl) le_rfl).trans (by norm_num), by linarith, x⟩
/-- The figure over the board, with room for the guesses on real messages. -/
theorem board_figure (s : Secure) (pos : IdealSigner.Released.Positive) {Q : Caps} (C A) {n M : ℕ} (h1 : Q.names = 1) (hr : Q.resharings ≤ 2 ^ 22)
    (hb : Q.batches ≤ 2 ^ 55) (ha : Q.attempts ≤ 2 ^ 60) (hn : ∀ i, Law.Calls Move.isOracle (A i) n) (hM : Sends Move.isOracle A M)
    (le : n + M ≤ 2 ^ 180) : ∀ Y ∈ [toLattices Q.signer (reduction Q C A), toForgery Q.signer (reduction Q C A)],
    0 ≤ Y + 1 / 2 ^ 199 ∧ forgery Q C A + 1 / 2 ^ 149 ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 := by
  obtain ⟨e0, e, h0, h⟩ := added_small h1 hr hb ha le
  obtain ⟨a, b⟩ := s Q C A 4096 n M ⟨h1, ⟨ha, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩, hn, hM, by omega⟩
  have one : forgery Q C A - Q.extra n M ≤ 1 :=
    sub_le_self _ e0 |>.trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
  have t : 2.545 * (2 ^ 193 / 2 ^ 512) + 1 / 2 ^ 198 + 1 / 2 ^ 4000 ≤ (2.545 * (1 / 2 ^ 199) : ℝ) := by norm_num
  have u : hashed n M / 2 ^ 512 ≤ 2 ^ 193 / 2 ^ 512 := by gcongr
  have u0 : 0 ≤ hashed n M / 2 ^ 512 := by positivity
  have v : (0 : ℝ) ≤ 1 / 2 ^ 4000 := by positivity
  have fin {Y Y' : ℝ} (p : 0 ≤ late Y') (q : late Y' + 1 / 2 ^ 4000 ≤ 2.545 * (Y + 1 / 2 ^ 199))
      (l : forgery Q C A ≤ IdealSigner.bound Q.resharings Q.attempts 4096 (late Y') + Q.extra n M) :
      0 ≤ Y + 1 / 2 ^ 199 ∧ forgery Q C A + 1 / 2 ^ 149 ≤ 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71 :=
    ⟨by linarith, by linarith [late_figure hr ha one p q (sub_le_iff_le_add.2 l)]⟩
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C A) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  generalize (1 : ℝ) / 2 ^ 4000 = w at *; generalize (2 : ℝ) ^ 193 / 2 ^ 512 = w' at *
  exact ⟨fin (pos _ _) (by unfold late; linarith) a, fin (by unfold late; positivity) (by unfold late; linarith) b⟩
theorem wireFigure_of (h : OnWire) (s : Secure) (pos : IdealSigner.Released.Positive) : WireFigure :=
  fun f Q C A n M h1 hr hb ha hA hn hM le Y hY => by
  have c := wireCounted f Q A n M hn hM
  have := (board_figure s pos C (overBoard f Q A) h1 hr hb ha c.1 c.2 le Y hY).2
  have k := h f Q C A hA
  unfold wireCost at k
  linarith
end MoulinUnaided.Released

namespace MoulinUnaided.Joined.Late
open Common Common.Threshold Moulin
attribute [local irreducible] reduce Law.Calls
theorem figure (hS : ToScheme) (s : Released.Secure) (pos : IdealSigner.Released.Positive) : Figure :=
  fun Q Z C R n A k M ok h1 hr hb ha hn hm h3 h4 le Y hY => by
  have c := counted Q Z C R n A k M h3 h4
  obtain ⟨y, b⟩ := Released.board_figure s pos C (reduce Q n A) h1 hr hb ha c.1 c.2 le Y hY
  obtain ⟨f, t⟩ := Joined.small n hn Z.n hm _ le_rfl
  have p := Real.rpow_nonneg y (0.9978 : ℝ)
  have w := (hS Q Z C R n A ok).trans (total_mono (y := 2.6 * (Y + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 71)
    ((le_add_of_nonneg_right (by positivity)).trans b))
  have := mul_le_mul_of_nonneg_right f p
  unfold total at w; unfold learnings
  linarith
end MoulinUnaided.Joined.Late
