import Glaze.Game.Closed.Main
import Glaze.Game.Statement.Published
import JointTest.Proof.Published
/-! # The closed bounds at the published form of SelfTargetMSIS -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

theorem hardness_le_published {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) {k : ℕ}
    (h : ∀ o x, Law.Calls (fun _ => true) (B o x) k) : hardness U B ≤ published U B (Ladder.oracleLoss (k + 3)) := by
  unfold hardness published
  split_ifs
  · exact add_le_add_right (JointTest.Proof.joins B k h _).1 _
  · exact mul_le_mul_of_nonneg_left (add_le_add_right (JointTest.Proof.joins B k h _).1 _) (by positivity)
theorem factor_mono {c b x y s t : ℝ} (hc : 0 ≤ c) (h : x ≤ y) : c * max b (x + s + t) ≤ c * max b (y + s + t) := by gcongr
theorem publishedOverCoins : PublishedOverCoins := by
  intro ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt
  obtain ⟨h, c⟩ := Closed.Main.overCoins ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt
  refine ⟨h.trans (add_le_add_right (factor_mono ?_ (hardness_le_published U _ c)) _), c, fun known => (JointTest.Proof.joins _ _ c known).2⟩
  simp only [Numbers.proved]; positivity
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Common.Law.Calls All.unseeded Draws.recast hardness published in
theorem publishedPrinted : PublishedPrinted := by
  intro ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA B
  obtain ⟨h, c⟩ := Closed.Main.allPrinted ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA
  exact ⟨h.trans (OnWire.total_mono (add_le_add_right (add_le_add_right (factor_mono (by positivity) (hardness_le_published U _ c)) _) _)),
    c, fun known => (JointTest.Proof.joins _ _ c known).2⟩
set_option exponentiation.threshold 600 in
theorem price_le {x y : ℝ} (hx : 2 ^ 23 ≤ x) (cap : x ≤ 2 ^ 180) (h0 : 0 ≤ y) (hy : y ≤ 2 ^ 72) (hxy : 2 ^ 17 * y ≤ x) :
    (x + 2 ^ 22 * y + 3 + 2) ^ 2 / 2 ^ 384 + (x + 2 ^ 22 * y + 3 + 3) / 2 ^ 400 ≤ 1.01 * x / 2 ^ 204 := by
  have e1 : x * x ≤ 2 ^ 180 * x := mul_le_mul_of_nonneg_right cap (by linarith)
  have a : 2 ^ 22 * y + 5 ≤ 2 ^ 95 := by linarith
  have b : 2 ^ 22 * y + 5 ≤ 33 * x := by linarith
  have e2 : (2 ^ 22 * y + 5) * x ≤ 2 ^ 95 * x := mul_le_mul_of_nonneg_right a (by linarith)
  have e3 : (2 ^ 22 * y + 5) * (2 ^ 22 * y + 5) ≤ 2 ^ 95 * (33 * x) := mul_le_mul a b (by linarith) (by positivity)
  have e : (x + 2 ^ 22 * y + 3 + 2) ^ 2 = x * x + 2 * ((2 ^ 22 * y + 5) * x) + (2 ^ 22 * y + 5) * (2 ^ 22 * y + 5) := by ring
  rw [e]; generalize x * x = u at *; generalize (2 ^ 22 * y + 5) * x = v at *; generalize (2 ^ 22 * y + 5) * (2 ^ 22 * y + 5) = w at *
  norm_num at *; linarith
set_option exponentiation.threshold 600 in
theorem price_below {x o : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ o) (h : o ≤ 1.01 * x / 2 ^ 204) :
    2 ^ (0.56 : ℝ) * 1.55 * ((1 + 2⁻¹ ^ 16) * o) ≤ 2⁻¹ ^ 10 * (x / 2 ^ (191.8 : ℝ)) := by
  have f : (2 : ℝ) ^ (0.56 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have e : (2 : ℝ) ^ (191.8 : ℝ) ≤ 2 ^ (192 : ℕ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have g : x / 2 ^ (192 : ℕ) ≤ x / 2 ^ (191.8 : ℝ) := div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos two_pos _) e
  calc _ ≤ (2 : ℝ) * 1.55 * ((1 + 2⁻¹ ^ 16) * (1.01 * x / 2 ^ 204)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right f (by norm_num)) (mul_le_mul_of_nonneg_left h (by norm_num)) (mul_nonneg (by norm_num) h0) (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ ^ 10 * (x / 2 ^ (192 : ℕ)) := by norm_num; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by norm_num)
set_option exponentiation.threshold 600 in
theorem oracleLoss_nonneg (k : ℕ) : 0 ≤ Ladder.oracleLoss k := by
  unfold Ladder.oracleLoss
  exact add_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _)) (div_nonneg (add_nonneg k.cast_nonneg zero_le_three) (pow_nonneg zero_le_two _))
set_option exponentiation.threshold 600 in
theorem publishedPrice : PublishedPrice := by
  intro ρ row L Qa Qs q qM a s cap
  generalize hn : Numbers.proved Qa Qs q qM = n at cap ⊢
  have ha : n.Qa ≤ 2 ^ 72 := hn ▸ a
  have p := price_le (x := n.total) (y := n.Qa) (by exact_mod_cast (by unfold Numbers.total; omega : 2 ^ 23 ≤ n.total)) (by exact_mod_cast cap)
    (by positivity) (by exact_mod_cast ha) (by exact_mod_cast (by unfold Numbers.total; omega : 2 ^ 17 * n.Qa ≤ n.total))
  refine price_below (Nat.cast_nonneg _) (oracleLoss_nonneg _) (le_of_eq_of_le ?_ p)
  simp only [Numbers.oneOracle, Ladder.oracleLoss, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end Glaze.Game
