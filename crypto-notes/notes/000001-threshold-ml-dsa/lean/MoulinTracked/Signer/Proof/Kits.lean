import MoulinTracked.Signer.Proof.Top
import MoulinTracked.Signer.Witness.Statement
import MoulinTracked.Main
import Moulin.Proof.Lines.Chain.TestedLines
import Moulin.Proof.Lines.Chain.StockRejects
import Moulin.Proof.Lines.Chain.Stock
/-! # The three kits -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Real
open scoped ENNReal
open Moulin.Proof.Lines (OnLines)

theorem leaves_of [K : Kit] [W : Widths] {v s : ℕ} (hv : K.source.variance = v) (hs : K.source.split = s) {d : ℕ × ℕ} {Λ f : ℕ}
    (h : 0 < f ∧ 0 < Λ ∧ 4000 * s * (f * Moulin.P) ^ 2 + 4000 * v * (q * Λ) ^ 2 ≤ s * 160 * 66 ^ 2 * Moulin.Proof.Lines.Chain.Dither.squares d ∧
      (1 ≤ d.1 ∧ d.2 ≤ Sampler.w (d.1 + 1)) ∧ (Sampler.weights d.1 d.2).length ≤ 21) : Roomy d Λ f :=
  let a := Moulin.Proof.Lines.Chain.Dither.fit_of (v := v) (s := s) hv hs h
  ⟨h.1, a.chain.1, a.chain.2, a.short, a.room⟩
@[reducible] def widths18 : @Widths lines18 := @Widths.mk lines18 (9182, 1193) (show (0 : ℝ) < 477308375200 by norm_num) (show (0 : ℝ) < 165 by norm_num)
@[reducible] def widths35 : @Widths lines35 := @Widths.mk lines35 (7127, 1391) (show (0 : ℝ) < 435109509120 by norm_num) (show (0 : ℝ) < 24 by norm_num)
@[reducible] def widths4 (k : Size) : @Widths (four k) := @Widths.mk (four k) (0, 0) (show (0 : ℝ) < variance by norm_num [variance]) (show (0 : ℝ) < 160 by norm_num)
@[reducible] def on18 : OnLines := ⟨Lines.p18, 477308375200, 165, by norm_num, by norm_num, _, _, _, _, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
@[reducible] def on35 : OnLines := ⟨Lines.p35, 435109509120, 24, by norm_num, by norm_num, _, _, _, _, .inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem tested18 : @Tested lines18 0.0546 7841 := @tested_new lines18 widths18 _ _ fun s =>
  @Moulin.Proof.Lines.Test.tested18 on18 rfl rfl rfl _ _ (by norm_num) le_rfl .c32 s
theorem tested35 : @Tested lines35 0.0573 7841 := @tested_new lines35 widths35 _ _ fun s =>
  @Moulin.Proof.Lines.Test.tested35 on35 rfl rfl rfl _ _ (by norm_num) le_rfl .c32 s
theorem dithered18 : @Dithered lines18 := ⟨(9182, 1193), by simp,
  @leaves_of lines18 widths18 477308375200 165 rfl rfl _ _ _ (by decide +kernel),
  @leaves_of lines18 widths18 477308375200 165 rfl rfl _ _ _ (by decide +kernel)⟩
theorem dithered35 : @Dithered lines35 := ⟨(7127, 1391), by simp,
  @leaves_of lines35 widths35 435109509120 24 rfl rfl _ _ _ (by decide +kernel),
  @leaves_of lines35 widths35 435109509120 24 rfl rfl _ _ _ (by decide +kernel)⟩
theorem variance_eq : (variance : ℝ) = (472433829120 : ℕ) := by norm_num [variance]
@[reducible] def both : Moulin.Proof.Lines.Kit := { Moulin.Proof.Lines.Stock.kit with
  src := ⟨fun _ => Block.nonce, variance, 160⟩, var_pos := by norm_num [variance], split_pos := by norm_num }
theorem tested4 (k : Size) : @Tested (four k) 0.06273 ⊤ := by
  have h := @Moulin.Proof.Lines.Test.tested_stock both ⟨funext fun i => by fin_cases i <;> rfl, rfl⟩ variance_eq
    (fun c => by cases c <;> rfl) Moulin.Proof.Lines.Chain.law21 (by norm_num [Moulin.Proof.Lines.Chain.law21, Moulin.Proof.Window.NumA.bS64])
    (by norm_num [Moulin.Proof.Lines.Chain.law21, Moulin.Proof.Window.NumA.bS128]) (by simp [Moulin.Proof.Lines.Chain.law21])
  refine @tested_new (four k) (widths4 k) _ _ fun s => ?_
  cases k
  exacts [h .c32 s, h .c128 s]
theorem dithered4 (k : Size) : @Dithered (four k) := by
  cases k
  exacts [⟨(9182, 1193), by simp, @leaves_of (four _) (widths4 _) 472433829120 160 variance_eq rfl _ _ _ (by decide +kernel),
      @leaves_of (four _) (widths4 _) 472433829120 160 variance_eq rfl _ _ _ (by decide +kernel)⟩,
    ⟨(9716, 1050), by simp, @leaves_of (four _) (widths4 _) 472433829120 160 variance_eq rfl _ _ _ (by decide +kernel),
      @leaves_of (four _) (widths4 _) 472433829120 160 variance_eq rfl _ _ _ (by decide +kernel)⟩]
theorem met : Witness.Met := ⟨⟨tested18, dithered18⟩, ⟨tested35, dithered35⟩, fun k => ⟨tested4 k, dithered4 k⟩⟩

theorem grows {x : ℝ} (hx : 0 ≤ x) {n : ℕ} {N : ℝ} (h : n ≤ N) : (1 + x) ^ n ≤ exp (N * x) :=
  (pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) n).trans
    ((exp_nat_mul x n).symm.trans_le (exp_le_exp.2 (mul_le_mul_of_nonneg_right h hx)))
theorem under_of {m p1 r1 p2 r2 p3 r3 a c T E n Q : ℕ} {x : ℚ}
    (chk : 0 < m ∧ 0 < a ∧ c * (p1 / 2 ^ r1 / m + p2 / 2 ^ r2 : ℚ) ≤ a * x ∧ 0 ≤ x ∧ x ≤ 1024 ∧
      (1 + x / 1024 + (x / 1024) ^ 2) ^ 1024 ≤ T / 1000 ∧ c * (p3 / 2 ^ r3 / m : ℚ) ≤ 1 / 2 ^ E) (hn : m * n ≤ c) (hQ : Q ≤ c) :
    ((1 + (p1 : ℝ) / 2 ^ r1) ^ n * (1 + (p2 : ℝ) / 2 ^ r2) ^ Q) ^ (1 / (a : ℝ)) ≤ (T : ℝ) / 1000 ∧
      n * ((p3 : ℝ) / 2 ^ r3) ≤ 1 / 2 ^ E := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := chk
  have c3 := (Rat.cast_le (K := ℝ)).2 c3; have c6 := (Rat.cast_le (K := ℝ)).2 c6; have c7 := (Rat.cast_le (K := ℝ)).2 c7
  push_cast at c3 c6 c7
  have m0 : (0 : ℝ) < m := by exact_mod_cast c1
  have a0 : (0 : ℝ) < a := by exact_mod_cast c2
  have hn' : (n : ℝ) ≤ c / m := by rw [le_div_iff₀ m0, mul_comm]; exact_mod_cast hn
  have hQ' : (Q : ℝ) ≤ c := by exact_mod_cast hQ
  have s0 : (0 : ℝ) ≤ p1 / 2 ^ r1 := by positivity
  have u0 : (0 : ℝ) ≤ p2 / 2 ^ r2 := by positivity
  have e0 : (0 : ℝ) ≤ p3 / 2 ^ r3 := by positivity
  generalize (p1 : ℝ) / 2 ^ r1 = s at *; generalize (p2 : ℝ) / 2 ^ r2 = u at *; generalize (p3 : ℝ) / 2 ^ r3 = e at *
  refine ⟨?_, (mul_le_mul_of_nonneg_right hn' e0).trans (by rw [div_mul_eq_mul_div, mul_div_assoc]; exact c7)⟩
  have h := mul_le_mul (grows s0 hn') (grows u0 hQ') (by positivity) (exp_pos _).le
  refine (rpow_le_rpow (by positivity) h (by positivity)).trans ?_
  rw [← exp_add, ← exp_mul]
  refine (exp_le_exp.2 ?_).trans ((MoulinTracked.Proof.Game.exp_le_pow (x := x) (r := 1024) (by exact_mod_cast c4) (by norm_num)
    (by exact_mod_cast c5)).trans (by push_cast; exact c6))
  rw [mul_one_div, div_le_iff₀ a0]
  calc _ = c * (s / m + u) := by ring
    _ ≤ _ := c3.trans_eq (mul_comm ..)
theorem frac (p r : ℕ) : ENNReal.ofReal ((p : ℝ) / 2 ^ r) = p / 2 ^ r := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
theorem row_holds [K : Kit] {B0 : ℝ} {D : ℝ≥0∞} (v0 : 0 < K.source.variance) (s0 : 0 < K.source.split) (hT : Tested B0 D) (hD : Dithered)
    (p1 r1 p2 r2 p3 r3 a c T E : ℕ) (x : ℚ) (a2 : 2 ≤ a) (c1 : 2 ^ 60 ≤ c) (c2 : c ≤ 2 ^ 69) {t : ℝ} (ht : (T : ℝ) / 1000 ≤ t)
    (hB : Rejection.General K.source B0 D a (p1 / 2 ^ r1) (p2 / 2 ^ r2) (p3 / 2 ^ r3))
    (chk : 0 < K.m ∧ 0 < a ∧ c * (p1 / 2 ^ r1 / K.m + p2 / 2 ^ r2 : ℚ) ≤ a * x ∧ 0 ≤ x ∧ x ≤ 1024 ∧
      (1 + x / 1024 + (x / 1024) ^ 2) ^ 1024 ≤ T / 1000 ∧ c * (p3 / 2 ^ r3 / K.m : ℚ) ≤ 1 / 2 ^ E) :
    Holds (Within c) (fun _ => ⟨a, t, 1 / 2 ^ E⟩) ∧ Holds (Within c) fun C => ⟨a, t, C.blocks * (p3 / 2 ^ r3)⟩ := by
  have one (p r : ℕ) : ENNReal.ofReal (1 + (p : ℝ) / 2 ^ r) = 1 + p / 2 ^ r := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), frac, ENNReal.ofReal_one]
  have e (n Q : ℕ) : ENNReal.ofReal ((1 + (p1 : ℝ) / 2 ^ r1) ^ n * (1 + (p2 : ℝ) / 2 ^ r2) ^ Q) =
      (1 + p1 / 2 ^ r1) ^ n * (1 + p2 / 2 ^ r2) ^ Q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), one, one]
  have go := @holds_of K B0 D a (p1 / 2 ^ r1) (p2 / 2 ^ r2) (p3 / 2 ^ r3) (fun n _ => n) v0 s0 a2 (by positivity)
    (by positivity) (by positivity) (fun _ _ => le_rfl) hT hD (by simp only [e, frac]; exact hB)
  exact ⟨go fun C h => let u := under_of chk h.1 (h.2.trans c1); ⟨h.1.trans c2, h.2, rfl, u.1.trans ht, u.2⟩,
    go fun C h => ⟨h.1.trans c2, h.2, rfl, (under_of chk h.1 (h.2.trans c1)).1.trans ht, le_rfl⟩⟩
theorem row0 : @Holds lines18 (@Within lines18 (2 ^ 60)) (fun _ => ⟨1680, 1.040, 1 / 2 ^ 130⟩) ∧
    @Holds lines18 (@Within lines18 (2 ^ 60)) fun C => ⟨1680, 1.040, C.blocks * ((59 : ℕ) / 2 ^ 188)⟩ :=
  @row_holds lines18 _ _ widths18.var_pos widths18.split_pos tested18 dithered18 197 54 395 65 59 188 1680 _ 1040 130 (40769 / 2 ^ 20)
      (by norm_num) le_rfl (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.1.1 <;> rfl) (by decide +kernel)
theorem row1 : @Holds lines18 (@Within lines18 (2 ^ 64)) (fun _ => ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
    @Holds lines18 (@Within lines18 (2 ^ 64)) fun C => ⟨672, 1.216, C.blocks * ((29 : ℕ) / 2 ^ 192)⟩ :=
  @row_holds lines18 _ _ widths18.var_pos widths18.split_pos tested18 dithered18 45 55 275 67 29 192 672 _ 1216 131 (204694 / 2 ^ 20)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection18.2.1.1 <;> rfl) (by decide +kernel)
theorem row2 : @Holds lines35 (@Within lines35 (2 ^ 60)) (fun _ => ⟨464, 1.037, 1 / 2 ^ 128⟩) ∧
    @Holds lines35 (@Within lines35 (2 ^ 60)) fun C => ⟨464, 1.037, C.blocks * ((29 : ℕ) / 2 ^ 185)⟩ :=
  @row_holds lines35 _ _ widths35.var_pos widths35.split_pos tested35 dithered35 391 57 111 65 29 185 464 _ 1037 128 (37293 / 2 ^ 20)
      (by norm_num) le_rfl (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection35.1.1 <;> rfl) (by decide +kernel)
theorem row3 : @Holds lines35 (@Within lines35 (2 ^ 64)) (fun _ => ⟨256, 1.355, 1 / 2 ^ 128⟩) ∧
    @Holds lines35 (@Within lines35 (2 ^ 64)) fun C => ⟨256, 1.355, C.blocks * ((57 : ℕ) / 2 ^ 190)⟩ :=
  @row_holds lines35 _ _ widths35.var_pos widths35.split_pos tested35 dithered35 407 59 375 68 57 190 256 _ 1355 128 (318277 / 2 ^ 20)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by simp only [Nat.cast_ofNat]; convert MoulinTracked.rejection35.2.1.1 <;> rfl) (by decide +kernel)
theorem lines18_holds : Lines18 := ⟨row0.1, row1.1⟩
theorem lines35_holds : Lines35 := ⟨row2.1, row3.1⟩
theorem perBlock : PerBlock := ⟨⟨row0.2, row1.2⟩, row2.2, row3.2⟩
theorem four_holds : Four := fun k => by
  have src : (four k).source = Moulin.Proof.Lines.Stock.kit.src := by
    show Rejection.Source.mk _ _ _ = Rejection.Source.mk _ _ _
    exact congr (congr (congrArg _ (funext fun _ => funext fun β => funext fun j => IdealSigner.nonce_eq β j)) variance_eq) rfl
  refine @holds_of (four k) 0.06273 ⊤ 512 (1 / 2 ^ 63) (1 / 2 ^ 60) (1 / 2 ^ 199) min (widths4 k).var_pos (widths4 k).split_pos (by norm_num)
    (by positivity) (by positivity) (by positivity) min_le_left (tested4 k) (dithered4 k) ?_ _ _ fun C h => ⟨h.1.trans (by norm_num), h.2, rfl, ?_, ?_⟩
  · rw [src]; exact Moulin.Proof.Lines.Stock.rejects.2.2.2.2.2
  · have q : (C.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h.2
    have n : ((min C.blocks C.attempts : ℕ) : ℝ) ≤ 2 ^ 60 := (Nat.cast_le.2 (min_le_right ..)).trans q
    refine (rpow_le_rpow (by positivity) (mul_le_mul (grows (by positivity) n) (grows (by positivity) q) (by positivity) (exp_pos _).le)
      (by positivity)).trans ?_
    rw [← exp_add, ← exp_mul]
    refine (exp_le_exp.2 (show _ ≤ (0.0022 : ℝ) by norm_num)).trans ((MoulinTracked.Proof.Game.exp_le_pow (r := 1) (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num))
  · rw [mul_one_div]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 (min_le_right ..)) (by positivity)
end MoulinTracked.Signer
