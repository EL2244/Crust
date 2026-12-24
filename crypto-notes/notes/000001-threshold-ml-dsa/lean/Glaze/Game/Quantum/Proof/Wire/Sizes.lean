import Glaze.Game.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Proof.Joined.Sizes
/-! # All oracles in superposition: the bound in numbers -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common Real JointTest _root_.Quantum OnEngine Joining

theorem tossLoss_le (h : TossSizes) : ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ c ≤ 2 ^ 96, ∀ m ≤ 2 ^ 72, tossLoss (.quantum q d c) m ≤ 1 / 2 ^ 119 := by
  intro q hq d hd c hc m hm
  obtain ⟨hx, he⟩ := h q hq d hd c hc (4 * m) (by omega)
  have x0 : 0 ≤ tossRoot (.quantum q d c) 128 (4 * m) (2 ^ 512) (2 ^ 512) := by
    simp only [tossRoot, Gains.quantum]; positivity
  unfold tossLoss
  dsimp only
  generalize tossRoot (.quantum q d c) 128 (4 * m) (2 ^ 512) (2 ^ 512) = x at hx x0
  generalize tossPlain (.quantum q d c) 128 (4 * m) (2 ^ 512) (2 ^ 512) (2 ^ 512) = e at he
  have r : √(1 + e) ≤ 1.01 := sqrt_le_iff.2 ⟨by norm_num, (add_le_add_right he 1).trans (by norm_num)⟩
  have a : 2 * x * √(1 + e) ≤ 2 * (1 / 2 ^ 121) * 1.01 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) r (sqrt_nonneg _) (by norm_num)
  have b : x ^ 2 ≤ (1 / 2 ^ 121) ^ 2 := pow_le_pow_left₀ x0 hx 2
  have k : (1 / 2 ^ 123 + 2 * (1 / 2 ^ 121) * 1.01 + (1 / 2 ^ 121) ^ 2 : ℝ) ≤ 1 / 2 ^ 119 := by norm_num
  linarith only [he, a, b, k]
/-- The arithmetic of the three lines, with room for the tosses. -/
theorem figures_with {q d h : ℕ} {s e f b y a : ℝ} (he : q ≤ 2 ^ 128 → e ≤ 1 / 2 ^ 66 + 1 / 2 ^ 118) (f0 : 0 ≤ f) (f1 : f ≤ 1.0003) (y0 : 0 ≤ y) (a0 : 0 ≤ a)
    (hb : q ≤ 2 ^ 128 → b ≤ (y + a + 77 / 2 ^ 32) ^ 2) (ha : q ≤ 2 ^ 96 → a ≤ 1.3156 / 2 ^ 15)
    (hz : q ≤ 2 ^ 128 → b ≤ (y + otherRoots q d h) ^ 2) : InFigures q d h (s + e + f * b) s y a := by
  have up (c : q ≤ 2 ^ 128) := (mul_le_mul_of_nonneg_left (hb c) f0).trans (mul_le_mul_of_nonneg_right f1 (sq_nonneg _))
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have u := (mul_le_mul_of_nonneg_left (hz c) f0).trans (mul_le_mul_of_nonneg_right f1 (sq_nonneg _))
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 118 : ℝ) ≤ 1.001 / 2 ^ 66 := by norm_num
    linarith only [u, k, he c]
  · have e := Fixed.le_rpow_of (x := -51.4) (y := 1.51 / 2 ^ 52) 5 257 (by norm_num) (by norm_num) (by norm_num)
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 118 + 1.0003 * (77 / 2 ^ 32) ^ 2 : ℝ) ≤ 1.51 / 2 ^ 52 := by norm_num
    have u := up c
    rw [add_sq] at u
    linarith only [e, k, u, he c]
  · have e := Fixed.le_rpow_of (x := -29.2) (y := 1.74 / 2 ^ 30) 5 146 (by norm_num) (by norm_num) (by norm_num)
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 118 + 1.0003 * (1.317 / 2 ^ 15) ^ 2 : ℝ) ≤ 1.74 / 2 ^ 30 := by norm_num
    have k' : (1.3156 / 2 ^ 15 + 77 / 2 ^ 32 : ℝ) ≤ 1.317 / 2 ^ 15 := by norm_num
    have c' : q ≤ 2 ^ 128 := c.trans (by norm_num)
    have u := (up c').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (add_nonneg y0 a0) (by norm_num))
      (show _ ≤ y + 1.317 / 2 ^ 15 by linarith only [k', ha c]) 2) (by norm_num))
    rw [add_sq] at u
    linarith only [e, k, u, he c', y0]
attribute [local irreducible] allAdvantages tossLoss joinedBound in
theorem allSizes_of (h : TossSizes) : AllSizes := by
  refine ⟨tossLoss_le h, ?_⟩
  intro Γ P M C R Φ A n Qr r q d c l m x c' z hx
  have split (y : ℝ) : allTotal r A (.quantum q d c) m y = allAdvantages r A +
      (128 * (MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover.card / 2 ^ 294 + Moulin.Engine.soundnessError r +
        Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + 256 * m / Fintype.card Φ.Tag + tossLoss (.quantum q d c) m) + Moulin.Engine.factor r * y := by
    unfold allTotal; ring
  rw [split]
  refine figures_with (fun hq => ?_) (exp_pos _).le (OnEngine.small r z.counts.2.1 0 (Nat.zero_le _)).1 (sqrt_nonneg _)
    (mul_nonneg (by norm_num) (rpow_nonneg (add_nonneg proofRoot_nonneg (sqrt_nonneg _)) _)) (joined_le z · hx) (argumentRoot_le z) (joined_scaled z · hx)
  have s := OnWire.small _ Φ r m 0 z.counts.2.1 z.counts.2.2.2.2.2.1 (Nat.zero_le _) z.specified.2.2
  have t := tossLoss_le h q hq d z.counts.2.2.1 c ((Nat.le_add_right ..).trans z.counts.2.2.2.1) m z.counts.2.2.2.2.2.1
  have g : (256 * m / Fintype.card Φ.Tag : ℝ) ≤ MoulinUnaided.EngineWire.guesses Φ m 0 := le_add_of_nonneg_right (by positivity)
  have k : (1 / 2 ^ 148 + 1 / 2 ^ 119 : ℝ) ≤ 1 / 2 ^ 118 := by norm_num
  linarith only [s, t, g, k]
attribute [local irreducible] allTotal allAdvantages OnWire.forgery wholeForger hardness joinedBound stripped strippedLaw in
theorem allInFigures_of (hz : AllSizes) (h : AllSecure) : AllInFigures := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d c l m sub u b hk meets c' z
  subst hk
  obtain ⟨fit, tame⟩ := fits_of_specified z.specified.1
  have s := (h Γ P oneKey 256 C R n Qr Φ r U j Z V ν 𝒜 q d c l m sub u b _ fit tame (pow_nonneg (by norm_num) _) (by norm_num) meets).2.1
  have f := hz.2 Γ _ _ C R Φ (𝒜.plays ν) n Qr r q d c l m _ z ((keyOnly_nonneg ..).trans
    (keyOnly_le_hardness fit U (wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l))))
  exact ⟨fun e => s.trans (f.1 e), fun e => s.trans (f.2.1 e), fun e => s.trans (f.2.2 e)⟩
end Glaze.Game.Quantum.Tossing
