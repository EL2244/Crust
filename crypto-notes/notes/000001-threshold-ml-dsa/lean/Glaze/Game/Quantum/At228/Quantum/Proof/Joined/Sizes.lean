import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.SizesScaled
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Limits
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Glaze.Game.Proof.Figures.All
import Glaze.Game.Quantum.At228.Proof.Whole
import Glaze.Game.Witness.Specified
import Glaze.Game.Quantum.At228.Whole.Main
import Glaze.Game.Quantum.Proof.Joined.Sizes
/-! # The join with the engine: the bound in numbers -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Fixed setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Sized keyRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Numbers
export Glaze.Game.Quantum.Argument.Numbers (cast_le root_le)
end Glaze.Game.At228.Quantum.Argument.Numbers
namespace Glaze.Game.At228.Quantum.Joining
export Glaze.Game.Quantum.Joining (fits_of_specified moves_le poolRoot_nonneg rootTerm_nonneg row_le seedPlain_le seedPlain_nonneg seedRoot_le seedRoot_nonneg uses_eq)
end Glaze.Game.At228.Quantum.Joining
namespace Glaze.Game.At228.Witness
export Glaze.Game.Witness (one_le_rate)
end Glaze.Game.At228.Witness
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.At228.Quantum.Joining
open Common Real JointTest _root_.Quantum OnEngine
open Argument.Numbers (root_le cast_le)

variable {Γ : Setting} {n : Numbers} {C : Finset (Party Γ.ρ)} {tags Qr r q d h l m g : ℕ} {x : ℝ}
theorem joined_le (z : Sized Γ n tags Qr r d h l m g) (hq : q ≤ 2 ^ 128) (hx : 0 ≤ x) : joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x ≤
    (keyRoot n x + argumentRoot n Γ.ρ.N q d h l + 77 / 2 ^ 32) ^ 2 := by
  obtain ⟨⟨sp, R3, -⟩, hr, -, hd, hh, hl, -⟩ := z
  obtain ⟨N, m7, T⟩ := row_le sp.row
  have main := redrawn_le sp.caps sp.covers.1 hr hq hd hh (moves_le hl).1 N m7 hx (a := n.Qa * honest C)
    (Nat.mul_le_mul sp.caps.counts.1 ((min_le_left ..).trans T)) (seedPlain_le sp.caps.counts.2.2.2.2.2 R3 hh N)
  refine pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (seedRoot_nonneg ..)) ((add_le_add main (seedRoot_le hq hd)).trans (le_of_eq ?_)) 2
  rw [argumentRoot, uses_eq, add_assoc, ← add_div]; norm_num
theorem joined_scaled (z : Sized Γ n tags Qr r d h l m g) (hq : q ≤ 2 ^ 128) (hx : 0 ≤ x) : joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x ≤
    (keyRoot n x + otherRoots q d h) ^ 2 := by
  obtain ⟨⟨sp, R3, -⟩, hr, -, hd, hh, hl, -⟩ := z
  obtain ⟨N, m7, T⟩ := row_le sp.row
  exact pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (seedRoot_nonneg ..)) (redrawn_scaled sp.caps sp.covers.1 hr hq hd hh (moves_le hl).1 N m7 hx
    (Nat.mul_le_mul sp.caps.counts.1 ((min_le_left ..).trans T)) (seedPlain_le sp.caps.counts.2.2.2.2.2 R3 hh N)) 2
theorem joined_under (z : Sized Γ n tags Qr r d h l m g) (hq : q ≤ 2 ^ 128) (hx : 0 ≤ x) : joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x ≤
    (√(keyRoot n x ^ 2 + 10.58 / 2 ^ 36) + 78 / 2 ^ 32) ^ 2 := by
  obtain ⟨⟨sp, R3, -⟩, hr, -, hd, hh, hl, -⟩ := z
  obtain ⟨N, m7, T⟩ := row_le sp.row
  have main := redrawn_under sp.caps sp.covers.1 hr hq hd hh (moves_le hl).1 N m7 hx (a := n.Qa * honest C)
    (Nat.mul_le_mul sp.caps.counts.1 ((min_le_left ..).trans T)) (seedPlain_le sp.caps.counts.2.2.2.2.2 R3 hh N)
  refine pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (seedRoot_nonneg ..)) ((add_le_add main (seedRoot_le hq hd)).trans (le_of_eq ?_)) 2
  rw [add_assoc, ← add_div]; norm_num
theorem argumentRoot_le (z : Sized Γ n tags Qr r d h l m g) (hq : q ≤ 2 ^ 128) : argumentRoot n Γ.ρ.N q d h l ≤ 3.2385 / 2 ^ 18 :=
  argument_power hq z.counts.2.2.1 z.counts.2.2.2.1 (moves_le z.counts.2.2.2.2.1).2
    ((Nat.mul_le_mul (row_le z.specified.1.row).1 z.specified.1.caps.counts.1).trans (by norm_num))
/-- The arithmetic of the four lines. -/
theorem figures_of {s e f b y a : ℝ} (he : e ≤ 1 / 2 ^ 66 + 1 / 2 ^ 148) (f0 : 0 ≤ f) (f1 : f ≤ 1.0003) (y0 : 0 ≤ y) (a0 : 0 ≤ a)
    (hb : q ≤ 2 ^ 128 → b ≤ (y + a + 77 / 2 ^ 32) ^ 2) (ha : q ≤ 2 ^ 128 → a ≤ 3.2385 / 2 ^ 18)
    (hz : q ≤ 2 ^ 128 → b ≤ (y + otherRoots q d h) ^ 2) (hu : q ≤ 2 ^ 128 → b ≤ (√(y ^ 2 + 10.58 / 2 ^ 36) + 78 / 2 ^ 32) ^ 2) :
    InFigures q d h (s + e + f * b) s y a := by
  have up (c : q ≤ 2 ^ 128) := (mul_le_mul_of_nonneg_left (hb c) f0).trans (mul_le_mul_of_nonneg_right f1 (sq_nonneg _))
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have u := (mul_le_mul_of_nonneg_left (hz c) f0).trans (mul_le_mul_of_nonneg_right f1 (sq_nonneg _))
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 148 : ℝ) ≤ 1.001 / 2 ^ 66 := by norm_num
    linarith only [u, k, he]
  · have e := Fixed.le_rpow_of (x := -51.4) (y := 1.51 / 2 ^ 52) 5 257 (by norm_num) (by norm_num) (by norm_num)
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 148 + 1.0003 * (77 / 2 ^ 32) ^ 2 : ℝ) ≤ 1.51 / 2 ^ 52 := by norm_num
    have u := up c
    rw [add_sq] at u
    linarith only [e, k, u, he]
  · have e := Fixed.le_rpow_of (x := -32.6) (y := 10.55 / 2 ^ 36) 5 163 (by norm_num) (by norm_num) (by norm_num)
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 148 + 1.0003 * (3.245 / 2 ^ 18) ^ 2 : ℝ) ≤ 10.55 / 2 ^ 36 := by norm_num
    have k' : (3.2385 / 2 ^ 18 + 77 / 2 ^ 32 : ℝ) ≤ 3.245 / 2 ^ 18 := by norm_num
    have u := (up c).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (add_nonneg y0 a0) (by norm_num))
      (show _ ≤ y + 3.245 / 2 ^ 18 by linarith only [k', ha c]) 2) (by norm_num))
    rw [add_sq] at u
    linarith only [e, k, u, he, y0]
  · have u := (mul_le_mul_of_nonneg_left (hu c) f0).trans (mul_le_mul_of_nonneg_right f1 (sq_nonneg _))
    have k : (1 / 2 ^ 66 + 1 / 2 ^ 148 : ℝ) ≤ 1.001 / 2 ^ 66 := by norm_num
    linarith only [u, k, he]
theorem joinedSizes : JoinedSizes := by
  intro Γ P M C R Φ A n Qr r q d h l m g x z hx
  have split (y : ℝ) : OnWire.total r A m g y = engineAdvantages r A m g +
      (128 * (MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover.card / 2 ^ 294 + Moulin.Engine.soundnessError r +
        Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + MoulinUnaided.EngineWire.guesses Φ m g) + Moulin.Engine.factor r * y := by
    unfold OnWire.total engineAdvantages; dsimp only; ring
  rw [split]
  exact figures_of (OnWire.small _ Φ r m g z.counts.2.1 z.counts.2.2.2.2.2.1 z.counts.2.2.2.2.2.2 z.specified.2.2) (exp_pos _).le
    (OnEngine.small r z.counts.2.1 0 (Nat.zero_le _)).1 (sqrt_nonneg _)
    (mul_nonneg (by norm_num) (rpow_nonneg (add_nonneg proofRoot_nonneg (sqrt_nonneg _)) _)) (joined_le z · hx) (argumentRoot_le z) (joined_scaled z · hx)
    (joined_under z · hx)

theorem joinedVoid : JoinedVoid := by
  intro Γ C n Qr k e q d h l x big
  have top (R1 : 1 ≤ n.R) (w : 1 ≤ wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) : 1 ≤ joinedBound Γ C n Qr k e q d h l x := by
    refine one_le_pow₀ (le_add_of_le_of_nonneg (one_le_sqrt.2 (le_add_of_le_of_nonneg ?_ (seedPlain_nonneg R1 ..))) (seedRoot_nonneg ..))
    exact le_add_of_nonneg_of_le (add_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)))
      (one_le_mul_of_one_le_of_one_le (one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Fixed.price_nonneg e))) (one_le_rpow w (by norm_num)))
  have v := Argument.voids q d h (2 ^ 6 * l) (Γ.ρ.N * n.Qa)
  exact ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow (le_add_of_nonneg_of_le proofRoot_nonneg
      (one_le_sqrt.2 (big.elim v.1 fun H => (v.2.2 H).2))) (by norm_num)),
    fun fit hx => top (Game.Witness.one_le_rate fit.dealer) (Whole.wholeVoid Γ n Qr q d h _ x fit hx big)⟩

attribute [local irreducible] OnWire.total OnWire.forgery wholeForger hardness joinedBound in
theorem secureInFigures_of (h : Secure) : SecureInFigures := by
  intro Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h' l m g sub c b hk meets z
  subst hk
  obtain ⟨fit, tame⟩ := fits_of_specified z.specified.1
  have s := (h Γ P oneKey 256 C R n Qr Φ r U j Z V ν 𝒜 q d h' l m g sub c b _ fit tame (pow_nonneg (by norm_num) _) (by norm_num) meets).2.1
  have f := joinedSizes Γ _ _ C R Φ (𝒜.plays ν) n Qr r q d h' l m g _ z ((keyOnly_nonneg ..).trans
    (keyOnly_le_hardness fit U (wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) (2 * l))))
  exact ⟨fun c => s.trans (f.1 c), fun c => s.trans (f.2.1 c), fun c => s.trans (f.2.2.1 c), fun c => s.trans (f.2.2.2 c)⟩
end Glaze.Game.At228.Quantum.Joining
