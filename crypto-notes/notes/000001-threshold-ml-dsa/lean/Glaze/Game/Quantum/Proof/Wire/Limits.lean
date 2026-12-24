import Glaze.Game.Quantum.Statement.AllLimits
import Glaze.Game.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.Proof.Tosses.Sizes
/-! # `G` in superposition: the void region, a figure below it, and the unused seeds -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Classical JointTest _root_.Quantum OnEngine Real
open MoulinUnaided.EngineWire (Suite naming wire)

theorem chance_le_one {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R Prop) : E.Pr p ≤ 1 := by
  unfold Env.Pr
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
theorem tossLoss_nonneg (q d h m : ℕ) : 0 ≤ tossLoss (.quantum q d h) m := by
  simp only [tossLoss, tossRoot, tossPlain, Gains.quantum]; positivity
attribute [local irreducible] Layer.run Env.Pr OnWire.openGame MoulinUnaided.EngineWire.toPrf MoulinUnaided.EngineWire.toHash tossLoss in
theorem total_trivial {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C} {R : ℕ} {Φ : Suite (setup Γ C R)} (r : ℕ) (A : OnWire.Attacker M Φ)
    (q d h m : ℕ) {x : ℝ} (hx : 1 ≤ x) : OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m x := by
  have t := tossLoss_nonneg q d h m
  have f1 : 1 ≤ Moulin.Engine.factor r := one_le_exp (by positivity)
  have s0 : 0 ≤ Moulin.Engine.soundnessError r := by unfold Moulin.Engine.soundnessError; positivity
  have g0 : (0 : ℝ) ≤ 256 * m / Fintype.card Φ.Tag := by positivity
  have a0 (N K B) : 0 ≤ MoulinUnaided.Engine.Shared.trapdoorTerms (G := setup Γ C R) (F := (rest C R M).face) (α := Forgery (types Γ)) N (rules r) K B :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have b0 (N K B) : 0 ≤ MoulinUnaided.Engine.Shared.hidingTerms (G := setup Γ C R) (F := (rest C R M).face) (α := Forgery (types Γ)) N (rules r) K B :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  unfold allTotal allAdvantages OnWire.forgery OnWire.chance prfMany collision
  dsimp only
  generalize hA : MoulinUnaided.Engine.Shared.trapdoorTerms _ _ _ _ = a
  generalize hB : MoulinUnaided.Engine.Shared.hidingTerms _ _ _ _ = b
  have ha : 0 ≤ a := hA ▸ a0 ..
  have hb : 0 ≤ b := hB ▸ b0 ..
  generalize hp : Env.Pr _ (aside _ _) = p
  have hp1 : p ≤ 1 := hp ▸ chance_le_one ..
  generalize hc : Env.Pr _ (MoulinUnaided.EngineWire.toHash _ _ >>= _) = c
  have hc0 : 0 ≤ c := hc ▸ (by with_unfolding_all exact ENNReal.toReal_nonneg)
  generalize Env.Pr _ _ = w
  nlinarith [mul_nonneg (zero_le_one.trans f1) hb, mul_le_mul f1 hx zero_le_one (zero_le_one.trans f1)]
theorem allVoid : AllVoid := fun Γ _ _ C _ _ r A n Qr k e q d h l m x fit x0 big =>
  total_trivial r A q d h m (big.elim (fun b => (Joining.joinedVoid Γ C n Qr k e q d _ l x).2.1 b (Game.Witness.one_le_rate fit.dealer))
    fun b => (Joining.joinedVoid Γ C n Qr k e q d _ l x).2.2 b fit x0)
theorem tossContent : TossContent := by
  intro q hq d hd h hh m hm
  have q' : (q : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 96 := by exact_mod_cast hh
  have n' : ((4 * m : ℕ) : ℝ) ≤ 2 ^ 74 := by exact_mod_cast (show 4 * m ≤ 2 ^ 74 by omega)
  have t' : ((2 * (128 + 1) * (4 * m + 2) : ℕ) : ℝ) ≤ 2 ^ 83 := by exact_mod_cast (show 2 * (128 + 1) * (4 * m + 2) ≤ 2 ^ 83 by omega)
  have both : tossRoot (.quantum q d h) 128 (4 * m) (2 ^ 512) (2 ^ 512) ≤ 1.01 / 2 ^ 138 ∧
      tossPlain (.quantum q d h) 128 (4 * m) (2 ^ 512) (2 ^ 512) (2 ^ 512) ≤ 1 / 2 ^ 200 := by
    simp only [tossRoot, tossPlain, Gains.quantum]
    generalize 2 * (128 + 1) * (4 * m + 2) = t at t'
    generalize 4 * m = n at n'
    simp only [Nat.cast_one, one_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, show max (2 - 1 : ℝ) 0 = 1 by norm_num]
    constructor
    · have a : √((d : ℝ) * q * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 176 := root_under (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 64 * 2 ^ 96 * (1 / 2 ^ 512)).trans (by norm_num))
      have b : √((d : ℝ) * q * (n / 2 ^ 512)) ≤ 1 / 2 ^ 139 :=
        root_under (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 64 * 2 ^ 96 * (2 ^ 74 / 2 ^ 512)).trans (by norm_num))
      have k : (2 * (1 / 2 ^ 176) + 2 * (1 / 2 ^ 176) + 2 * (1 / 2 ^ 139) : ℝ) ≤ 1.01 / 2 ^ 138 := by norm_num
      linarith only [a, b, k]
    · have a : ((t : ℝ) + h) * (1 / 2 ^ 512) ≤ (2 ^ 83 + 2 ^ 96) * (1 / 2 ^ 512) := by gcongr
      have b : ((t : ℝ) + h) * (n / 2 ^ 512) ≤ (2 ^ 83 + 2 ^ 96) * (2 ^ 74 / 2 ^ 512) := by gcongr
      have c : (n : ℝ) ^ 2 / (2 * 2 ^ 512) ≤ (2 ^ 74) ^ 2 / (2 * 2 ^ 512) := by gcongr
      have r : √(2 * ((d : ℝ) + h) * (q + h)) ≤ 2 ^ 98 :=
        root_under (by positivity) ((by gcongr : _ ≤ 2 * ((2 : ℝ) ^ 64 + 2 ^ 96) * (2 ^ 96 + 2 ^ 96)).trans (by norm_num))
      have e : (2 * √(2 * ((d : ℝ) + h) * (q + h)) + t) ^ 2 * ((q + h + t) * (1 / 2 ^ 512)) ≤
        (2 * 2 ^ 98 + 2 ^ 83) ^ 2 * ((2 ^ 96 + 2 ^ 96 + 2 ^ 83) * (1 / 2 ^ 512)) := by gcongr
      have p := pi_lt_d2.le
      have f : π ^ 2 * (2 * (q : ℝ) + (t + h)) ^ 3 / (3 * 2 ^ 512) ≤ 3.15 ^ 2 * (2 * 2 ^ 96 + (2 ^ 83 + 2 ^ 96)) ^ 3 / (3 * 2 ^ 512) := by
        have := pi_pos.le; gcongr
      exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add a e) f) a) b) c).trans (by norm_num)
  obtain ⟨hx, he⟩ := both
  have x0 : 0 ≤ tossRoot (.quantum q d h) 128 (4 * m) (2 ^ 512) (2 ^ 512) := by
    simp only [tossRoot, Gains.quantum]; positivity
  unfold tossLoss
  dsimp only
  generalize tossRoot (.quantum q d h) 128 (4 * m) (2 ^ 512) (2 ^ 512) = x at hx x0
  generalize tossPlain (.quantum q d h) 128 (4 * m) (2 ^ 512) (2 ^ 512) (2 ^ 512) = e at he
  have r : √(1 + e) ≤ 1.01 := sqrt_le_iff.2 ⟨by norm_num, (add_le_add_right he 1).trans (by norm_num)⟩
  have a : 2 * x * √(1 + e) ≤ 2 * (1.01 / 2 ^ 138) * 1.01 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) r (sqrt_nonneg _) (by norm_num)
  have b : x ^ 2 ≤ (1.01 / 2 ^ 138) ^ 2 := pow_le_pow_left₀ x0 hx 2
  have k : (1 / 2 ^ 200 + 2 * (1.01 / 2 ^ 138) * 1.01 + (1.01 / 2 ^ 138) ^ 2 : ℝ) ≤ 1 / 2 ^ 136 := by norm_num
  linarith only [he, a, b, k]
theorem unseededPools : Unseeded := fun G F Φ => by
  refine ⟨fun W j t w h h' => ?_, fun s => by simp [OnWire.desk]⟩
  simp only [wire]
  refine congrArg _ (funext fun l => ?_)
  cases w.matrices OnWire.limits W t with
  | none => rfl
  | some m => exact if_neg fun u => Nat.not_lt_zero _ (u ⟨h, h'⟩)
theorem latticeTied : LatticeTied := fun _ _ _ _ _ L A => Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ _ L A
end Glaze.Game.Quantum.Tossing
