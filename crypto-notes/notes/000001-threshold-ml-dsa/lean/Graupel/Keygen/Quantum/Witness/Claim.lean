import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Program.Witness.Quantum
import Graupel.Keygen.Quantum.Proof.Game.Apart
import Graupel.Keygen.Links.Witness.JoinedTop
import Graupel.Keygen.Quantum.Main
import Graupel.Keygen.Quantum.Witness.Ideal
import Common.Tools.Calls
/-! # A witness and a control for the claim on all rounds -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim.Witness
open Classical Common Common.Threshold Common.Channels Whole Links MoulinUnaided _root_.Quantum
open Program.Quantum (Counts)
open Program.Quantum.Witness (one superposed mass_superposed)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} {K₀ : Type} {κ : Capsule K₀} {σ : Slots} (f : Forgery types)

/-- One slot calls the engine's G on one input and G for rounds 30 and 31 on the other, and it adds one bit of the answer. One message follows, and then a fixed output. -/
def peek : Adversary J loads F Q κ σ := ⟨one, superposed, fun _ =>
  .layer {0} (fun | true => .ask (.inl (.inl (.G (.crs 0)))) fun u => .ret (if u = 0 then 0 else 1)
                  | false => .ask (.inl (.inl (.base (.inl (.pub (.inr (0, 0, 0))))))) fun y => .ret (if y = none then 0 else 1))
    (.ask (.inl (.inl (.begin 0 fun _ => .inr 0))) fun _ => .ret f)⟩
/-- A message to a party in a layer. -/
def sends : Adversary J loads F Q κ σ := ⟨one, superposed, fun _ =>
  .layer {0} (fun _ => .ask (.inl (.inl (.begin 0 fun _ => .inr 0))) fun _ => .ret 0) (.ret f)⟩
/-- **The counts can be met with calls of both G in superposition**, and not with no quantum call. As a control, a message in
superposition keeps no caps. The adversary is not shown to win. -/
def Met : Prop := Always fun _ _ _ _ J loads _ F Q _ _ _ κ σ _ _ _ _ _ _ => ∀ f,
  (Counts (peek f : Adversary J loads F Q κ σ) mark 1 1 0 1 ∧ ∀ d h, ¬ (peek f : Adversary J loads F Q κ σ).Caps mark 1 0 d h) ∧
  ∀ q d h, ¬ (sends f : Adversary J loads F Q κ σ).Caps mark 1 q d h
/-- **The game reaches a store and can be won**, along one path of the classical relay, with honest parties alone and no test on loading. -/
def Reached : Prop := ∀ T N R (J : Links.Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q →
  N ≤ n → 23 * N ≤ R → ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late,
  ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Graupel.Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Control.Laid party a → Function.Injective party → σ.n * κ.failure < 1 →
    0 < Game.forgery ⟨0, 0⟩ n party G Φ (Control.handing (κ := κ) J F Q a (Control.eachPasses J F Q msg))
theorem reached : Reached := fun T N R J E F Q n msg s q l r =>
  let ⟨own, Φ, h⟩ := Control.reachedOwn T N R J E F Q n msg s q l r
  ⟨own, Φ, fun K₀ κ σ _ _ _ party G a u v w => (h K₀ κ σ party G a u v w).1.trans_eq (Game.ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm⟩
theorem met : Met := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f =>
  ⟨⟨⟨⟨mass_superposed, fun _ => ⟨fun | true | false => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩,
      fun _ => Prog.Calls.law (Prog.Calls.bind_le (a := 0) (b := 1) (Prog.Calls.map (Prog.Calls.mono (Prog.Calls.each (a := 0) fun i => by
        dsimp only; split <;> exact ⟨le_rfl, fun _ => trivial⟩) (Nat.mul_zero _).le))
        (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl)⟩,
    fun _ _ u => Nat.not_succ_le_zero 0 (u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).2.1⟩,
  fun _ _ _ u => Bool.false_ne_true ((u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).1 true).1⟩
section
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms)
variable (L : EngineWire.Limits) (n : ℕ) (B : Cutting J loads F 1)
/-- For one session, the advantages on lattices and in the signing bound are 0. The term 2 ^ (-200) stands for the distance of the
trapdoors, and the engine's tails stay. The program that makes no move meets this (Idle). -/
def Zero : Prop := let ν := EngineWire.naming L (Program.setup T N C R); let ρ := Program.rules T N C R n
  let P := (Program.draw (many J.late T N C loads F 1) T N C R).after Program.layout
  let A := untied T N C loads F (Late.simulate T N C F (atRun 0 (lowered L n B)))
  trapdoorTerms ν ρ P (compiled L B) ∈ Set.Icc (0 : ℝ) (1 / 2 ^ 200) ∧ hidingTerms ν ρ P (compiled L B) ∈ Set.Icc (0 : ℝ) (n * 2 ^ (-135 : ℝ)) ∧
  IdealKeygen.outer F T N C A = 0 ∧ IdealKeygen.machinery F T N C A = 0 ∧ IdealKeygen.core F T N C A = 0
/-- The bound of Secure but for the terms on keys. -/
def floor (q d h M : ℕ) (ε : ℝ) : ℝ := 1024 * M / 2 ^ 256 + total L n B q d h M (Late.summed Ideal.plain ε (lowered L n B) q d h M)
end
/-- **The bound has content** at ε = 2 ^ (-130.9) and up to 128 runs of single parties. As a control it says nothing at 2 ^ 126 calls in
2 ^ 126 layers. -/
def Sizes : Prop := ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) L n (B : Cutting J loads F 1)
  (h M : ℕ), Zero L n B → (∀ q d : ℕ, n ≤ 128 → d * q ≤ 2 ^ 119 → q ≤ 2 ^ 99 → d ≤ 2 ^ 64 → h + 8960 * M ≤ 2 ^ 90 → M ≤ 2 ^ 64 →
    floor L n B q d h M (2 ^ (-130.9 : ℝ)) ≤ 1 / 2 ^ 123) ∧ 1 ≤ floor L n B (2 ^ 126) (2 ^ 126) h M 0
set_option exponentiation.threshold 600 in
attribute [local irreducible] lowered compiled Late.simulate untied atRun in
theorem sizes : Sizes := fun T N C R J loads E F L n B h M ⟨⟨t0, t1⟩, ⟨y0, y1⟩, e1, e2, e3⟩ => by
  have c0 : 0 ≤ Ideal.checks := by unfold Ideal.checks; positivity
  have p0 (y : ℝ) (y0 : 0 ≤ y) : 0 ≤ Whole.price y := by unfold Whole.price; positivity
  have s0 : 0 ≤ Moulin.Engine.soundnessError n := by unfold Moulin.Engine.soundnessError; positivity
  have f1 : 1 ≤ Moulin.Engine.factor n := Real.one_le_exp (by positivity)
  have q0 (D ε : ℝ) : 0 ≤ quantumBound D ε 0 0 0 := add_nonneg le_rfl (sq_nonneg _)
  simp only [floor, total, Late.summed, Ideal.plain, Finset.range_one, Finset.sum_singleton, e1, e2, e3]
  generalize MoulinUnaided.Engine.Shared.trapdoorTerms .. = t at t0 t1
  generalize MoulinUnaided.Engine.Shared.hidingTerms .. = y at y0 y1
  refine ⟨fun q d l a b c k m => ?_, ?_⟩
  · have one := Ideal.Witness.sizes.1 q d (h + 8960 * M + 3 * M) M a (by omega) m
    have w : (2 : ℝ) ^ (-127 : ℝ) = 1 / 2 ^ 127 := by rw [Real.rpow_neg two_pos.le, one_div]; norm_cast
    have two := (Main.figure _ J.engine q d h M _ (by omega) c k m
      (add_nonneg c0 (p0 _ (q0 (Ideal.depth q d (h + 8960 * M + 3 * M) M) (2 ^ (-130.9 : ℝ)))))).2
    have l' : (n : ℝ) ≤ 128 := by exact_mod_cast l
    have s : Moulin.Engine.soundnessError n ≤ 0.7 / 2 ^ 123 := by
      have u := Whole.Figure.up 131 (x := 0.3) (by norm_num) (by norm_num)
      have v : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
      have x : (n : ℝ) * 2 ^ (-130.7 : ℝ) ≤ 128 * 2 ^ (-130.7 : ℝ) := by gcongr
      unfold Moulin.Engine.soundnessError
      generalize (1 : ℝ) / 2 ^ 93000 = z at v
      norm_num at u v x ⊢; linarith
    have f : Moulin.Engine.factor n ≤ 1.01 := by
      have u : (2 : ℝ) ^ (-75.77 : ℝ) ≤ 2 ^ (-17 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have v : (2 : ℝ) ^ (-17 : ℝ) = 1 / 2 ^ 17 := by rw [Real.rpow_neg two_pos.le, one_div]; norm_cast
      have x : (n : ℝ) * 2 ^ (-75.77 : ℝ) ≤ 128 * (1 / 2 ^ 17) := by rw [← v]; gcongr
      have e := Real.exp_bound_div_one_sub_of_interval (x := 1 / 1024) (by norm_num) (by norm_num)
      exact (Real.exp_le_exp.2 (x.trans (by norm_num))).trans (e.trans (by norm_num))
    have z : y ≤ 128 * (1 / 2 ^ 135) := y1.trans (by
      rw [show (2 : ℝ) ^ (-135 : ℝ) = 1 / 2 ^ 135 by rw [Real.rpow_neg two_pos.le, one_div]; norm_cast]; gcongr)
    rw [w] at one
    have x0 := sq_nonneg (√(Ideal.checks + Whole.price (quantumBound (Ideal.depth q d (h + 8960 * M + 3 * M) M) (2 ^ (-130.9 : ℝ)) 0 0 0) +
      Late.extra q d (h + 8960 * M) M) + Late.root q d (h + 8960 * M) M)
    generalize (√(Ideal.checks + Whole.price _ + _) + _) ^ 2 = x at two x0 ⊢
    have u : Moulin.Engine.factor n * (y + x) ≤ 1.01 * (128 * (1 / 2 ^ 135) + x) := by gcongr
    have three := (Main.figure _ J.engine q d h M (t + Moulin.Engine.soundnessError n + Moulin.Engine.factor n * (y + x))
      (by omega) c k m (by positivity)).1
    have m0 : (0 : ℝ) ≤ M ^ 2 / 2 ^ 512 := by positivity
    have := two.1; have := two.2
    norm_num at *
    linarith
  · have under {b e r : ℝ} (b1 : 1 ≤ b) (e0 : 0 ≤ e) (r0 : 0 ≤ r) : 1 ≤ (√(b + e) + r) ^ 2 :=
      one_le_pow₀ (le_add_of_le_of_nonneg (Real.one_le_sqrt.2 (by linarith)) r0)
    have D : (2 : ℝ) ^ 252 ≤ Ideal.depth (2 ^ 126) (2 ^ 126) (h + 8960 * M + 3 * M) M :=
      le_add_of_le_of_nonneg (by norm_num) (Graupel.Top.calls_nonneg ..)
    have b := Ideal.Witness.sizes.2.trans (add_le_add_right (Join.price_mono (q0 ..)
      (Graupel.Sizes.rising _ _ _ _ _ _ _ _ _ _ (by positivity) le_rfl le_rfl le_rfl D le_rfl le_rfl le_rfl le_rfl).2) _)
    have x := under (e := Late.extra (2 ^ 126) (2 ^ 126) (h + 8960 * M) M) (r := Late.root (2 ^ 126) (2 ^ 126) (h + 8960 * M) M) b
      (by simp only [Late.extra, Late.gains, Gains.quantum]; positivity) (by simp only [Late.root, Late.gains, Gains.quantum, smallRange]; positivity)
    refine le_add_of_nonneg_of_le (by positivity) (under ?_ ?_ (root_nonneg _))
    · exact le_add_of_nonneg_of_le (by positivity) (one_le_mul_of_one_le_of_one_le f1 (le_add_of_nonneg_of_le y0 x))
    · simp only [EngineWire.Tosses.Lifted.extra, EngineWire.Tosses.Lifted.gains, Gains.quantum]; positivity
end Graupel.Keygen.Quantum.Claim.Witness
