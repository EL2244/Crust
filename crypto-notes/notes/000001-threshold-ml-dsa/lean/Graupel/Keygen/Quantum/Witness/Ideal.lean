import Graupel.Keygen.Quantum.Proof.Ideal.Join
import Graupel.Keygen.Program.Witness.Quantum
import Graupel.Witness.Bound
/-! # A witness, two controls and the size of the bound on ideal channels -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal.Witness
open Classical Common Common.Threshold Whole _root_.Quantum
open Program.Quantum (Counts)
open Program.Quantum.Witness (one superposed mass_superposed)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

/-- One call of the stream of the last coin, on the coins 0 and 1 in superposition, which adds whether all weights are 0. Then one naming
of shares and a fixed output. -/
def peek : Adversary T N C loads F := ⟨one, superposed, fun _ =>
  .layer {0} (fun z => .ask (.inl (.inr (.inl (.forms (if z then 1 else 0))))) fun r : Form → Moulin.F => .ret (if r = 0 then 1 else 0))
    (.ask (.inr 0) fun _ => .ret (Classical.arbitrary _))⟩
/-- The same with the naming of shares in superposition. -/
def naming : Adversary T N C loads F := ⟨one, superposed, fun _ =>
  .layer {0} (fun _ => .ask (.inr 0) fun _ => .ret 0) (.ret (Classical.arbitrary _))⟩
/-- **The counts can be met** by an adversary that makes one quantum call and keeps no caps without it. It is not shown to win. -/
def Met : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E), let 𝒜 := peek T N C loads F
  Counts 𝒜 (isOracle T N F) 1 1 0 1 ∧ Acts (isOracle T N F) 1 1 0 𝒜.shadow ∧ ∀ d h, ¬ 𝒜.Caps (isOracle T N F) 1 0 d h
/-- **Control.** A message in superposition keeps no caps, so no claim ties the chance of its shadow to Born's rule. -/
def Refused : Prop := ∀ T N C loads (E : Evaluator) (F : Primitives E) q d h, ¬ (naming T N C loads F).Caps (isOracle T N F) 1 q d h
/-- With all advantages at 0 and ε = 2 ^ (-130.9), the bound is below 2 ^ (-127) for d q ≤ 2 ^ 119, at most 2 ^ 100 calls and 2 ^ 64 messages.
As a control, it says nothing at the count 2 ^ 252. -/
def Sizes : Prop := (∀ q d h M : ℕ, d * q ≤ 2 ^ 119 → q + h ≤ 2 ^ 100 → M ≤ 2 ^ 64 →
    checks + price (quantumBound (depth q d h M) (2 ^ (-130.9 : ℝ)) 0 0 0) ≤ 2 ^ (-127 : ℝ)) ∧
  1 ≤ checks + price (quantumBound (2 ^ 252) 0 0 0 0)

theorem met : Met := fun T N C loads _ F => by
  have caps : (peek T N C loads F).Caps (isOracle T N F) 1 1 1 0 :=
    ⟨mass_superposed, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩
  refine ⟨⟨caps, fun i => ?_⟩, .of_caps caps, fun d h u => Nat.not_succ_le_zero 0 (u.2 ()).2.1⟩
  refine Hop.calls_le (n := 0) (m := 1) (Law.calls_map.2 (Law.calls_mono (Hop.calls_each (n := 0) fun _ => ?_) (Nat.mul_zero _).le))
    (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl
  exact ⟨le_rfl, fun _ => trivial⟩
theorem refused : Refused := fun _ _ _ _ _ _ _ _ _ u => by cases ((u.2 ()).1 true).1
theorem sizes : Sizes := by
  have c0 : 0 ≤ checks := by unfold checks; positivity
  refine ⟨fun q d h M a b c => ?_, le_add_of_nonneg_of_le c0 ?_⟩
  · have D0 : 0 ≤ depth q d h M := add_nonneg (by positivity) (Top.calls_nonneg ..)
    have D : depth q d h M ≤ 2 ^ 120 := by
      have a : (d * q : ℝ) ≤ 2 ^ 119 := by exact_mod_cast a
      have b : (q + h : ℝ) ≤ 2 ^ 100 := by exact_mod_cast b
      have c : (M : ℝ) ≤ 2 ^ 64 := by exact_mod_cast c
      unfold depth calls; push_cast; linarith
    have x := (Graupel.Sizes.rising _ _ _ _ _ _ _ _ _ _ D0 (by positivity) le_rfl le_rfl D le_rfl le_rfl le_rfl le_rfl).2.trans
      (Graupel.Sizes.quantumFloor.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (show (-130 : ℝ) ≤ -128 by norm_num)))
    have y := (Join.price_mono (add_nonneg le_rfl (sq_nonneg _)) x).trans Whole.figures.2
    have u := Whole.Figure.up 131 (x := 0.5) (by norm_num) (by norm_num)
    have v := Whole.Figure.up 128 (x := 0.51) (by norm_num) (by norm_num)
    have w : (2 : ℝ) ^ (-127 : ℝ) = 1 / 2 ^ 127 := by rw [Real.rpow_neg two_pos.le, one_div]; norm_cast
    refine (add_le_add checks_small y).trans ?_
    rw [w]; norm_num at u v ⊢; linarith
  · refine le_trans ?_ (Join.price_mono zero_le_one Graupel.Sizes.empty.2)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_rpow
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (le_add_of_nonneg_right (by positivity))) (by norm_num))
end Graupel.Keygen.Quantum.Ideal.Witness
