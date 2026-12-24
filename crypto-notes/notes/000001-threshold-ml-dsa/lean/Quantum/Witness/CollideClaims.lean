import Quantum.Statement.HashChainRules
import Common.Prog
import Common.Oracle
/-! # A witness and controls for the rule Collide, and a control for both rules on HashChain

One family of adversaries serves all. An adversary reads K points in one layer, measures a function of the values, and
names a pair of points. The relay passes its calls on as asks, and looks at the two named points. -/
noncomputable section
namespace Quantum.CollideWit
open Classical Common Matrix

/-- inl x calls the oracle at x, and inr names a pair of points. Values lie in ZMod (M + 1). -/
abbrev Reply (P M : ℕ) : Fin P ⊕ Fin P × Fin P → Type | .inl _ => ZMod (M + 1) | .inr _ => Unit
abbrev regs (P M K : ℕ) : Regs := { X := Fin P, V := ZMod (M + 1), W := Unit, K := K }
/-- The slots start at the points slot with the answers 0. After the layer the adversary measures pick of the answers,
and names the pair for the outcome. -/
def reader {P M K m : ℕ} (slot : Fin K → Fin P) (pick : (Fin K → ZMod (M + 1)) → Fin (m + 1))
    (pair : Fin (m + 1) → Fin P × Fin P) : Attacker Unit (Fin P ⊕ Fin P × Fin P) (Reply P M) Unit :=
  ⟨regs P M K, Pi.single (slot, 0, ()) 1, fun _ => .layer Finset.univ (fun x => .ask (.inl x) .ret)
    (.act m (fun i => diagonal fun z => if pick z.2.1 = i then 1 else 0) fun i => .ask (.inr (pair i)) .ret)⟩
def looks (P M : ℕ) : Relay (Reply P M) fun _ : Probe (Fin P) => ZMod (M + 1) :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun
    | .inl x, _ => .ask (.inl (.ask x)) fun r => .ret (r, ())
    | .inr y, _ => .ask (.inl (.look y.1)) fun _ => .ask (.inl (.look y.2)) fun _ => .ret ((), ())⟩
/-- The chance that the two looks meet equal values at unequal points, for uniform values. -/
def wins {P M : ℕ} (A : Attacker Unit (Fin P ⊕ Fin P × Fin P) (Reply P M) Unit) : ℝ :=
  Collide.chance (.pure ()) (fun _ => unif (ZMod (M + 1))) (fun (_ : Unit) _ y => y)
    fun _ => (fun _ => ()) <$> (looks P M).run (A.shadow ())
/-- The premises of the rule on the game and the relay, with two own calls and γ = 1/(M + 1). -/
def Premises {P M : ℕ} (A : Attacker Unit (Fin P ⊕ Fin P × Fin P) (Reply P M) Unit) : Prop :=
  Collide.Spread (fun _ : Fin P => unif (ZMod (M + 1))) (fun (_ : Unit) _ y => y) (1 / (M + 1)) ∧
  (looks P M).Fits Sum.isLeft (· matches .ask _) (fun _ => true) (A.shadow ()) 1 2

/-- Two slots on four points with 256 values: the pair (0, 1) if its values agree, and else the pair (2, 3). -/
def two := reader (P := 4) (M := 255) (m := 1) ![0, 1] (fun y => if y 0 = y 1 then 0 else 1) ![(0, 1), (2, 3)]
/-- With two slots in one layer the adversary wins with chance 511/65536, while the value of CollideRule for it is under 1.
So it fails the rule at 1/256, which each program with no call of the oracle meets. -/
def Witness : Prop := two.Caps Sum.isLeft 1 2 1 0 ∧ Premises two ∧ wins two = 511 / 65536 ∧ collisionBound 2 1 2 (1 / 256) < 1 ∧
  ¬ Collide.Resists Sum.isLeft (two.shadow ()) 1 2 (1 / 256) (1 / 256) ∧
  ∀ p : Prog _ (Reply 4 255) Unit, Law.Calls Sum.isLeft p 0 → Collide.Resists Sum.isLeft p 1 2 (1 / 256) (1 / 256)
/-- 17 slots on 17 points with 16 values, and a pair of unequal points with equal values. -/
def all := reader (P := 17) (M := 15) (m := 288) id
  (fun y => Classical.epsilon fun i => let a := finProdFinEquiv.symm (i : Fin (17 * 17)); a.1 ≠ a.2 ∧ y a.1 = y a.2)
  fun i => finProdFinEquiv.symm (i : Fin (17 * 17))
/-- With 17 slots in one layer the adversary always wins. So the rule fails at the value with no call in superposition,
which is 1/2, and the value has to grow with c or δ. -/
def Control : Prop := all.Caps Sum.isLeft 1 17 1 0 ∧ Premises all ∧ wins all = 1 ∧ collisionBound 0 0 2 (1 / 16) = 1 / 2 ∧
  ¬ Collide.Resists Sum.isLeft (all.shadow ()) 1 2 (1 / 16) (collisionBound 0 0 2 (1 / 16))
/-- The same adversary on 256 values. -/
def wide := reader (P := 17) (M := 255) (m := 288) id
  (fun y => Classical.epsilon fun i => let a := finProdFinEquiv.symm (i : Fin (17 * 17)); a.1 ≠ a.2 ∧ y a.1 = y a.2)
  fun i => finProdFinEquiv.symm (i : Fin (17 * 17))
/-- It wins where 17 uniform values are not all distinct, with chance about 0.419. With δ = 0 and c = 17 the term
2 sqrt(2 δ c) is gone and the value is 19/64, at which the rule fails. So that term is needed. -/
def NeedsRoot : Prop := wide.Caps Sum.isLeft 1 17 1 0 ∧ Premises wide ∧
  wins wide = 1 - (Nat.descFactorial 256 17 : ℝ) / 256 ^ 17 ∧ collisionBound 17 0 2 (1 / 256) = 19 / 64 ∧
  ¬ Collide.Resists Sum.isLeft (wide.shadow ()) 1 2 (1 / 256) (collisionBound 17 0 2 (1 / 256))
/-- The same run wins by two equal heads in a game of HashChain with no point in a part. So both rules on HashChain fail at their
values with δ = 0 and c = 17, and their terms in δ are needed. -/
def NeedsLayer : Prop := wide.Meets (fun x => Sum.isLeft x && Sum.isLeft x) (Marked Sum.isLeft Sum.isLeft) 17 1 0 ∧
  ¬ HashChain.Closed.Resists Sum.isLeft Sum.isLeft (wide.shadow ()) 0 2 0 (1 / 256) 0 (closedChainBound 0 (1 / 256) 0 17 0 2 0) ∧
  ¬ HashChain.Resists Sum.isLeft Sum.isLeft (wide.shadow ()) ⟨1, 0, 0, 1 / 256, fun _ => 0⟩ 2 0
    (chainBound ⟨1, 0, 0, 1 / 256, fun _ => 0⟩ 0 17 0 2 0)
end Quantum.CollideWit
