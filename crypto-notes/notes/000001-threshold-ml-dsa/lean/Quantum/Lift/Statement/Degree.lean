import Quantum.Statement.Model
import Common.Hops.Game
import Quantum.Lift.Statement.TwoStep
/-! # Changing the distribution of an oracle's values

The adversary calls oracles alone, whose values are independent and lie in finite types. It makes `q` queries in `d` layers,
each a routine of at most `j` calls, and `h` classical calls. Its chance is then a polynomial of degree at most
`D = 2 j q + h` in the table (Zhandry, thesis, 2015, Lemma 4.1), which bounds what three changes of the oracles can do. The
bounds do not use the depth, and they count classical calls as they count queries. -/
noncomputable section
namespace Quantum
open Classical Common
/-- A claim `P` on the chance `Pr ν` of each such adversary under the distributions `ν`, with the degree `D`. -/
def ByDegree (P : (Z : Type) → (V : Z → Type) → (Pr : ((z : Z) → PMF (V z)) → ℝ) → (D : ℝ) → Prop) : Prop :=
  ∀ (Z : Type) (V : Z → Type) [∀ z, Fintype (V z)] (A : Attacker Unit Z V Prop) (j q d h : ℕ),
    A.Caps (fun _ => true) j q d h → P Z V (fun ν => (Env.random ν).Pr (A.shadow ())) (2 * j * q + h)
/-- Masses that differ by a share `δ` either way cost `2 D δ`, with no square root and no square. -/
def Tilted : Prop := ByDegree fun _ _ Pr D => ∀ ν ν' (δ : ℝ), 0 ≤ δ →
  (∀ z v, |(ν' z v).toReal - (ν z v).toReal| ≤ δ * (ν z v).toReal) → |Pr ν' - Pr ν| ≤ 2 * D * δ
/-- A share `ε` of foreign values costs `8 D² ε`. -/
def Mixed : Prop := ByDegree fun _ _ Pr D => ∀ ν ν' (ε : ℝ), 0 ≤ ε →
  (∀ z v, (1 - ε) * (ν z v).toReal ≤ (ν' z v).toReal) → |Pr ν' - Pr ν| ≤ 8 * D ^ 2 * ε
/-- A random function against a random permutation. The points `e y` have hidden labels in `Y`, and the value at a point
is drawn by its label. The labels are independent and uniform, or they are `π y` for a uniform permutation `π`. -/
def Permuted : Prop := ByDegree fun Z V Pr D => ∀ (Y : Type) [Fintype Y] [Nonempty Y] (e : Y ↪ Z)
  (ν : (z : Z) → Y → PMF (V z)), (∀ z, z ∉ Set.range e → ∀ y y', ν z y = ν z y') →
  |Pr (fun z => (unif Y).bind (ν z)) - (∑ π : Equiv.Perm Y, Pr fun z => ν z (π (Function.invFun e z))) /
    Fintype.card (Equiv.Perm Y)| ≤ Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y)
/-! ## A challenge in two steps -/
/-- The two games of `TwoStep`: the loss for an adversary with `q` queries in `d` layers and `h` classical queries, and the sizes
of the reduction and of the distinguisher, which `Lift` turns into circuits. -/
def TwoSteps : Prop := ∀ (X Y U O M C I K α : Type) [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] [Fintype K] [Nonempty K]
  (T : TwoStep X Y U O M C) (E : K → Equiv.Perm Y) (point : α → X) (A : Attacker I X (fun _ => O) α) (q d h : ℕ) ω good κ,
  A.Caps (fun _ => true) 1 q d h → let L := T.merge point E; let L' := T.teller point ω good κ
  (∀ ε δ, T.Apart → T.Near κ ε δ → let D : ℝ := 2 * q + h + 2
    T.two point ω good A.shadow ≤ T.one point ω good κ (L.run A.shadow) + TwoStep.sprp E (L'.run A.shadow ()) +
      8 * D ^ 2 * ε + 4 * D * δ + Real.pi ^ 2 * D ^ 3 / (6 * Fintype.card Y)) ∧
  (Law.Pointwise (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 2 L.host ∧
    L.Own (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) A.shadow 4) ∧
  Law.Pointwise (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) 3 L'.host ∧
    L'.Own (fun _ => true) (Sum.elim (fun _ => true) fun _ => true) A.shadow 6
end Quantum
