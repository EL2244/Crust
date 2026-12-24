import Ml87.Common.OracleGames.Proof.CoinCountPure
import Quantum.Proof.Joint
import Ml87.Quantum.Statement.Tell
import Common.Prog
-- A copy of `Quantum.Proof.OpensPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The steps of the proof of Opens -/
noncomputable section
namespace Quantum.Opened
open Classical Common Common.Tell Finset Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K]

abbrev St (J K Y : Type) (S : Regs) := (J → K) × Y → S.Basis → ℂ
abbrev Flag (R : Q → Type) : Bool × Q → Type := fun c => R c.2
def nrm (Ψ : St J K Y S) : ℝ := (∑ w, mass (Ψ w)) / Fintype.card ((J → K) × Y)
def keep (P : (J → K) × Y → Prop) (Ψ : St J K Y S) : St J K Y S := fun w => if P w then Ψ w else 0
variable (G : Opening R Z Y J K C) (z : Z)
/-- The address and key that the first call of a routine names. -/
def named {β : Type} : Prog (Bool × Q) (Flag R) β → Option (J × K) | .ask c _ => G.names c.2 | _ => none
/-- The routine draws nothing and makes asks alone, which all name a. -/
def Names (o : Q → Bool) {β : Type} (a : Option (J × K)) : Prog (Bool × Q) (Flag R) β → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask c k => asks o c ∧ G.names c.2 = a ∧ ∀ r, Names o a (k r)
/-- The bound for a tree that plays the two games. -/
def GameOpens : Prop := ∀ (Q α Z Y J K C : Type) (R : Q → Type) (S : Regs) [Fintype Z] [Nonempty Z] [Fintype Y] [Nonempty Y]
  [Fintype J] [Fintype K] [Nonempty K] (G : Opening R Z Y J K C) o (t : Tree S (Bool × Q) (Flag R) α) ψ (q d h : ℕ)
  (win : α → List Q → Prop), G.Law → mass ψ = 1 → t.Caps (asks o) (fun f => Names G o (named G f) f) q d h →
  let Pr b := chanceOn o (G.step b) G.oracle [] (t.shadow ψ) fun a _ => win a
  |Pr true - Pr false| ≤ 16 * (√(d * q) + h) ^ 2 / Fintype.card K
end Quantum.Opened
