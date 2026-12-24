import Graupel.Keygen.Joins.Statement.Joined
import Graupel.Keygen.Links.Proof.JoinPlan
/-! # The plan of the proof for all rounds, before any later game -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules)
open Cut (session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} (L : Limits) (n : ℕ)

/-- The game of all rounds around a program that cuts sides, with the cuts and the streams left open. -/
def sided (B : Cutting J loads F Q) : Crossed.Cutter J.plan (Outer J) Outer.Ans Broad Prop :=
  (Cut.opened J.wider (rules T N C R n) L ((rest (many J.late T N C loads F Q) T N C R).after Program.layout) B).via fun
    | .inl (.inl z) => .ask (.inl (.inl z)) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (.inr (y.1.1 = some y.1.2.2, .inr y.2))) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inr y)) .ret
    | .inr (.inl s) => .ask (.inr (.inl s)) .ret
    | .inr (.inr y) => .ask (.inr (.inr (y.1 = some (session y.2).2.2, .inl y.2))) fun r => .ret r.1
/-- An order to begin in which a key is not named by its reader. -/
def foreign {X : Type} : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X → Bool
  | .inl (.inl (.base (.inl (.within _ (.inr (.inr (.inr (i, .begin _ _ names _)))))))) => decide (names ≠ fun _ => some i)
  | _ => false
/-- One table by side and input is two tables, for the engine's rounds with cut sides and for the later rounds with named keys. -/
def Splits : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α : Type) (F : After J.late.Hist α) Q L n (B : Cutting J loads F Q),
  (∀ y, Law.Calls foreign (B y) 0) → (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (sided L n B))) ≤
    Cut.chance J.wider (rules T N C R n) L ((rest (many J.late T N C loads F Q) T N C R).after Program.layout)
      fun y => Prod.fst <$> (B y).serve relabel fun _ => False
end Graupel.Keygen.Links.Joins
