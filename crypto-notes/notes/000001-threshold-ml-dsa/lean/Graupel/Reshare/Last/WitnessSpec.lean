import Graupel.Reshare.Last.Statement
import Graupel.Witness.Resharing.Spec
/-! # The test of the last tags: the game extends the one with no test, and the test is live

No claim runs an honest move up to a true verdict on the tags that the other parties sent. -/
noncomputable section
namespace Graupel.Reshare.Last
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Control (Honestly moving)
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT)

/-- A program of the game with no test, as one of this game. -/
def lifted (p : Prog (Move (scheme F)) Move.Reply α) : Prog (Act F) (Act.Reply F) α := p.via fun x => call (Sum.inl x)
/-- An adversary that asks for no verdict forges as often as in the game with no test. So the witnesses of that game carry over. -/
def Extends : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (A : Adversary F),
  forge F C (fun y => lifted F (A y)) = Reshare.forge F .opened C A
/-- At a machine with a record, the handle comes on one list alone: the tags of all other new parties on the handle, under
the keys of the run. The state stays. -/
def Reads : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) g i d t, g.2 i = some d →
  reply F (.inr (i, t)) g = pure (if t = (fun k => if d.o.q.New k ∧ k ≠ d.o.me then some (F.prf (Ring.made (g.1.state i).2.1 d.run k)
    (.tag ⟨d.rid, min d.o.me k, max d.o.me k, .stored, k, d.handle⟩)) else none) then some d.handle else none, g)
/-- After an honest move each new party has a record, with the chance of Control.Ends. -/
def Records : Prop := Honestly fun _ L _ F C _ S r => #S ≤ 121 → 1 - 2 ^ (-1248 : ℝ) ≤ (Env.random Oracles.dist).Pr
  (play F C (fun y => lifted F (moving F y.1.1 S r 0)) >>= fun z => pure (∀ i : Party, i.val < L.n r → (z.2.2 (r, i)).isSome))
def Witnesses : Prop := Extends ∧ Reads ∧ Records
end Graupel.Reshare.Last
