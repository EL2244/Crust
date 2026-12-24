import Graupel.Proof.TwoWholeWidePlan
import Graupel.Proof.WholeSplitPlan
import Graupel.Proof.WholeSplitTool
import Shared.Circuit.Base1Graupel
open Graupel.Proof.Commit
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Pads Table seals)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole
export Graupel.Proof.Whole (Beside Keyed' Lots Place memo under)
end Graupel.Proof.Two.Whole
noncomputable section
namespace Graupel.Proof.Two.Whole
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel (Key)
open Common (Game Layer Nothing Sends)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Two.Up.Held (Look Rosters Values)
variable {α β γ : Type} {E : Engine} {S : Up.Setup E} (C : Caps)

abbrev Streaming (S : Up.Setup E) : Unit × Keyed' × Offsets.Cell 128 → Type := fun _ => Point S
def streams' (S : Up.Setup E) (byName : Bool) : Game Unit (Streaming S) Bool :=
  Hop.Rename.game (Y := fun _ => Point S) (fun _ => unif _) byName
abbrev Stored (C : Caps) (S : Up.Setup E) := Prog ((Unit × Keyed' × Offsets.Cell 128) ⊕ Beside C E) (Two (Streaming S) (Whole.Beside.Ans C))
variable {C} in
def serving' : (y : Call (seals C E) ⊕ Wide.Private) → Lots C E × Tab Up.Draws.Ans →
    Stored C S (Two (Call.Reply _) (Wide.Private.Ans S) y × Lots C E × Tab Up.Draws.Ans)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> (realHost _ x s.1).via fun z => call (Sum.inr (Sum.inl z))
  | .inr (.inl c), s => (fun r => (r.1, s.1, r.2)) <$> memo Up.Draws.dist c s.2
  | .inr (.inr (.inl c)), s => (·, s) <$> call (Sum.inr (Sum.inr c))
  | .inr (.inr (.inr c)), s => (·, s) <$> call (Sum.inl ((), under c, c))
variable (R : Rosters S) (N : Wide.Links S) (H : ℕ) (look : Look S β γ) (v : Ends E γ)
def store : Layer (Table E × (Graupel.Party → S.Share)) (Wide.Op.Reply (C := C) (S := S)) (β × List (Graupel.Party × Wide.Content S))
    Unit (Streaming S) Bool :=
  let L := Wide.shares R N C H look v
  { σ := L.σ × Lots C E × Tab Up.Draws.Ans, Z := Beside C E, V := Whole.Beside.Ans C
    ν := laws (laws (Sign.Top.dist E) fun _ => unif _) fun _ => unif _
    first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first ()).serve serving' (fun _ => .new, fun _ => none)
    host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve serving' s.2
    last o s := Prod.fst <$> (L.last o s.1).serve serving' s.2 }

def Streamed : Prop := ∀ C (E : Sign.Engine) (S : Up.Setup E) (R : Rosters S) N H (β γ : Type) (look : Look S β γ) v B,
  (streams' S false).chance ((store C R N H look v).run B) ≤ (Commit.real (seals C E)).chance ((Wide.shares R N C H look v).run B)
end Graupel.Proof.Two.Whole
