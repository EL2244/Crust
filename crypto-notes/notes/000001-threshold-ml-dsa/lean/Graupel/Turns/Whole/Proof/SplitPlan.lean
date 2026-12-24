import Graupel.Proof.TwoWholeSplitPlan
import Graupel.Turns.Whole.Proof.WidePlan
/-! Graupel with tokens: the honest members' steps on secrets over real commitments, with draws kept in a table. -/
open Graupel.Proof.Commit
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Tokens
open Classical Finset Function Common Graupel.Proof.Two.Up.Tokens
open Graupel (Key)
open Common (Game Layer Nothing Sends)
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Two.Up.Tokens.Held (Look Rosters Values)
variable {α β γ : Type} {E : Engine} {S : Up.Setup E} (C : Caps)

abbrev Place := Spot × Graupel.Party × Graupel.Party
abbrev Beside (C : Caps) (E : Sign.Engine) := Ora (seals C E) ⊕ Place
abbrev Beside.Ans {E : Sign.Engine} : Beside C E → Type := Two (Ora.Ans _) fun _ => Pads
abbrev Stored (C : Caps) (S : Up.Setup E) := Prog ((Unit × Keyed' × Offsets.Cell 128) ⊕ Beside C E) (Two (Streaming S) (Beside.Ans C))
variable {C} in
def serving' : (y : Commit.Call (seals C E) ⊕ Private) → Lots C E × Tab Up.Tokens.Draws.Ans →
    Stored C S (Two (Commit.Call.Reply _) (Private.Ans S) y × Lots C E × Tab Up.Tokens.Draws.Ans)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> (realHost _ x s.1).via fun z => call (Sum.inr (Sum.inl z))
  | .inr (.inl c), s => (fun r => (r.1, s.1, r.2)) <$> memo Up.Tokens.Draws.dist c s.2
  | .inr (.inr (.inl c)), s => (·, s) <$> call (Sum.inr (Sum.inr c))
  | .inr (.inr (.inr c)), s => (·, s) <$> call (Sum.inl ((), under c, c))
variable (R : Rosters S) (N : Links S) (H : ℕ) (look : Look S β γ) (v : Ends E γ)
def store : Layer (Table E × (Graupel.Party → S.Share)) (Op.Reply (C := C) (S := S)) (β × List (Graupel.Party × Content S))
    Unit (Streaming S) Bool :=
  let L := shares R N C H look v
  { σ := L.σ × Lots C E × Tab Up.Tokens.Draws.Ans, Z := Beside C E, V := Beside.Ans C
    ν := laws (laws (Sign.Top.dist E) fun _ => unif _) fun _ => unif _
    first _ := (fun r => (r.1.1, r.1.2, r.2)) <$> (L.first ()).serve serving' (fun _ => .new, fun _ => none)
    host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (L.host x s.1).serve serving' s.2
    last o s := Prod.fst <$> (L.last o s.1).serve serving' s.2 }

def Streamed : Prop := ∀ C (E : Sign.Engine) (S : Up.Setup E) (R : Rosters S) N H (β γ : Type) (look : Look S β γ) v B,
  (streams' S false).chance ((store C R N H look v).run B) ≤ (Commit.real (seals C E)).chance ((shares R N C H look v).run B)
end Graupel.Proof.Two.Whole.Wide.Tokens
