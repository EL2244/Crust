import Graupel.Turns.Crew.Statement.OnRequest
import Graupel.Turns.Crew.Statement.Pass.Claim
/-! # Graupel by turns with the response on request: the count at a pass

This is the model of form 0 in Crew/Statement/Protocol, with the response on request, at the count of Pass/Game. The limits that Protocol lists remain, the
memory of batch identifiers among them. The message with the locks stands for
the last message, so an attempt passes at the locks, whether or not a share of z is ever asked for. The record, the terms,
the premises and the limits are those of Pass/Claim, and those of Crew/Statement/OnRequest for the relay. No claim counts at
the release of a share. -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry Opens)
open Graupel.Turns.Crew.Held (rule Player atOnce)
variable {E : Evaluator} (F : Primitives E) (Z : Sizes)

/-- The game's answer to a move on request, with the record. Requests for a share and orders add no entry. -/
def heldAnswer (test : Test E) (x : Move (rule F Z).scheme) (g : Config (rule F Z).scheme × List Entry) :
    Prog Oracle Oracle.Ans (x.Reply × Config (rule F Z).scheme × List Entry) :=
  let added : (x : Move (rule F Z).scheme) → x.Reply → List Entry
    | .step i run (.inr (.inl x)), r => meeting F Z test (fun j => (g.1.state j).1) (.step i run (.inr x))
        (r.map fun y => ((rule F Z).read y.1, y.2))
    | _, _ => []
  (fun r => (r.1, r.2, added x r.1 ++ g.2)) <$> ((rule F Z).model (model F Z)).answer x g.1
/-- The chance of a forgery on request. -/
def forgeHeld (C : Finset Party) (A : Player F Z (Forgery types)) : ℝ := (Env.random Oracle.dist).Pr do
  let (pub, state, shared) ← (rule F Z).scheme.setup
  let r ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve (heldAnswer F Z Opens)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
  (rule F Z).goal (goal F Z r.2.2) r.1 r.2.1
/-- The relay forges in the whole form with the chance of A, so the bound holds at the relay. An adversary against the whole
form keeps its chance if it asks for each share at once. -/
def OnRequest : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party),
  (∀ A, forgeHeld F Z C A = forge F Z C (Held.relay F Z A)) ∧ (∀ A, forgeHeld F Z C (atOnce F Z A) = forge F Z C A) ∧
  ∀ ε A qH M, Z.f + 1 ≤ Z.T → Z.T ≤ Z.N → Z.N ≤ 128 → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Held.Bounded F Z A qH M →
    forgeHeld F Z C A ≤ limit F Z C ε (Held.relay F Z A) qH M
end Graupel.Turns.Crew.Pass
