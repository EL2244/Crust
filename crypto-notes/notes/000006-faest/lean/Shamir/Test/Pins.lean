import Shamir.Spec.RealGame
import Shamir.Spec.Party
import Shamir.Spec.Polynomials
import Rep3.Test.Pins
/-! Like `Test/Pins.lean`, for larger committees. These are small cases, which Lean evaluates. -/
namespace Faest.Pins
open Shamir
open Rep3 (K Product Subfield)

def three (seeded : Bool) : Committee 3 := ⟨shamir 3, seeded, ⟨fun a _ => a, fun a _ => a⟩, fun _ => (0, 0)⟩

/-- Member `i`, if only the stream `id` is not zero. Every value is read from the start of its stream. -/
def source (seeded : Bool) (id : StreamId 3) (i : Fin 3) : Source (three seeded) :=
  ⟨i, 0, ⟨fun _ _ _ _ => consecutive 0, 1, fun _ _ => [], .plain 128⟩, fun s k => s = id ∧ k = 0, fun _ => []⟩

/-- A pad between two members moves their additive shares of a dealt zero, and the shares still add up to zero. -/
theorem dealt_shares_padded : let share (i) := (source false (.pad 0 1) i).pads 1 {} 0 0 0 (0 : Fin 2)
    share 0 ≠ 0 ∧ share 2 = 0 ∧ sum share = 0 := by
  decide +kernel

/-- The same holds for the additive shares from seeds. -/
theorem seeded_shares_padded : let share (i) := (source true (.pad 0 1) i).additive (fun _ _ _ _ => 0) .F2 0
    share 0 ≠ 0 ∧ share 2 = 0 ∧ sum share = 0 := by
  decide +kernel

/-- The product `1 · 0 + a` in the field `F`. -/
def constant (F : Subfield) (a : K) (masked : Bool) : Product := ⟨[], F, fun _ => 1, fun _ => 0, fun _ => a, masked⟩

/-- With two kings for a product, the pieces that a member sends them add up to its word. -/
theorem pieces_add_up : let me : Me (three true) := ⟨source true (.own 0) 0, {}⟩
    let p := constant .F4 (1 + K.g) false
    let op : Op 3 := .layer [p] (.each fun _ b => if b = 0 then 1 else 2) true me.supply
    me.word op p ≠ 0 ∧ me.content op 1 (.product []) + me.content op 2 (.product []) = me.word op p := by
  decide +kernel

/-- A member that sends an element outside the field of a product cannot move the sum out of that field. -/
theorem sums_stay_in_field : let inbox : Inbox 3 2 := fun j _ => if j = 1 then K.g else 0
    inbox.total .F2 (.product []) ∈ [0, 1] := by
  decide +kernel

/-- Members that hear different sums for a masked product hash different strings. -/
theorem masked_sums_published : let me : Me (three true) := ⟨source true (.own 0) 0, {}⟩
    let published (w : K) := (me.update (.layer [constant .F2 0 true] (.each fun _ _ => 0) false me.supply)
      fun j _ => if j = 1 then w else 0).published
    published 0 ≠ published 1 := by
  decide +kernel

/-- A signer whose coins are zero expects the MAC 0, and refuses another. -/
theorem committee_checks_mac :
    let G : Group := ⟨toy, 3, 2, 1, false⟩
    let D : E2E.Scenario := ⟨G, 0, fun _ => 0, zeroPrf _, fun _ => [], fun _ => [], fun _ => 0, true, 0, 1, [], fun _ => 0,
      fun _ => (0, 0), fun _ _ _ _ _ _ => .stop, [], 1⟩
    let answer (m) := (roll (S := E2E.Needs G) (fun | .box _ => ⟨fun _ _ => [], fun _ => .waiting⟩ | .key _ => 0)
      (D.parties (some ⟨0, ⟨0, 0⟩, fun _ => default⟩) (.round2 ⟨⟨[0, 1], #v[0, 1], 1, false, false, false⟩, [], 0⟩ 0 [] default m)
        { output := fun _ _ => some ⟨[], fun _ => []⟩ }) 0).1
    (answer 0 matches .pads ..) ∧ (answer 1 matches .badMac) := by
  decide +kernel

end Faest.Pins
