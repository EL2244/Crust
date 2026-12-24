import Refine.GlazeLasting.Statement.Values
import Refine.GlazeJoined.Statement.Steps
import Refine.MoulinUnaided.Statement.Channel
/-! # The coordinator of a pool and of a block (section 9 of specs/glaze-lasting.md)

Commit to Score and the signature are those of the joined form. Replies stand in the order of the set. -/
noncomputable section
namespace Refine.GlazeLasting
open Classical
open Common (Bytes)
open Glaze (F two)
open GlazeJoined (Desk Setting InWindow head packF unpackF verified)
open MoulinUnaided.Wire (Calls Chan Field Gather)
open glaze_lasting (error.Abort)

/-- What the coordinator follows of a pool: the fields of each round, the count of rounds, and the decoding of the products. -/
structure Course where
  fields : ℕ → List Field
  rounds : ℕ
  handOut : List ℕ → List (List F)
/-- The channel, the open round with its number, and the last openings. -/
structure Hub where
  ch : Chan
  gather : Option Gather
  round : ℕ
  last : List F
namespace Hub
variable (O : Calls) (c : Course) (h : Hub)
def start (ch : Chan) : Hub := ⟨ch, some ⟨c.fields 0, ch.parties, fun _ => none⟩, 0, []⟩
def take (j : ℕ) (y : Bytes) : Except error.Abort Unit × Hub := match h.gather with
  | none => (.error .State, h)
  | some g => match g.take j y with
    | .ok g => (.ok (), { h with gather := some g })
    | .error e => (.error (.Engine e), h)
/-- Once all messages are in: the reply to each place, and the next round or the last openings. Round 6 holds the products. -/
def close : Except error.Abort (List Bytes) × Hub := match h.gather with
  | none => (.error .State, h)
  | some g => if g.owing ≠ [] then (.error .State, h) else
    let handed := if h.round = 6 then c.handOut g.products else []
    let l := g.landed handed; let ch := h.ch.absorb O l; let r := h.round + 1
    (.ok ((g.parties.places .all).map (g.reply handed O)),
      if r < c.rounds then ⟨ch, some ⟨c.fields r, ch.parties, fun _ => none⟩, r, h.last⟩ else ⟨ch, none, r, h.last ++ l.values Moulin.P 0⟩)
end Hub

/-- The block of the joined form, and what followed the differences in each reply to Prove. -/
structure Block where
  d : Desk
  proofs : List Bytes
namespace Block
variable (Γ : Setting) (b : Block)
/-- The attempts with a pick whose scores and last opening sum into the window. -/
def passing (last : List F) : List ℕ := (List.range b.d.scores.length).filter fun k =>
  let a := b.d.block * Γ.per + k; b.d.picks[k]!.isSome ∧ a < last.length ∧ InWindow Γ (last[a]! :: b.d.scores[k]!)
/-- The first attempt of least score among them. -/
def call (last : List F) : Option ℕ := (b.passing Γ last).argmin fun k => b.d.picks[k]!.elim 0 (·.score)
def proveRequest (k group : ℕ) : Bytes := b.d.proveRequest k ++ two group
/-- Weigh or Call toss, on replies that hold the share of the link, the string m if tossed, n differences and else a proof. -/
def weighRequest (n : ℕ) (tossed : Bool) (replies : List Bytes) : Option (Bytes × List Bytes) := do
  let m := if tossed then 48 else 0; let w := (44 * n + 7) / 8
  guard (replies.length = b.d.set.length ∧ ∀ x ∈ replies, 22 + m + w ≤ x.length ∧ (tossed → x.length = 22 + m + w))
  guard (∀ x ∈ replies, (unpackF 4 (x.take 22)).isSome)
  let v ← replies.mapM fun x => unpackF n ((x.drop (22 + m)).take w)
  pure (head b.d.sid b.d.block ++ replies.flatMap (·.take 22) ++ replies.flatMap (fun x => (x.drop 22).take m) ++
    packF ((List.range n).map fun i => (v.map (·[i]!)).sum), replies.map (·.drop (22 + m + w)))
def openRequest (replies : List Bytes) : Option Bytes := do
  guard (replies.length = b.d.set.length ∧ ∀ x ∈ replies, x.length = 80)
  pure (head b.d.sid b.d.block ++ replies.flatten)
/-- Answer, on replies that hold a message of Check of w bytes for each other member, and then a proof if tossed. -/
def answerRequests (w : ℕ) (tossed : Bool) (replies : List Bytes) : Option (List Bytes) := do
  let t := b.d.set.length
  guard (replies.length = t ∧ b.proofs.length = t ∧ ∀ x ∈ replies, (t - 1) * w ≤ x.length ∧ (¬ tossed → x.length = (t - 1) * w))
  let proofs := if tossed then replies.map (·.drop ((t - 1) * w)) else b.proofs
  guard (∀ j < t, ∀ l ∈ verified j t Γ.T, proofs[l]!.length < 2 ^ 16)
  pure <| (List.range t).map fun j => head b.d.sid b.d.block ++
    ((List.range t).erase j).flatMap (fun l => (replies[l]!.drop (w * if l < j then j - 1 else j)).take w) ++
    (verified j t Γ.T).flatMap fun l => two proofs[l]!.length ++ proofs[l]!
end Block

end Refine.GlazeLasting
