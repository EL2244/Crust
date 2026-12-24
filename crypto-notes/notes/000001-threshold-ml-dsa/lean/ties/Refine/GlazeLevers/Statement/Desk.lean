import Refine.GlazeLevers.Statement.Request
import Refine.GlazeSamples.Statement.Desk
/-! # The coordinator of a pool (section 5 of specs/glaze-lasting-levers.md)

A round is open until all messages are in, and closed until its replies leave, with the word or without. The block is that of the samples, on ready blocks. -/
noncomputable section
namespace Refine.GlazeLevers
open Rust Classical
open Common (Bytes)
open Glaze (F)
open GlazeJoined (Setting InWindow)
open GlazeJoined.Pool (framed)
open GlazeLasting (need due)
open GlazeSamples (frame)
open MoulinUnaided.Wire (Calls Chan Fits Gather len packMod readMod)
open glaze_lasting (error.Abort)
open Pool (Ask)

/-- The channel, the number of the round, the chain, the open round with the sums of what rides beside it, the handed messages of Upload by receiver and
sender, the closed round with its replies up to the word and after it, and the last openings by coin. -/
structure Hub where
  ch : Chan
  round : ℕ
  chain : Chain
  gather : Option Gather
  (sums carries : Option Adder)
  values : List F
  frames : List (List Bytes)
  closed : Option (List Bytes × List Bytes)
  last : List (Option F)
namespace Hub
variable (O : Calls) (a : Ask) (h : Hub)
def opened : Hub := let stage := a.stage h.round; let p := a.plan
  { h with gather := some ⟨a.fields h.round, h.ch.parties, fun _ => none⟩
           sums := if stage = .upload then some ⟨p.sb, .replicate p.n 0⟩ else h.sums
           values := if stage = .chain then .replicate (h.chain.values a.L) 0 else h.values
           carries := if stage ≠ .chain then h.carries else if h.chain.round = 0 then some ⟨cb a.set.length, .replicate (256 * p.products.length) 0⟩ else none }
def start (ch : Chan) : Hub := let n := a.set.length
  opened a ⟨ch, 0, .start a.L a.ahead, none, none, none, [], .replicate n (.replicate n []), none, .replicate a.L.coins none⟩
def gathered (g : Gather) (j : ℕ) (y : Bytes) : Except error.Abort Gather := (g.take j y).mapError .Engine
/-- The message of place j: fields, then samples and frames at Upload, or bits and values in the chain. -/
def taken (j : ℕ) (y : Bytes) : Except error.Abort Hub := do
  let g ← due h.gather
  need (j < a.set.length ∧ j ∈ g.owing) .State
  if let some s := h.sums then
    let sent := g.fields.flatMap (·.sent g.parties j); let n := len sent; let m := n + a.plan.sentSamples
    need (m ≤ y.length ∧ Fits sent (y.take n)) .Form
    let some x := framed (a.set.length - 1) (y.drop m) | throw .Form
    let some s := s.take ((y.take m).drop n) | throw .Form
    pure { h with sums := some s, gather := some (← gathered g j (y.take n))
                  frames := x.zipIdx.foldl (fun b (m, k) => b.modify (if k < j then k else k + 1) (·.set j m)) h.frames }
  else if a.stage h.round ≠ .chain then pure { h with gather := some (← gathered g j y) }
  else
    let n := if h.carries.isSome then a.plan.sentBits a.set.length else 0
    need (y.length = n + (44 * h.values.length + 7) / 8 ∧ Fits [.mod Moulin.P h.values.length] (y.drop n)) .Form
    let some c := h.carries.mapM (·.take (y.take n)) | throw .Form
    pure { h with carries := c, gather := some (← gathered g j []), values := List.zipWith (· + ·) h.values (readMod Moulin.P (y.drop n)) }
def take (j : ℕ) (y : Bytes) : Except error.Abort Unit × Hub := match h.taken a j y with | .ok h => (.ok (), h) | .error e => (.error e, h)
/-- The last openings of the blocks in their last round. -/
def kept : List (Option F) := (h.chain.running.foldl (init := (h.last, h.chain.squared.length * a.L.per * a.L.sources)) fun (v, i) (b, r) =>
  (if r = a.L.rounds then v.mapIdx fun k x => if k / a.L.per = b then some h.values[i + k % a.L.per]! else x else v, i + a.L.openings r)).1
/-- The slots of Q cy come off the sums of squares. -/
def carried (off : List F) : List F := let places := h.chain.squared.flatMap a.L.squarePlaces
  h.values.mapIdx fun i x => if i < places.length then x - off[places[i]!]! else x
/-- What rides beside the fields: the part for all, and the part after the word for each place. -/
def beside : Bytes × List Bytes × Hub := let n := a.set.length
  match h.sums with
  | some s => let x := a.plan.closeSums n s.sums
    (x.1, x.2.mapIdx fun j y => y ++ (h.frames[j]!.eraseIdx j).flatMap frame,
      { h with sums := none, ch := { h.ch with dg := Chain.fold h.ch.dg x.1 }, frames := h.frames.mapIdx fun j row => row.mapIdx fun i m => if i = j then m else [] })
  | none => if a.stage h.round ≠ .chain then ([], .replicate n [], h) else match h.carries with
    | some c => let x := closeCarries n c.sums; let v := h.carried a x.1
      (packMod v, x.2, { h with last := h.kept a, carries := none, values := v })
    | none => (packMod h.values, .replicate n [], { h with last := h.kept a })
def close : Except error.Abort Unit × Hub := match h.gather with
  | none => (.error .State, h)
  | some g => if g.owing ≠ [] then (.error .State, h) else
    let x := beside a { h with gather := none, ch := h.ch.absorb O (g.landed []) }
    (.ok (), { x.2.2 with closed := some ((g.parties.places .all).map (g.reply [] O · ++ x.1), x.2.1) })
def TakesWord : Prop := h.closed.isSome ∧ a.stage h.round = .chain ∧ h.chain.Waits
def Idle : Prop := h.chain.Empty ∧ h.chain.Waits
def Over : Prop := h.chain.Empty ∧ ¬ h.chain.Waits
def Ready (b : ℕ) : Prop := b < a.L.blocks ∧ h.last[b * a.L.per]!.isSome
/-- The replies of the closed round. In the chain the sums and the word enter the digest. -/
def replies (word : Bool) : Except error.Abort (List Bytes) × Hub :=
  if ¬ (if word then h.TakesWord a else ¬ h.Idle) then (.error .State, h) else match h.closed with
  | none => (.error .State, h)
  | some (front, after) =>
    let chained := a.stage h.round = .chain
    let front := if chained ∧ h.chain.Waits then front.map (· ++ le 1 word.toNat) else front
    let h := if chained then { h with ch := { h.ch with dg := Chain.fold h.ch.dg front[0]! }, chain := h.chain.advance word } else h
    let h := { h with closed := none, round := h.round + 1 }
    (.ok (List.zipWith (· ++ ·) front after), if h.Over then h else h.opened a)
end Hub

/-- The attempts with a pick whose scores and last opening sum into the window, in a ready block of a pool with the attempts of the row, and the first one of least score among them. -/
def passing (Γ : Setting) (b : GlazeSamples.Block) (a : Ask) (h : Hub) : List ℕ := if ¬ (a.L.per = Γ.per ∧ h.Ready a b.d.block) then [] else
  (List.range b.d.scores.length).filter fun k => b.d.picks[k]!.isSome ∧ ∃ x ∈ h.last[b.d.block * Γ.per + k]!, InWindow Γ (x :: b.d.scores[k]!)
def call (Γ : Setting) (b : GlazeSamples.Block) (a : Ask) (h : Hub) : Option ℕ := (passing Γ b a h).argmin fun k => b.d.picks[k]!.elim 0 (·.score)

end Refine.GlazeLevers
