import Refine.SeedEngine.Statement.PartHash
import Refine.SeedEngine.Statement.Relay
import Refine.SeedEngine.Statement.Unseen
/-! # Parts of replies: the coordinator

Section 1 of specs/moulin-on-coverings.md. The answers to places are those of Statement.Replies. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- The reply to rank v without the sums that it does not see. -/
def seenTo (P : Plan) (l : List Answer) (v : ℕ) : Bytes := l.flatMap fun a =>
  ((a.lists.filter (·.1 ≠ v)).flatMap (·.2)) ++ if Gets a.place (holder P v) ∧ ¬ Hides a.place (holder P v) then a.sum else []
/-- The bytes that enter the chain outside parts, and the replies of part i. -/
def chainedApart (l : List Answer) : Bytes :=
  l.flatMap fun a => a.lists.flatMap (·.2) ++ if a.place.unseen.val ≠ 0 ∨ IsLoose a.place then [] else a.sum
def partBytes (l : List Answer) (i : ℕ) : Bytes := l.flatMap fun a => if a.place.unseen.val ≠ 0 ∧ a.place.part.val = i then a.sum else []
/-- The hashes h_i of all parts of round r, and those that end the reply to rank v. -/
def partHashes (P : Plan) (r : ℕ) (g : Bytes) (l : List Answer) : List Bytes :=
  (List.range (unseenSets P r).length).map fun i => partHash r g i (partBytes l i)
def hashesTo (P : Plan) (r : ℕ) (g : Bytes) (l : List Answer) (v : ℕ) : Bytes :=
  (List.range (unseenSets P r).length).flatMap fun i => if (unseenSets P r)[i]!.testBit (holder P v) then partHash r g i (partBytes l i) else []
/-- One step of the coordinator. It parts from coordinate only in a round that passes. -/
def coordinateParts (P : Plan) (x : Coordinator) (m : List Bytes) : Except Abort (List Bytes) × Coordinator :=
  match coordinate P x m, x.next with
  | (.ok out, y), some r =>
    if 1 ≤ r ∧ r ≤ rounds P then
      let l := answers P r m
      (.ok ((ranks P).map fun v => seenTo P l v ++ hashesTo P r x.g l v ++ (verdictTo P r m v).getD []),
        { y with g := digest "seed-engine/chain" (le 2 r ++ x.g ++ (chainedApart l ++ (partHashes P r x.g l).flatten)) })
    else (.ok out, y)
  | z, _ => z

/-- **Sizes with parts.** parts_in gives the sets of the parts, and a reply has the bytes of the places that its target sees and 64 for
each part that it does not see, then those of the sums of a Verdict in a run and, if the target seals a list, 32 for the sum of tags. On a plain plan these are
the sizes of Statement.Sizes. -/
def SizesParts : Prop := Words64 → ∀ P, Regular P → PartsOk P → ∀ r : Usize, 1 ≤ r.val → r.val ≤ rounds P →
  parts.Plan.parts_in P r ⦃ x => nats x.val = unseenSets P r.val ⦄ ∧
  (∀ p ∈ places P r.val, let s := step P p; s.unseen.val ≠ 0 → (unseenSets P r.val)[s.part.val]? = some s.unseen.val) ∧
  (Plain P → unseenSets P r.val = []) ∧ ∀ v : Usize, v.val < 32 →
    (∀ p < P.steps.val.length, Step.replied (step P p) v ⦃ x => x.val = seenBytes (step P p) v.val ⦄) ∧
    Plan.replied P r v ⦃ x => x.val = seenBy P r.val v.val + tailBytes P r.val + sumBytes P r.val v.val ⦄
/-- **The coordinator with parts,** on plans with no guards. new starts before Join, and round returns on all messages. The reply to a member of Z_i leaves the
replies of part i out and holds h_i after the places, and the chain reads the other replies and then all h_i. Each reply has the length
that its target expects, where both lengths leave out the sums of a Verdict in a run. On a plain plan this is coordinate. -/
def RelaysParts : Prop := Words64 → ∀ P, Regular P → PartsOk P → P.seals = none →
  (∀ rid, relay.Relay.new P rid ⦃ c => Coordinates P c ⟨bytes rid.val, some 0, fun _ => .none⟩ ⦄) ∧
  (∀ c x, Coordinates P c x → ∀ m : Slice (alloc.vec.Vec U8), relay.Relay.round c m ⦃ e c' =>
    Matches (fun a b => owned a.val = b) e (coordinateParts P x (owned m.val)).1 ∧ Coordinates P c' (coordinateParts P x (owned m.val)).2 ⦄) ∧
  (∀ r g m, 1 ≤ r → r ≤ rounds P → Passes P r m → ∀ v ∈ ranks P,
    (seenTo P (answers P r m) v ++ hashesTo P r g (answers P r m) v).length = seenBy P r (holder P v)) ∧
  (Plain P → coordinateParts P = coordinate P)
/-- **One chain with parts.** From its reply and its own lists a target rebuilds the bytes that entered the chain outside parts, and the
replies of each part that it sees. If it misses one part alone, the bytes after the places start with the hash of this part. -/
def OneChainParts : Prop := ∀ P, Regular P → PartsOk P → ∀ r g m, 1 ≤ r → r ≤ rounds P → Passes P r m → ∀ v ∈ ranks P,
  let l := answers P r m
  let j := holder P v
  let Z := unseenSets P r
  let rest := hashesTo P r g l v ++ (verdictTo P r m v).getD []
  let all := (places P r).map (step P)
  rebuild (all.flatMap fun s => if s.unseen.val ≠ 0 then [(false, seenBytes s j, false)] else portions s j) (seenTo P l v ++ rest)
    (ownLists P r j m[v]!) = chainedApart l ∧
  (∀ i, ¬ Z[i]!.testBit j → rebuild (all.map fun s => (false, seenBytes s j, decide (s.unseen.val ≠ 0 ∧ s.part.val = i)))
    (seenTo P l v ++ rest) [] = partBytes l i) ∧
  ∀ i < Z.length, Z[i]!.testBit j → (∀ i' < Z.length, Z[i']!.testBit j → i' = i) → rest.take 64 = partHash r g i (partBytes l i)
/-- The premises on plans can be met, on a plan changed by hand: a round has two parts, each hidden from a target. The plan of the proof has no guards, which this claim does not state. -/
def PartedMet : Prop := ∃ P r, Regular P ∧ PartsOk P ∧ 1 ≤ r ∧ r ≤ rounds P ∧ unseenSets P r = [1, 2] ∧ allTargets P = [0, 1, 2]

end Refine.SeedEngine.Batch
