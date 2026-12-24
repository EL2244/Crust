import Refine.GlazeLasting.Statement.Desk
/-! # Frames, and the coordinator of a block (section 8 of specs/glaze-lasting-samples.md)

The request for Prove is that of the lasting key. Replies stand in the order of the set. -/
noncomputable section
namespace Refine.GlazeSamples
open Classical
open Common (Bytes)
open Glaze (two)
open GlazeJoined (Desk Setting head packF unpackF verified)
open GlazeJoined.Pool (framed)

/-- A message after its length in two bytes. -/
def frame (x : Bytes) : Bytes := two x.length ++ x

/-- The block of the joined form, and the listed part and the handed parts of each proof. -/
structure Block where
  d : Desk
  proofs : List (Bytes × List Bytes)
namespace Block
variable (Γ : Setting) (b : Block)
def proveRequest (k group : ℕ) : Bytes := b.d.proveRequest k ++ two group
/-- Weigh, on replies that hold the share of the link, n differences, a listed part of m bytes and T - 1 handed parts. -/
def weighRequest (n m : ℕ) (replies : List Bytes) : Option (Bytes × List (Bytes × List Bytes)) := do
  let w := (44 * n + 7) / 8
  guard (replies.length = b.d.set.length ∧ ∀ x ∈ replies, 22 + w + m ≤ x.length)
  guard (∀ x ∈ replies, (unpackF 4 (x.take 22)).isSome)
  let v ← replies.mapM fun x => unpackF n ((x.drop 22).take w)
  let proofs ← replies.mapM fun x => (framed (Γ.T - 1) (x.drop (22 + w + m))).map ((x.drop (22 + w)).take m, ·)
  pure (head b.d.sid b.d.block ++ replies.flatMap (·.take 22) ++ packF ((List.range n).map fun i => (v.map (·[i]!)).sum), proofs)
/-- Answer, on replies that hold a message of Check of 179 bytes for each other member. The member i places before the receiver hands its part i - 1. -/
def answerRequests (replies : List Bytes) : Option (List Bytes) := do
  let t := b.d.set.length
  guard (replies.length = t ∧ b.proofs.length = t ∧ ∀ x ∈ replies, x.length = (t - 1) * 179)
  pure <| (List.range t).map fun j => head b.d.sid b.d.block ++
    ((List.range t).erase j).flatMap (fun l => (replies[l]!.drop (179 * if l < j then j - 1 else j)).take 179) ++
    (verified j t Γ.T).flatMap (b.proofs[·]!.1) ++ (verified j t Γ.T).zipIdx.flatMap fun (l, i) => frame b.proofs[l]!.2[i]!
end Block

end Refine.GlazeSamples
