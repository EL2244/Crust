import Refine.GlazeSamples.Statement.Desk
import Refine.GlazeLasting.Statement.Hub
import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeSamples.Statement.Check
import Refine.GlazeLasting.Statement.Late
import Refine.GlazeLasting.Statement.Joins
/-! # A signer reads what the coordinator writes

These claims are on the texts, and Refine.GlazeLevers joins them with its own. They say that the requests for Prove and Answer pass the tests on lengths and frames and carry the parts of
the replies. They do not say that a signer's replies have the lengths asked here, or that the other tests pass. -/
noncomputable section
namespace Refine.GlazeSamples.Desk
open Rust Classical
open Common (Bytes)
open Glaze (F Four)
open GlazeJoined (Setting cut head packF verified)
open GlazeJoined.Pool (framed)
open MoulinUnaided.Wire (packMod)

/-- Prove, on a block whose sum, path, seeds and scores have their lengths. -/
def Proves : Prop := ∀ (Γ : Setting) (B : Block) k group, let path := Glaze.path B.d.tree k
  8 ≤ B.d.sid.length → k < B.d.scores.length → k < 2 ^ 16 → group < 2 ^ 16 → B.d.sums[k]!.length = Γ.cb → path.length = Glaze.depth Γ.per →
  (∀ x ∈ path, x.length = 64) → B.d.seeds.length = 32 * Γ.signers → B.d.scores[k]!.length = Γ.signers →
  GlazeLasting.Sign.readCall Γ (B.proveRequest k group) = some ⟨k, group, B.d.sums[k]!, path, B.d.seeds, B.d.scores[k]!⟩
/-- A reply to Prove. -/
structure Sent where
  link : Four
  shares : List F
  listed : Bytes
  handed : List Bytes
def Sent.bytes (x : Sent) : Bytes := packF (List.ofFn x.link) ++ packMod x.shares ++ (x.listed ++ x.handed.flatMap frame)
/-- Answer at place j reads the message k l j of each other place l, and of the place number i that it verifies the listed part and the handed part i. -/
def Answers : Prop := ∀ (Γ : Setting) (B : Block) m (k : ℕ → ℕ → Bytes), let t := B.d.set.length
  (∀ l j, (k l j).length = 179) → B.proofs.length = t → (∀ x ∈ B.proofs, x.1.length = m ∧ ∀ y ∈ x.2, y.length < 2 ^ 16) →
  ∃ ys, B.answerRequests Γ ((List.range t).map fun l => ((List.range t).erase l).flatMap (k l)) = some ys ∧ ys.length = t ∧
    ∀ j < t, let v := verified j t Γ.T; ∃ a b c, ys[j]! = head B.d.sid B.d.block ++ a ++ (b ++ c) ∧ a = ((List.range t).erase j).flatMap (k · j) ∧
      a.length = (t - 1) * 179 ∧ b.length = v.length * m ∧ cut m v.length (b ++ c) = v.map (B.proofs[·]!.1) ∧
      framed v.length c = some (v.zipIdx.map fun (l, i) => B.proofs[l]!.2[i]!)
end Refine.GlazeSamples.Desk
