import Refine.GlazeLasting.Statement.Desk
import Refine.GlazeLasting.Statement.Late
import Refine.GlazeJoined.Statement.Rules
/-! # A signer reads what the coordinator writes

These claims are on the two texts. They say that each request from Prove on passes the tests of form and carries the parts of the replies. They do not say
that a signer's replies have the lengths asked here, or that the other tests pass. -/
noncomputable section
namespace Refine.GlazeLasting.Desk
open Rust Classical
open Common (Bytes)
open Glaze (F Four)
open GlazeJoined (Setting cut head packF verified)
open MoulinUnaided.Wire (packMod)

/-- The head names its block. -/
def Heads : Prop := ∀ (Part : Type) (p : Sign.Pool Part) b rest, 8 ≤ p.run.sid.length → b < p.state.length → b < 2 ^ 32 → p.block (head p.run.sid b ++ rest) = .ok b
/-- Prove and Fix, on a block whose sum, path, seeds and scores have their lengths. -/
def Proves : Prop := ∀ (Γ : Setting) (B : Block) k group, let path := Glaze.path B.d.tree k
  8 ≤ B.d.sid.length → k < B.d.scores.length → k < 2 ^ 16 → group < 2 ^ 16 → B.d.sums[k]!.length = Γ.cb → path.length = Glaze.depth Γ.per →
  (∀ x ∈ path, x.length = 64) → B.d.seeds.length = 32 * Γ.signers → B.d.scores[k]!.length = Γ.signers →
  Sign.readCall Γ (B.proveRequest k group) = some ⟨k, group, B.d.sums[k]!, path, B.d.seeds, B.d.scores[k]!⟩
/-- A block has these lengths once the coordinator has taken commitments, seeds of 32 bytes and scores from a set of the size of the row. -/
def Lengths : Prop := ∀ H (Γ : Setting) sid set b x M y picks z d, Γ.secret = 32 → set.length = Γ.signers → GlazeJoined.Desk.start H Γ sid set b x = some d →
  let d₁ := d.takeSeeds H Γ M y; let d₂ := (d₁.2.scoreRequest Γ picks).2.takeScores Γ z
  d₁.1 → d₂.1 → d₂.2.scores.length = Γ.per ∧ ∀ k < Γ.per, let path := Glaze.path d₂.2.tree k
    d₂.2.sums[k]!.length = Γ.cb ∧ path.length = Glaze.depth Γ.per ∧ (∀ x ∈ path, x.length = 64) ∧ d₂.2.seeds.length = 32 * Γ.signers ∧
    d₂.2.scores[k]!.length = Γ.signers
/-- A reply to Prove or Fix. -/
structure Sent where
  link : Four
  string : Bytes
  shares : List F
  rest : Bytes
def Sent.bytes (x : Sent) : Bytes := packF (List.ofFn x.link) ++ x.string ++ packMod x.shares ++ x.rest
/-- Weigh and Call toss read all links, all strings and the sums of the shares. The coordinator keeps the rests. -/
def Weighs : Prop := ∀ (O : Relation.Fns) (p : Sign.Pool O.Part) (B : Block) (tossed : Bool) (xs : List Sent) (c : Sign.Called),
  let t := xs.length; let m := if tossed then 48 else 0
  8 ≤ B.d.sid.length → B.d.set.length = t → p.run.size = t → (xs.map (·.link))[p.run.place]! = c.link →
  (∀ x ∈ xs, x.string.length = m ∧ x.shares.length = p.count ∧ (tossed → x.rest = [])) →
  ∃ y, B.weighRequest p.count tossed (xs.map (·.bytes)) = some (head B.d.sid B.d.block ++ y, xs.map (·.rest)) ∧ y.length = (22 + m) * t + p.sumsBytes ∧
    (y.drop (22 * t)).take (m * t) = xs.flatMap (·.string) ∧
    p.readSums c (y.take (22 * t)) (y.drop ((22 + m) * t)) = .ok (xs.map (·.link), (List.range p.count).map fun i => (xs.map (·.shares[i]!)).sum)
/-- Open reads each reply to Call toss. -/
def Opens : Prop := ∀ (B : Block) (xs : List Bytes), B.d.set.length = xs.length → (∀ x ∈ xs, x.length = 80) →
  ∃ y, B.openRequest xs = some (head B.d.sid B.d.block ++ y) ∧ y.length = 80 * xs.length ∧ cut 80 xs.length y = xs
/-- Answer at place j reads the message m l j of each other place l, and the proof of each place that it verifies. -/
def Answers : Prop := ∀ (Γ : Setting) (B : Block) w (tossed : Bool) (m : ℕ → ℕ → Bytes) (π : ℕ → Bytes), let t := B.d.set.length
  (∀ l j, (m l j).length = w) → (∀ l, (π l).length < 2 ^ 16) → B.proofs.length = t → (¬ tossed → B.proofs = (List.range t).map π) →
  ∃ ys, B.answerRequests Γ w tossed ((List.range t).map fun l => ((List.range t).erase l).flatMap (m l) ++ if tossed then π l else []) = some ys ∧ ys.length = t ∧
    ∀ j < t, ∃ a b, ys[j]! = head B.d.sid B.d.block ++ a ++ b ∧ a = ((List.range t).erase j).flatMap (m · j) ∧ a.length = (t - 1) * w ∧
      GlazeJoined.Pool.framed (verified j t Γ.T).length b = some ((verified j t Γ.T).map π)
/-- **The texts of signer and coordinator meet**, and the masks of the responses cancel, since the response is that of the joined form. -/
def Joins : Prop := (∀ sid b, 8 ≤ sid.length → (head sid b).length = 12) ∧ Heads ∧ Proves ∧ Lengths ∧ Weighs ∧ Opens ∧ Answers ∧ GlazeJoined.Adds

end Refine.GlazeLasting.Desk
