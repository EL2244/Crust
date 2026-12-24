import MoulinMajority.Proof.Approvals.Plan
import MoulinMajority.Witness.OnBytes.Spec
import MoulinMajority.Witness.Spec.FullChallenge
/-! # Witnesses on bytes under approvals

The paths run the layer of approvals in front of the game on bytes, at a table of that game's oracles. Each witness
chooses the setup, the kit, the table and the draws. It bounds no chance from below. -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G) (g : Tab k)

/-- The oracles of signing at the table g. -/
def signAt : Correct.Tables := fun o => g (.inl (.inr (.inr o)))
/-- Hash at the table g. -/
def hashAt (y : Bytes) : Dig := g (funAt k (.hash y))
/-- The game on bytes answers the call x at the state s with r, and goes to s'. -/
abbrev Answers' (x : ByteMove G) (s : St k) (r : x.Reply) (s' : St k) : Prop := Answers k g s x r s'
/-- Calls to the layer of approvals lead to the state z. The game on bytes answers each call that the layer makes. -/
inductive Gated : Hosts G × St k → Prop
  | first {pk s} : (pk, s) ∈ (fixed g (Hop.raise ((Γ k).first ()))).support → Gated ({ pk := pk }, s)
  | step {z z' : Hosts G × St k} (x : Call G) {y} : Gated z →
      Approvals.Path (Answers' k g) (Approvals.answer k x z.1) z.2 (y, z'.1) z'.2 → Gated z'
/-- At each host the layer takes the report r with the signature σ as a certificate, and approves some message under it. -/
def Certifies (d : Hosts G) (s : St k) (r : Report) (σ : Sig) : Prop := ∀ j, ∃ m d',
  Approvals.Path (Answers' k g) (Approvals.answer k (.inl (.approve (k.host j) (r, σ) m)) d) s (some (), d') s
/-- Under approvals, a key generation, a batch and an online phase run on bytes to their ends, with no collision of Hash
among the layer's inputs. Each party holds the report r of its key on its disk and vouched for it. Its opening of the
phase on the message for r found the approval, and its session sent the sixth message and closed. The signature is
valid on the true public part, its challenge has 49 coefficients other than 0, and its response is that of the stored
key. It certifies r. The statement fixes no table. In the proof the matrix and the key are 0 and H is constant, so
each short response is valid and validity tests shortness alone; the last messages open to 0 and the public part is 0,
so the clauses on them read 0 = 0; the three parties are honest. The message starts with the byte 255, which the outer
verifier of FIPS 204 does not form, and the only approval of a message is the parties' own vouch. -/
def Signs : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (v : Correct.Phase G) (r : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ v.msg = 255 :: hashOf (hashAt k g) "holds" [r.write] ∧
  (∀ j ∈ v.d.task.parties, OnDisk d s.1.2.2.2 j v.key.keyNo r ∧ (j, r) ∈ d.vouched ∧ (j, v.msg) ∈ d.opened ∧
    ∃ l ∈ s.1.1.links, l.party = j ∧ l.attempts ≠ 0 ∧ l.n = l.start + 5 ∧ ¬ l.isOpen ∧ l.last.toCoordinator = v.lz j) ∧
  fixed (signAt k g) (Correct.fails v v.Completed (fun z A a o p σ ok =>
    ¬ (ok ∧ #{c | p.c c ≠ 0} = 49 ∧ v.TruePublic z a o ∧ v.Signs z A a o p σ ok ∧ Certifies k g d s r σ)) s.1.2.2) = .pure true
end MoulinMajority.ByteMove.Wit
