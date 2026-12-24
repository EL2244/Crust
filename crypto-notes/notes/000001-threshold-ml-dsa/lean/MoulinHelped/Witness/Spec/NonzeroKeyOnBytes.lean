import MoulinHelped.Witness.Spec.NonzeroKey
import MoulinHelped.Witness.Spec.SigningOnBytes
/-! # A run on bytes that signs with a key, a matrix and a nonce other than 0 -/
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped

/-- As Signs, and the signature is Tested: Verify refuses it on each other message, and it refuses the response less
any one or more of its four terms. The statement fixes no table, and it allows shares of degree 0. It bounds no chance
from below. In the proof the matrix, the key and the nonce modulo P are those of NonzeroKey, H has the same form at
this message, the dithers are 0, and the public part is 0 at one place. The batch has no helper, and the phase is the
one of six rounds. Each of the three honest parties holds s1 and the secret part of the nonce whole, so the weights
are not tested, and that part is short, which a real batch deals with chance 2^-3,839. The wide values and the mask of
the key are 0, so the coordinator sees the key, and it sees the nonce modulo P at all places but one. The pair keys,
the tags and the audit's stream are 0, the KEM sends its key in the clear, and the phase opens one attempt of four.
The message starts with the byte 255, which the outer verifier of FIPS 204 does not form, and the only approval of a
message is the parties' own vouch. The signature is valid under each seed, all reports give the same message, and a
host also approves under a false report. The claim tests the bytes of replies alone: it reads the parties' messages as
values, and the signature is not encoded. The clause on collisions leaves out the hashes that the sessions form in the
online phase: in the proof they collide with the hash inside the signed message, and the path lies inside the
collision event that the bound on bytes pays for. -/
def SignsNonzeroKey : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (v : Correct.Phase G) (r : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ v.msg = 255 :: hashOf (hashAt k g) "holds" [r.write] ∧
  (∀ j ∈ v.d.task.parties, OnDisk d s.1.2.2.2 j v.key.keyNo r ∧ (j, r) ∈ d.vouched ∧ (j, v.msg) ∈ d.opened ∧
    ∃ l ∈ s.1.1.links, l.party = j ∧ l.task = v.d.task ∧ l.attempts ≠ 0 ∧ l.n = l.start + 5 ∧ ¬ l.isOpen ∧ l.last.toCoordinator = v.lz j) ∧
  fixed (signAt k g) (Correct.fails v v.Completed (fun z A a o p σ ok =>
    ¬ (v.Tested (signAt k g) z A a o p σ ok ∧ Certifies k g d s r σ)) s.1.2.2) = .pure true
end MoulinHelped.ByteMove.Wit
