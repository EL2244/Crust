import MoulinMajority.Adaptive.OnBytes.Witness.Path
import MoulinMajority.Adaptive.Witness.Tie.Defs
import MoulinMajority.Witness.Spec.FullChallenge
/-! # A signing session on the wire with falls

The witness chooses the setup, the kit, the table and the draws, so it bounds no chance from below. The coordinator's steps are those of
`MoulinMajority/Model/Correct`, read on the state of the static steps that the steps with falls copy. -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- A key generation, a batch and a signing session of six rounds run on bytes to their ends, and nobody falls. Each signer holds a share of the key, and
its session has sent the sixth message and closed. The steps are the copy of a state z of the static steps, but for the count of attempts. There the
coordinator's signature is valid on the true public part, its challenge has 49 coefficients other than 0, and its response is that of the stored key.
The clause on fails says that the phase is complete and that these facts hold. As a control, the test inside the verdict on forgery, which reads no
caps, refuses some signature on the message of the session under this key, and takes it once the log of sessions is emptied. This signature need not be
the coordinator's. The bytes of the sixth message are not unpacked, and the link is tied to no task or run. In the proof three hosts use the toy KEM and a
plain batch, the matrix, the key, the nonce and the public part are 0 and H is constant, so the response is the public offset and each short response is
valid. The limits of `Spec` hold here too. -/
def Signs : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (pk : Party G → Bytes) (s : St k) (z : MoulinMajority.GameState (G.static ∅))
    (v : MoulinMajority.Correct.Phase (G.static ∅)), k.Ok ∧ (∀ M ≤ 2 ^ 72, Sized G (moves k M)) ∧ Fair k g ∧ Reached k g pk s ∧
  s.wire.fallen = ∅ ∧ s.steps.falls = [] ∧
  s.steps.w = MoulinMajority.World.up (G := G) (C := ∅) z.1 ∧ s.steps.s = { MoulinMajority.State.up (G := G) (C := ∅) z.2 with attemptsSpent := 0 } ∧
  v.d.task.parties.Nonempty ∧ (∀ j ∈ v.d.task.parties, (∃ x, (j, v.key.up, x) ∈ s.steps.s.stored) ∧
    ∃ l ∈ s.wire.links, l.party = j ∧ l.attempts ≠ 0 ∧ l.n = l.start + 5 ∧ ¬ l.isOpen ∧ l.last.toCoordinator = v.lz j) ∧
  fixed (oraTab k g) (MoulinMajority.Correct.fails v v.Completed
    (fun z A a o p σ ok => ¬ (ok ∧ #{c | p.c c ≠ 0} = 49 ∧ v.TruePublic z a o ∧ v.Signs z A a o p σ ok)) z) = .pure true ∧
  ∃ no σ, KeyOnly.weight σ.h ≤ 55 ∧ (∃ j x, s.steps.s.stored[no]? = some (j, v.key.up, x)) ∧ letI := Bad.of s.steps.fallen
    fixed (oraTab k g) (adversaryWins false (.forged no v.msg σ) s.steps.s) = .pure false ∧ fixed (oraTab k g) (adversaryWins false (.forged no v.msg σ) { s.steps.s with sessions := [] }) = .pure true
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
