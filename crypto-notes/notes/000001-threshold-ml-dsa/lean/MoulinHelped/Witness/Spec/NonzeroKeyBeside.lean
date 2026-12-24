import MoulinHelped.Threshold.Phase
import MoulinHelped.Witness.Spec.NonzeroKey
import MoulinHelped.Witness.Spec.SumsOpen
/-! # Four rounds beside a corrupt signer, with a key, a matrix and a nonce other than 0

The witness is one path of the game at one chosen table of the oracles. It bounds no chance from below: at a random
table Verify takes some other message, so the event has chance 0 there. -/
noncomputable section
namespace MoulinHelped.SumsOpen
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Correct
variable {G : Setup}

/-- The clauses of Tested, but for honest rounding parties: at 2 of 3 all parties round, the corrupt one too. The
public part counts what the protocol gives the corrupt party to send, on the same streams and with the dither 0.
Further, each honest party's pad of the deposit and each named vector is other than 0 at the first place in both
fields, and two honest parties hold different points of the nonce mod q. -/
def Phase.TestedBeside (b : Phase G) (g : Tables) (z : GameState G) (A : Mat) (a : PrepRun G) (o : Party G → OutputShares) (p : Pick) (σ : Sig)
    (ok : Prop) : Prop := let v := b.phase; let pk := v.key.pk A; let y := (v.y o).1; let H := b.d.task.parties \ G.corrupt
  ok ∧ 523776 < size (centred (scale p.c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq))) ∧ #{k | p.c k ≠ 0} = 49 ∧ Threshold.TruePartBeside v z a ∧
    (∀ m ≠ v.msg, Refused g pk m σ.ct σ.z) ∧ (∃ s, z.2.Consistent A v.key s ∧ s.2 ≠ 0 ∧ σ.z = y + offset p.k + scale p.c (modq s.1) ∧
      ∀ l ≠ [], l.Sublist [y - v.pub.1, v.pub.1, offset p.k, scale p.c (modq s.1)] → Refused g pk v.msg σ.ct (σ.z - l.sum)) ∧
    (∀ j ∈ H, (o j .pad 0).1 ≠ 0 ∧ (o j .pad 0).2 ≠ 0) ∧
    (∀ j ∈ b.d.task.signers, ∀ x ∈ [b.x₁, b.x₂, b.x₃, b.x₄], (x j 0).1 ≠ 0 ∧ (x j 0).2 ≠ 0) ∧
    ∃ i ∈ H, ∃ j ∈ H, ∃ k, (o i (.nonce b.τ) k).2 ≠ (o j (.nonce b.τ) k).2
/-- At some table the game reaches a completed phase on a batch with a helper and a corrupt signer, whose signature is
TestedBeside. Each honest signer's own test held, so it formed its last message. fails gives true where its last test
fails, so the test here is the negation. In the proof there are two signers, one of them corrupt, and one honest
helper. The matrix, the key and the nonce mod P are those of NonzeroKey, with its limits: H is constant but for three
points, Verify reads only the parity of a short response, t0 is s2, no hint is used, and the parties' part of the
nonce is short, while a real batch deals it uniform mod q. The corrupt signer names streams 0, so its points of the
batch are public and it shares no pad of the deposit. With one honest signer the game's own pad of each round is 0.
The two named vectors, and the two pads of the deposit, are 1 and -1 at each place. The dithers and the mask of the
key are 0, so the key opens mod P, and the nonce opens mod P at all places but one. The message has 65 bytes 0. -/
def SignsNonzeroKey : Prop := ∃ (G : Setup) (g : Tables) (u : GameState G × List (Note G)) (b : Phase G), G.Ok ∧ Trace g (GameState.init, []) u ∧
  (b.d.task.signers ∩ G.corrupt).Nonempty ∧ b.d.task.signers ≠ b.d.task.parties ∧
  (∀ j ∈ b.d.task.signers \ G.corrupt, ∃ n ∈ u.2, n.a.party = j ∧ n.a.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧
    n.x = b.x₄ j ∧ n.m = b.m₄ j ∧ n.Formed) ∧
  fixed g (fails b.phase (b.Completed u.2) (fun z A a o p σ ok => ¬ b.TestedBeside g z A a o p σ ok) u.1) = .pure true
end MoulinHelped.SumsOpen
