import MoulinHelped.Witness.Spec.FastSigningOnBytes
import MoulinHelped.Witness.Spec.NonzeroKey
/-! # Four rounds on bytes that sign with a key, a matrix and a nonce other than 0 -/
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped

/-- As the witness on bytes for six rounds, with its values and limits, for the four-round phase: each signer formed its
fourth message, so its own check passed, and its session sent it and closed. The batch has no helper, and the pads are
0. The statement says nothing of the values that the batch deals for the checks; in the proof each of them is 1. -/
def SignsNonzeroKeyFast : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (b : Correct.FastPhase G) (r : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ b.phase.msg = 255 :: hashOf (hashAt k g) "holds" [r.write] ∧
  (∀ j ∈ b.d.task.signers, OnDisk d s.1.2.2.2 j b.key.keyNo r ∧ (j, r) ∈ d.vouched ∧ (j, b.phase.msg) ∈ d.opened ∧
    (j, ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩) ∈ s.1.2.2.2.fast.marks.map (·.1) ∧
    ∃ l ∈ s.1.1.links, l.party = j ∧ l.task = b.d.task ∧ l.fast ∧ l.n = l.start + 3 ∧ ¬ l.isOpen ∧ l.last.sum = b.m₄ j) ∧
  fixed (signAt k g) (Correct.fails b.phase (Shown b) (fun z A a o p σ ok =>
    ¬ (b.phase.Tested (signAt k g) z A a o p σ ok ∧ Certifies k g d s r σ)) s.1.2.2) = .pure true
end MoulinHelped.ByteMove.Wit
