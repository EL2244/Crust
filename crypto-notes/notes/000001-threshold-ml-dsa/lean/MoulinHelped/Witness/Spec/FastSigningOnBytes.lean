import MoulinHelped.Model.CorrectFast
import MoulinHelped.Witness.Spec.SigningOnBytes
/-! # A four-round online phase on bytes under approvals -/
open MoulinHelped.Approvals MoulinHelped.Correct
noncomputable section
namespace MoulinHelped.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
variable {G : Setup}

/-- Each party of the batch signs in the phase. Each has sent its four messages, the replies are their sums, and the
acceptance bit is 1 under the returned value. -/
structure Shown (b : FastPhase G) (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop
    extends b.phase.Ready z A a where
  alone : b.d.task.signers = b.d.task.parties ∧ b.h₄ = 0
  sent : ∀ j ∈ b.d.task.signers, ∃ c ∈ z.2.runs, c.party = j ∧ c.own = (b.no, o j) ∧ c.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧
    c.log.map (·.2.sum) = [b.m₄ j, b.m₃ j, b.m₂ j, b.m₁ j]
  sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j ∧ b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j
  passes : ∑ j ∈ range 120 with Admitted b.d.task.row (b.r₂.sum ((b.phase.taken pick).idxOf b.τ)).1 j,
    (secretOf b.d.task.parties b.d.task.f o (.noise b.τ) (1 + j)).1 = 1
/-- As Signs, for the four-round phase: each signer's session sent the fourth message and closed. In the witness the batch
has no helper, and the pads are 0. -/
def SignsBrief : Prop := ∃ (G : Setup) (k : Kit G) (g : Tab k) (d : Hosts G) (s : St k) (b : FastPhase G) (r : Report),
  k.Ok ∧ Fair k g ∧ Gated k g (d, s) ∧ ¬ Clash (hashAt k g) d.seen ∧ b.phase.msg = 255 :: hashOf (hashAt k g) "holds" [r.write] ∧
  (∀ j ∈ b.d.task.signers, OnDisk d s.1.2.2.2 j b.key.keyNo r ∧ (j, r) ∈ d.vouched ∧ (j, b.phase.msg) ∈ d.opened ∧
    ∃ l ∈ s.1.1.links, l.party = j ∧ l.fast ∧ l.n = l.start + 3 ∧ ¬ l.isOpen ∧ l.last.sum = b.m₄ j) ∧
  fixed (signAt k g) (Correct.fails b.phase (Shown b) (fun z A a o p σ ok =>
    ¬ (ok ∧ #{c | p.c c ≠ 0} = 49 ∧ b.phase.TruePublic z a o ∧ b.phase.Signs z A a o p σ ok ∧ Certifies k g d s r σ)) s.1.2.2) = .pure true
end MoulinHelped.ByteMove.Wit
