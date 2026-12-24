import MoulinHelped.Model.CorrectFast
import MoulinHelped.Witness.Spec.NonzeroKey
/-! # Four rounds that sign with a key, a matrix and a nonce other than 0 -/
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Correct
open Finset Shared.Games Moulin.Proof Common

/-- The response that the sum x of the last round gives at the n-th taken attempt. -/
def FastPhase.formed {G : Setup} (b : FastPhase G) (p : Pick) (n : ℕ) (x : MoulinMajority.Vals) : Vec 5 Fq :=
  (fun k : Fin (5 * 256) => ((x (1280 * n + k)).1.val : Fq)) + offset p.k + b.pub.1
/-- As NonzeroKey, for the online phase in four rounds on a batch with a helper, with the same table, key and nonce and
the same limits. Verify also refuses the response that the signers' last messages form alone, and the one that the
coordinator's own term forms alone. In the witness two signers and one helper are honest, and the pads are 0. Each
party holds the key, the nonce and the values of the checks whole. The statement says nothing of those values; in the
proof the coordinator's last term is 1 at each place. -/
def NonzeroKeyFast : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (b : FastPhase G), G.Ok ∧ Reached g z ∧ b.d.task.signers ≠ b.d.task.parties ∧
  fixed g (fails b.phase b.Completed (fun z A a o p σ ok => let pk := b.phase.key.pk A; let m := ∑ j ∈ b.d.task.signers, b.m₄ j
    ¬ (b.phase.Tested g z A a o p σ ok ∧
      ∀ n, σ.z = b.formed p n (m + b.h₄) → ∀ x ∈ [m, b.h₄], Refused g pk b.phase.msg σ.ct (b.formed p n x))) (z.1, z.2.1)) = .pure true
end MoulinHelped.Correct
