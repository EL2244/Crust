import MoulinMajority.Model.Correct
import MoulinMajority.Witness.Runs.Spec
/-! Witnesses for correctness. Met meets the premises of Honest with a matrix and a key other than 0 and a challenge of
full weight. Completes reaches, in the game at some table of the oracles, a complete phase whose attempt is taken,
whose rounding parties are honest, whose public part is the true one and whose signature is valid. There the matrix is
0 and the hash is constant. Neither bounds a chance from below. -/
open Common MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Correct
open Classical Finset Shared.Games Moulin.Proof Common

/-- A short attempt under a key with a public vector other than 0. -/
def Met : Prop := ∃ g r rho A, ∃ (s : Pair) (m : Bytes) (y : Both Fq) (p : Pick), let pk : PK := ⟨rho, A, high (Common.image A s)⟩
  let wt := enc' 14 (A.app y.1 + y.2)
  InRange s ∧ Common.image A s ≠ 0 ∧ s.2 = 0 ∧ #{k | p.c k ≠ 0} = 49 ∧ Picked g r pk m wt p ∧
    Short A s y p (assemble pk wt p (y.1 + offset p.k + scale p.c (modq s.1)))
/-- A reachable state meets all premises of Opens and Rounds, and the signature is valid. -/
def Completes : Prop := ∃ (G : Setup) (g : Tables) (z : Play G) (v : Phase G), G.Ok ∧ Reached g z ∧
  fixed g (fails v v.Completed (fun z _ a o _ _ ok => let r := rounded a.transcript.task (fun k => v.x o k - mask z.1 a.transcript v.τ k) 0
    ¬ (ok ∧ Disjoint a.transcript.task.rounders G.corrupt ∧ v.pub = both (roundedSum z.1 a.transcript v.τ) + (modq r.1, modq r.2))) (z.1, z.2.1)) = .pure true
/-- Both witnesses. -/
def Witnesses : Prop := Met ∧ Completes
end MoulinMajority.Correct
