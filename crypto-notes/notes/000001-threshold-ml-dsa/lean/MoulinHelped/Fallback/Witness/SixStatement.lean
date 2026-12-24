import MoulinHelped.Fallback.Witness.Statement
/-! # A witness for a signature in six rounds -/
noncomputable section
namespace MoulinHelped.Fallback.Witness
open Classical Finset Shared.Games Moulin.Proof Common Correct

/-- With the limit 0 and no helper out of reach, the rule gives six rounds. The phase on one attempt ends with no finding, and the
coordinator counts one valid signature. The pick of that attempt has a challenge with 49 coefficients other than 0. All members of
the committee sign, at least three, and all are honest. The batch has no helper. In the witness the matrix,
the key and the nonce are 0, and H is constant. -/
def SignsInSix : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ) (g : Tables) (y : RunSummary G × Memory G) (z : GameState G) (S : List (Party G))
  (v : ℕ → Phase G), G.Ok ∧ G.corrupt = ∅ ∧ Passive B ∧ Walks B n 0 g y z ∧ S.toFinset = G.members y.1.1.committee ∧ 3 ≤ #S.toFinset ∧
  y.2.log = [{ msg := [], four := false, linked := true, finding := false, helpers := 0, attempts := 1, signatures := 1 }] ∧
  y.2.ended = [(v, 1)] ∧ Opened z y.1.1 S S [0] false 6 ∧
  OnlySilence y.1 ∧ let A := g (.a (v 0).key.rho)
  ∃ wt p, (v 0).digits A 0 = some wt ∧ Picked g (v 0).d.task.row ((v 0).key.pk A) (v 0).msg wt p ∧ #{k | p.c k ≠ 0} = 49
end MoulinHelped.Fallback.Witness
