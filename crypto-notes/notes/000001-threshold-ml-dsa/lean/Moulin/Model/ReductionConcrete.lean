import Moulin.Model.Reduction
noncomputable section
namespace Moulin.Proof.Chain
open Shared.Games Common Moulin.Proof.Box
open Common (Sends)
open Shared.Gauss (selfTarget)
/-- The constants that are proved for the nonce's distribution. The last, 2^-199 for each block, is the floor of the
bound. -/
def law21 : Constants := ⟨1 + 1 / 2 ^ 63, 1 + 1 / 2 ^ 60, 1 / 2 ^ 199⟩
/-- The rejection theorem holds at these constants, and the matrix mixes. -/
def Met : Prop := TheoremG law21 ∧ Mixes
end Moulin.Proof.Chain
