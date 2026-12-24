import Runs.Perm
import Runs.End
/-! What the binaries carry over the permutation. -/
namespace MlDsa.Signer.Free
open Processor OnBinary
open OnProgram (entry)
theorem over (i : Bool) : Ends.Sponged (place i) (signer entry i) entry (binSponge i) ∧ Ends.Permutes (place i) (signer entry i) entry (binKeccak i) :=
  ⟨sponged i, permutes_of OnProgram.entry_mem i⟩
end MlDsa.Signer.Free
