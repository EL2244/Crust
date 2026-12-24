import OnBinary.Hashes
import Sponge.SignerBin
import Small.Ends
/-! What the images do on the small machine. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

theorem bin_ends {ε : Type} {code : ε → Proc} (he : ∀ e, code e ∈ binEntries) (i : Bool) : let B := signer code i
    Ends.Implements B code (binShows code i) ∧ Ends.Real B code (binHashes i) ∧ Ends.Wipes B code ∧
    Ends.Sponged B code (OnBinary.place i) (binSponge i) ∧ Ends.Permutes B code (OnBinary.place i) (binKeccak i) ∧ ∃ H : Shell ε, H.Ok B code :=
  have c := bin_of he i
  have a := Ends.carries c (real_of he i)
  ⟨a.1, a.2.1, a.2.2, Ends.sponged c (on_of he i).1, Ends.permutes c (on_of he i).2, c.2.2.2⟩
end Small
