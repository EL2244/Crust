import NistP.Small.Init.Sound
import NistP.Small.Init.Seedless
import NistP.Kernel.For.Chain
/-! # A null seed is refused -/
namespace NistP.Small.Init
open Isa NistP.Small.Text
set_option maxRecDepth 20000

def zeros (D : Dump) : List (ℕ × Atom) := (List.range (cellsOf D.form.size)).map (·, .c 0)
def unkept (D : Dump) : List (ℕ × Atom) := [0, 1, 2, 3, 17].map (Seam.words D 3 + ·, .c 0)

/-- STATUS: with a null seed, fastp_ecdh gives 1 and zeros, over each field. -/
theorem ecdh_null : ∀ x ∈ written% ecdhs, Fails x.1 (Text.entry x.2 1 0) (zeros x.2) := fun x h =>
  fails_walks ((show ∀ x ∈ written% ecdhs, Walks x.1 rules [] (Text.entry x.2 1 0) (keeps (zeros x.2)) by each_way [[[]]] (fun _ => Plot.outsRope)) x h)
/-- STATUS: with a null seed, fastp_prepare_peer gives 1 and a peer that is not valid and has no seed, over each field in assembly. -/
theorem peer_null : ∀ x ∈ written% peers, Fails x.1 (Prep.entry x.2 3) (unkept x.2) := fun x h =>
  fails_walks ((show ∀ x ∈ written% peers, Walks x.1 rules [] (Prep.entry x.2 3) (keeps (unkept x.2)) by each_way [[[]]] (fun _ => Plot.outsRope)) x h)

end NistP.Small.Init
