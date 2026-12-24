import MoulinMajority.Live.Hints.Main
import MoulinMajority.Live.PackedSign.Proof.Top
/-! # The theorems on reaching a signature on packed batches -/
namespace MoulinMajority.Live.PackedSign.Main
theorem opens_with : OpensWith := opensWith
theorem opens_signature : Opens := fun G c a s m n k o ok room packs => opensWith G c a s m n k _ _ o ok room packs (by norm_num) (by norm_num) Hints.Main.one_chance
theorem reaches_signature : Reaches := fun G c a s m n k o i ok room packs =>
  Threshold.relayReaches G i _ _ ok (signer_unnamed _ n o) ((opens_signature G c a s m n k o ok room packs).trans (packed_le c _))
theorem reaches_at_caps : AtCaps := atCaps_of opens_signature Hints.Main.failure_figure
end MoulinMajority.Live.PackedSign.Main
