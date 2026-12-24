import Rime.BoundSessions.Model.Signing
import Rime.Proof.HashBytes.CleanRare
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding Rime.Whole
variable {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) (hn : ρ.n ≤ 5) (ht : ρ.t ≤ 5) (hk : ρ.K ≤ 900)
  (hf : w.pre.length ≤ 16)
include hn ht hk hf
omit hn ht hk hf in
theorem fewMasked (ρ : Row) (W : World ρ.n) : Few (Masked.signer ρ W) ρ.K := fun g a room x s => by
  cases x <;> simp only [Masked.step] <;> repeat' first
    | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _ | split
  all_goals first
    | exact Nat.zero_le _
    | exact give_le ((List.length_filterMap_le ..).trans (List.length_finRange (n := ρ.K)).le)
end Rime.BoundSessions.Whole
