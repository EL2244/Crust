import Refine.MoulinMajorityFull.Proof.PackedProgReadyPairs
open MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority

theorem claimsAt_pairs {G : Setup} {t : MoulinMajority.Task G} (h : Ok t) :
    (∀ n ∈ Finset.Icc 4 10, ∀ x ∈ claimsAt t n, x.pairs ≠ []) ∧ ∀ x ∈ claimsAt t 11, x.pairs = [] :=
  claimsAt_pairs' h
end Refine.MoulinMajorityFull.Packed
