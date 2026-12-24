import Nunatak.Band.Proof.Protocol.CouplePrepare
import Nunatak.Band.Proof.Protocol.CoupleStep3
import Nunatak.Band.Proof.Protocol.CoupleStep4
import Nunatak.Band.Proof.Protocol.CoupleStep5
import Nunatak.Band.Proof.Protocol.CoupleRequest
/-! # The protocol reduces to the online game

Every step of the lazy parties is coupled with the same step of the simulator above the online game, with equal answers
and the invariant kept. With the bounds on a passing false opening and on meeting a hidden string, this gives the
reduction. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Corruption ModPair)

variable {M : Mac}

/-- **Every step is coupled.** -/
theorem stepCouples (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (hs : s ∈ Stock.key.support) (named : Party → ModPair) : StepCouples (M := M) H E c a s named := by
  intro x u v hi
  rcases x with y | x
  · exact y.elim
  cases x with
  | offsets y => exact couple_offsets H E c a s named _ _ y u v hi
  | prepare roles X u' own keys tags => exact couple_prepare H E c a s named roles X u' own keys tags u v hi
  | step1 j i msg => exact couple_step1 H E c a s named j i msg u v hi
  | step2 j i m => exact couple_step2 H E c a s named j i m u v hi
  | step3 j i m => exact couple_step3 H E c a s hs named j i m u v hi
  | step4 j i m => exact couple_step4 H E c a s hs named j i m u v hi
  | step5 j m => exact couple_step5 H E c a s hs named j m u v hi
  | request r => exact couple_request H E c a s named r u v hi

/-- **The protocol reduces to the online game**, in the ordinary and in the strong form, whichever party is corrupt. -/
theorem reduces : Reduces := reduces_of_steps fun H E M c a s hs named => stepCouples (M := M) H E c a s hs named
end Nunatak.Band.Protocol
