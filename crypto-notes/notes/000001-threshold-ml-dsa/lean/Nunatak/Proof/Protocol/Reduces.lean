import Nunatak.Proof.Protocol.Top
import Nunatak.Proof.Protocol.Games
import Nunatak.Proof.Protocol.Couple.Nonce
import Nunatak.Proof.Protocol.Couple.Prepare
import Nunatak.Proof.Protocol.Couple.Step1
import Nunatak.Proof.Protocol.Couple.Step3
import Nunatak.Proof.Protocol.Couple.Step4
import Nunatak.Proof.Protocol.Couple.Step5
import Nunatak.Proof.Protocol.Couple.Ends
/-! # The reduction from the protocol to the online game

Every step of the ideal parties is coupled with the same step of the simulator over the online game; with the core
bound of Top this gives the core bound for every adversary program, and the games then give the reduction. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

/-- Every step couples, for the game's pieces of the key. -/
theorem stepCoupled (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
    (named : Party → ModPair) : StepCoupled (M := M) H E c a s (piecesOf s c named) named := by
  intro x u v h
  have hpn : ∀ p, p ≠ c.party → piecesOf s c named p = named p := fun p hp => update_of_ne hp _ _
  have hsum : ∑ p, piecesOf s c named p = (modq s.1, modq s.2) := sum_update_piece named c.party _
  cases x with
  | batch roles keys tags => exact coupled_batch H E c a s _ named hpn roles keys tags u v h
  | nonce b X => exact coupled_nonce H E c a s _ named b X u v h
  | prepare b k P eta keys tags => exact coupled_prepare H E c a s _ named hpn b k P eta keys tags u v h
  | step1 j msg => exact coupled_step1 H E c a s _ named j msg u v h
  | step2 j msg m => exact coupled_step2 H E c a s _ named hpn hsum j msg m u v h
  | step3 j m => exact coupled_step3 H E c a s _ named hpn hsum j m u v h
  | step4 j m => exact coupled_step4 H E c a s _ named hpn hsum j m u v h
  | step5 j m => exact coupled_step5 H E c a s _ named hpn hsum j m u v h
  | close j => exact coupled_close H E c a s _ named j u v h
  | skip j m => exact coupled_skip H E c a s _ named j m u v h
  | abandon p => exact coupled_abandon H E c a s _ named p u v h

omit [EarlyRule] in
/-- **The core bound.** -/
theorem coreBound : CoreBound := fun H E _ c a s named strong N p hp =>
  core_of H E c a s (named := named) strong N p hp (stepCoupled H E c a s named)

omit [EarlyRule] in
/-- **The reduction.** A forger of the protocol wins at most as often as the online forger that the simulator makes,
plus, for each signing request, the chance that a false value passes a tag. -/
theorem reduces : Reduces := reduces_of_core coreBound
end Nunatak.Protocol
