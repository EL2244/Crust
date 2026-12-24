import Graupel.LockHides.Proof.Top
import Graupel.LockHides.Proof.Steps
import Graupel.LockHides.Proof.Standard
import Graupel.LockHides.Proof.Capped
import Graupel.LockHides.Proof.Pick
import Graupel.LockHides.Witness.More
/-! # The top theorems on the lock

The claims on hiding hold in abstract games that take four facts about the protocol as given; `Graupel.Statement.LockHides`
lists them. The ties to Graupel's own choice and to the capped problem are stated in `Graupel.Statement.LockTies`. -/
namespace Graupel.Lock

theorem lock_hides : Hides := counted
theorem lock_hides_quantum : HidesQuantum := quantum
theorem lock_hides_within : HidesWithin := bound
theorem lock_forwards : Forwards := host
theorem lock_cost : Cost := cost
theorem lock_support : Support := support
theorem lock_steps : Steps := steps
theorem lock_order : Forced := forced
theorem lock_is_mlwe : IsMlwe := isMlwe
theorem lock_error_is_gaussian : ErrorIsGaussian := errorIsGaussian
theorem lock_witnesses : Witness.All := Witness.all
theorem lock_pick_fits : PickFits := pick_fits
theorem lock_pick_reduction : IsReduction := pick_reduction
theorem lock_point_mass_fails : PointMassFails := point_mass_fails
theorem lock_capped : Capped := capped_problem
theorem lock_at_lockLwe : AtLockLwe := at_lockLwe
theorem lock_memory : Sizes := lock_sizes
theorem lock_ratio_per_value : RatioPerValue := ratio_per_value

end Graupel.Lock
