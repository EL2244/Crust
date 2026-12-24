import NistP.Small.Aeneas.Extra.Claim
import NistP.Small.Aeneas.Extra.Multiples
/-! # verify_multiples, verify_even and check_claim -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std fastp

/-- STATUS: the three calls answer as HalfApi says. -/
theorem verifies {C : Curve} {K : Kit C} {L : Usize} {e : curve.public.Extra L} (H : Halving K e) (N : Counting K L) : Verifies (C := C) e :=
  ⟨verify_multiples_spec H, verify_even_spec H N, check_claim_spec H N⟩

end NistP.Small.Aeneas
