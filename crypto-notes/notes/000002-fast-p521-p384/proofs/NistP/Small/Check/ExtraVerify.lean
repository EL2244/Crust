import NistP.Small.Check.ExtraEven
/-! # The further functions of fastp.h that verify (not trusted: Small/Extra/Verifying.lean) -/
namespace NistP.Small.Extra
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {α δ : Type} (S : Sig α δ) (K : Consts) (gen : Nat × Nat)

/-- 11 verify_multiples (c of them), 12 verify_even, 13 check_claim; n bytes of the digest are read. -/
def verifying (a n c : Nat) : RTree δ := match a with | 11 => verifyMultiples S K c n | 12 => verifyEven S K gen n | _ => checkClaim S K gen

end NistP.Small.Extra
