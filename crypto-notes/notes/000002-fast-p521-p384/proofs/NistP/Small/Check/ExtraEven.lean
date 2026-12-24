import NistP.Small.Check.ExtraClaim
import NistP.Small.Check.ExtraLiftApi
/-! # verify_even (not trusted: Small/Extra/Even.lean).  Inputs as for verify. -/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ : Type} (S : Sig α δ) (K : Consts) (gen : Nat × Nat)

/-- verify on a key that is not on the curve -/
def rejecting : RTree δ := if K.times || K.opens then located S K (status S 1) fun _ => .more else point S K false (status S 1) fun _ => .more

def verifyEven (n : Nat) : RTree δ :=
  scalars' S K n fun N _ u2 u1 => after N <|
    let byte (j : Nat) := if j = 0 then S.num 2 else S.call "items" (j - 1) [S.inp 5]
    lifting S K byte (fun j => if K.apart then byte j else S.call "items" j [f S "table" [S.num 2, S.inp 5]]) (verify S K n) fun b =>
      halfSize S K gen (load S K 3, load S K 4) (f S "load" (b.take K.size), f S "load" (b.drop K.size)) u1 u2 (rejecting S K) (status S 0) (verify S K n) (verify S K n)

end NistP.Small.Expect
