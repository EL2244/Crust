import NistP.Models.P521Adx.Defs
/-! # P-521 on the words of AArch64: what the table lookups of the comb deliver -/
namespace NistP.Models.P521A64
open NistP.Sched NistP.Link

/-- Argument: the scalar.  Results: the affine points that the table lookups name, all negated if `K = n - k`. -/
def PickSigned (digits : Nat) (looks : List Look) (a b : List P521.F) : Prop :=
  let K := makeOdd P521.n (a.getD 0 0).val
  ∀ e l, looks[e]? = some l →
    Rep.aff (if K.2 then -l.val (signBits digits K.1) [P521.G] else l.val (signBits digits K.1) [P521.G]) (b.getD (2 * e) 0) (b.getD (2 * e + 1) 0)

end NistP.Models.P521A64
