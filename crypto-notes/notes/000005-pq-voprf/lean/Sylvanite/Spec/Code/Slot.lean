import Sylvanite.Spec.Code.SlotLift
import Sylvanite.Spec.Math.Primes.Cat3
import Sylvanite.Gen.T.Slot
/-! The tables of slot.rs for `Params`: `Slots.WF`, which `Slots::new` establishes. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
open _root_.Sylvanite.Neg
variable {L : Usize}
/-- s holds the tables for P; Slots::new establishes it. -/
structure Slots.WF (s : slot.Slots L) (P : Params) : Prop where
  d_le : P.d ≤ 512
  l1_le : l1 P.t ≤ 2 ^ 14
  t_len : s.t.val.length = P.d
  t_eq : zpoly P.d s.t.val = P.t
  lo_len : s.lo.val.length = P.d
  lo : Fp.RepL P.p s.lo.val fun j => 2 ^ 87 * P.y0 ^ j
  hi_len : s.hi.val.length = P.d
  hi : Fp.RepL P.p s.hi.val fun j => 2 ^ 111 * P.y0 ^ j
  off : Fp.Rep P.p s.off (-∑ j ∈ range P.d, 2 ^ 47 * P.y0 ^ j)
  tq_len : s.tq.val.length = P.d
  tq : Fp.RepL P.p s.tq.val fun j => (seq P.t' j : ℤ) * 2 ^ 128 / 2 ^ (29 * L.val)
  ninv : (s.ninv.val * P.p + 1) % 2 ^ 128 = 0

end Sylvanite.Impl
