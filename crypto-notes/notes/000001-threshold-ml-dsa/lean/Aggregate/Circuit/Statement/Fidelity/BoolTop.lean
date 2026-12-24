import Aggregate.Circuit.Statement.Fidelity.BoolHalf
import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
/-! # The Boolean half of the inner verifier

This module runs the Boolean half of the inner verifier, section 8 of specs/aggregate-inner-proof.md, as one part of
that verifier. It produces the claim on the slot oracle O1, which the opening of section 9 settles. It also produces
the claim on tables 8 and 9 and, when `finish` yields a message value, the claim on the message table, both among the
claims that leave in section 10. The definitions here add no constraint rows beyond those of `finish`. -/

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

/-- Converts a link claim from the top-level form `Top.Link` to the form `Link` used by the Boolean half. It copies the
slot point `tau`, the `base`, the count of word coordinates `logLen` and the `value` unchanged. -/
def ofTop (l : Top.Link R) : Link R := ⟨l.tau, l.base, l.logLen, l.value⟩

/-- Runs the Boolean half (section 8 of specs/aggregate-inner-proof.md) through `finish` on two links, their weights
`eval 0` and `eval 1`, the sample `S.bind` and `count`, and passes `S.pub` only when `each` is false. It fails through
`need` unless `links` holds exactly two links, their slot points and `S.bind.tau` have `n` coordinates, and
`S.bind.pJ` has 13. It returns the claim on the slot oracle (column weights eq on coordinates `lr0` to 12 of `c.pt`,
bit weights eq on those from 13 on, row point `c.zo ++ c.pt.take lr0`, value `c.v`), the claim on tables 8 and 9
(`c.zc`, `c.pt`, `c.lam`, `c.value`), and a claim on the message table at (`c.zo`, `c.zc`) exactly when `c.mv` holds a
value. -/
def boolean (n lr0 : Nat) (each : Bool) (S : Top.Session R) (links : List (Top.Link R))
    (count : Lc R) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) : T R (Top.Closed R) :=
  match links with
  | [a, b] => do
    lift (need (a.tau.length == n && b.tau.length == n && S.bind.tau.length == n &&
      S.bind.pJ.length == 13))
    let c ← finish O lb C n (eval 0) (eval 1) (ofTop a) (ofTop b) S.bind.tau S.bind.pJ S.bind.value
      count (if each then none else some S.pub)
    pure ⟨⟨.eq ((c.pt.take 13).drop lr0), .eq (c.pt.drop 13), c.zo ++ c.pt.take lr0, c.v⟩,
      ⟨c.zc, c.pt, c.lam, c.value⟩, c.mv.map fun v => ⟨c.zo, c.zc, v⟩⟩
  | _ => do
    lift (need false)
    pure ⟨⟨.eq [], .eq [], [], []⟩, ⟨[], [], [], []⟩, none⟩

end Aggregate.Iop.Fidelity.BoolHalf
