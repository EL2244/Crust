import Aggregate.Circuit.Statement.Fidelity.BoolTop
import Aggregate.Unregistered.Statement.Fidelity.BoolDefs
import Aggregate.Unregistered.Statement.Fidelity.InnerDefs
/-! # The Boolean half of the inner verifier for unregistered keys

This module defines the Boolean half as one part of the circuit that runs the inner verifier for unregistered keys. It
takes the four links on `O1` and the sample of `O1`, and runs the half to the end of its closing rounds. It returns
the claim of group 0 for the opening and the claims on the tables of the signature circuit and of the block circuit.
These are the paragraphs on the Boolean half, the opening and the claims that leave in section 5 of specs/unregistered-keys.md. -/

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

/-- The builder fails unless `links` holds exactly four links, their slot points and that of the sample `S.bind` have `n`
coordinates, and the word point of the sample has 17. It runs `finish`, splits the point `x.pt` into pj (the first 17
coordinates) and ps (the rest), and returns first the claim on `O1` with column weights eq at pj[`lr0`..17], bit
weights eq at ps, row point `x.zo` || pj[0..`lr0`] and value `x.v`. It then returns two table claims that share `x.zc`
and `x.lam`: the signature circuit's at `ownPoint` pj 8 || 0 || ps with value `x.sig`, and the block circuit's at
`ownPoint` pj 7 || 0 || 1 || ps with value `x.block`. -/
def boolean (n lr0 : Nat) (S : Top.Session R) (links : List (Top.Link R))
    (count : Lc R) (eval : Nat → List (Lc R) → List (Lc R) → M R (Lc R)) : T R (Top.Any.Closed R) :=
  match links with
  | [a, b, c, d] => do
    lift (need (a.tau.length == n && b.tau.length == n && c.tau.length == n && d.tau.length == n &&
      S.bind.tau.length == n && S.bind.pJ.length == 17))
    let x ← finish O lb C n eval (ofTop a) (ofTop b) (ofTop c) (ofTop d) S.bind.tau S.bind.pJ S.bind.value count
    pure ⟨⟨.eq ((x.pt.take 17).drop lr0), .eq (x.pt.drop 17), x.zo ++ x.pt.take lr0, x.v⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 8 ++ [[]] ++ x.pt.drop 17, x.lam, x.sig⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 7 ++ [[], one O] ++ x.pt.drop 17, x.lam, x.block⟩⟩
  | _ => do
    lift (need false)
    pure ⟨⟨.eq [], .eq [], [], []⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩

end Aggregate.Iop.Fidelity.BoolHalf.Any
