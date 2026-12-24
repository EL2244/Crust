import Aeneas
/-! # == and != on triples -/
open Aeneas Aeneas.Std Result
/-- == on triples compares the parts in order, up to the first that differs. -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq {V U T : Type} (i : core.cmp.PartialEq V V) (j : core.cmp.PartialEq U U)
    (k : core.cmp.PartialEq T T) (x y : V × U × T) : Result Bool := do
  let a ← i.eq x.1 y.1
  if a then do
    let b ← j.eq x.2.1 y.2.1
    if b then k.eq x.2.2 y.2.2 else ok false
  else ok false
/-- != on triples compares the parts in order, up to the first that differs. -/
def TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne {V U T : Type} (i : core.cmp.PartialEq V V) (j : core.cmp.PartialEq U U)
    (k : core.cmp.PartialEq T T) (x y : V × U × T) : Result Bool := do
  let a ← i.ne x.1 y.1
  if a then ok true else do
    let b ← j.ne x.2.1 y.2.1
    if b then ok true else k.ne x.2.2 y.2.2
