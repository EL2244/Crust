import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.KeyLists.Form
import Aggregate.Outer.Proof.PinnedReading.Ctl
import Aggregate.Outer.Proof.Verifier.Wit
/-! # A toy choice of the fixed functions

This module defines `toy`, a simple choice of the fixed functions of the forms `each` and `wide`, and the matrices `unmet` that it gives to systems with several
shards. The model `toy` of Outer/Proof/Scheme/Wit.lean takes its naming of elements by limbs. The module proves no claim. -/

open Compressed (DB)
open Aggregate.Iop.Oracle (Prog Reg mass)
open Classical Finset Aggregate.Iop.Chains Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.Decode

namespace Aggregate.Iop.KeyLists

open Aggregate.Iop.CoreWit

variable {Nw : ℕ}

variable {b : Cls}

/-- These matrices hold 1 in column `first ly` and 0 elsewhere, in every table, matrix and row. Item 4 of the constraint
system places word 0 of the statement in that column. So item 3 fails at row 0 and no witness exists, if that word is
1 and the column lies below 2^mu. -/
noncomputable def unmet (ly : Layout) (_ : ℕ) (_ : Fin 4) (_ y : ℕ) : Fields.E4 :=
  if y = first ly then 1 else 0

/-- In this toy choice `gen` returns a public key of 1,952 zero bytes, `sign` always returns the empty string, `rows`
always holds, `ext` returns `none`, and `eA`, `root`, `dig`, `key`, `clear` and `digit` are zero. A system `b` takes
the matrices `stack` of its layout if `blankWide.shape b` has `lc = ln` (one shard), and `unmet` otherwise. For every
inner proof, `bm` places bitmap word `i` at the physical address of statement word 36 + 4 `nv b` + `i`. -/
noncomputable def toy (Nw : ℕ) : Fixed Nw where
  gen _ := (List.replicate 1952 0, [])
  sign _ _ _ := some []
  eA _ _ _ := 0
  absent := []
  root _ _ _ := 0
  dig _ _ := 0
  key _ := 0
  Ms b := if (blankWide.shape b).lc = (blankWide.shape b).ln then stack (pinOf b).ly
    else unmet (pinOf b).ly
  e := lowFirst2
  e4 := lowFirst4
  low2 := lowFirst_limbs.1
  low4 := lowFirst_limbs.2
  rows _ _ := True
  clear _ _ _ _ := 0
  digit _ _ _ := 0
  bm b _ i := (pinOf b).ly.phys (first (pinOf b).ly + (36 + 4 * nv b + i))
  ext _ _ _ _ := none

end Aggregate.Iop.KeyLists
