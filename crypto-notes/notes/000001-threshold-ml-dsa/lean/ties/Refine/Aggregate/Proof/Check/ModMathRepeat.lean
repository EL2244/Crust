import Refine.Aggregate.Proof.Check.MathRepeat

open Aggregate.Iop

namespace Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Math.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)

theorem _root_.Refine.Aggregate.refuses_iff {l : Lst} (hw : ∀ x ∈ l, x.2 ≠ 0) (hk : ∀ x ∈ l, x.1.length = 1952) :
    Refuses l ↔ l = [] ∨ 16128 < l.length ∨ ¬ ((l.map Prod.fst).map tr).Nodup ∨
      2 ^ 64 ≤ (l.map Prod.snd).sum ∨ ¬ (((l.map Prod.fst).map tr).map addrWord).Nodup := by
  have e := _root_.Refine.Aggregate.Math.Check.refuses_iff hw hk
  have f : 16320 < l.length → 16128 < l.length := fun h => by omega
  rw [Refuses, e]
  tauto

end Aggregate.Reader.Mod
