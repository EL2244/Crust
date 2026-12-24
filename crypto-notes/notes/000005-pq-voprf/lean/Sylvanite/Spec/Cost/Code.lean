import Meta.Num
import Sylvanite.Spec.Cost.Machine
import Sylvanite.Spec.Leak.Prim
import Sylvanite.Spec.Code.HashInst
/-! Translated Rust as `Code`: its hash layer asks an oracle, and its steps are the events of its trace. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Cost
open Final Leak Impl Hash Prim

/-- The strings hashed, in order. -/
def asked (t : Trace) : List Bytes := t.filterMap fun | .hash m => some m | _ => none

/-- One step for each byte written, the call, and one step for each word of the answer. -/
def ask (written : ℕ) (m : Bytes) : Trace := ops written ++ .hash m :: ops 17

/-- The traces of the methods of `Hasher.oracle`, in the order of the fields. -/
def oracleTr :=
  (([.op] : Trace),
   fun (_ : Bytes) (d : Slice U8) => ops (d.val.length + 1),
   fun (_ : Bytes) (_ : U64) => ops 8,
   fun m : Bytes => ask 0 m,
   fun m : Bytes => ask 0 m,
   fun (_ : Bytes) (o : Slice U8) => ops (o.val.length + 1),
   fun (tag : U64) (a b : Slice U64) =>
     ask (8 * (1 + a.val.length + b.val.length)) (hashIn tag.bv (wordsV a.val ++ wordsV b.val)),
   fun (tag : Array U64 4#usize) (m : Slice (Array U64 4#usize)) => (List.range 4).flatMap fun l =>
     ask (8 * (1 + m.val.length)) (hashIn (tag.val[l]!).bv (laneV m.val l)),
   fun (tag : U64) (seed : Array U64 num(digestWords)#usize) (sid ctr : Array U64 4#usize) => (List.range 4).flatMap fun l =>
     ask num(digestBytes + 24) (streamIn tag.bv (digestV seed) (sid.val[l]!).bv (ctr.val[l]!).bv),
   ())

/-- The call `m` with trace `t`. -/
def Run.of {α : Type} (m : Result α) (t : Trace) : Run α := ⟨Option.ofResult m, t.length, Cost.asked t⟩

/-- A call under every oracle. -/
def code {α : Type} (m : (Bytes → Block) → Result α) (t : (Bytes → Block) → Trace) : Code α :=
  fun O => Run.of (m O) (t O)

end Sylvanite.Cost
