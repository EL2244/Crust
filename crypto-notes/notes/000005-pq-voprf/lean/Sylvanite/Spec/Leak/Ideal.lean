import Meta.Num
import Sylvanite.Spec.Leak.Prim
import Sylvanite.Spec.Hash
/-! The trace of a hash layer that asks an oracle: each call shows the lengths of its arguments. -/
open Aeneas Aeneas.Std

namespace Sylvanite.Leak
open Prim

/-- One step for each byte written, the length of the string hashed, one step for each word of
the answer. -/
def asks (written len : ℕ) : Trace := ops written ++ .see [len] :: ops 17

/-- The traces of the methods of `Hasher.oracle`, in the order of the fields. A state is the
string so far. -/
def idealTr :=
  (([.op] : Trace),
   fun (_ : List Byte) (d : Slice U8) => ops (d.val.length + 1),
   fun (_ : List Byte) (_ : U64) => ops 8,
   fun m : List Byte => asks 0 m.length,
   fun m : List Byte => asks 0 m.length,
   fun (_ : List Byte) (o : Slice U8) => ops (o.val.length + 1),
   fun (_ : U64) (a b : Slice U64) =>
     asks (8 * (1 + a.val.length + b.val.length)) (8 * (1 + a.val.length + b.val.length)),
   fun (_ : Array U64 4#usize) (m : Slice (Array U64 4#usize)) => (List.range 4).flatMap fun _ =>
     asks (8 * (1 + m.val.length)) (8 * (1 + m.val.length)),
   fun (_ : U64) (_ : Array U64 num(digestWords)#usize) (_ _ : Array U64 4#usize) => (List.range 4).flatMap fun _ =>
     asks num(digestBytes + 24) num(digestBytes + 24),
   ())

end Sylvanite.Leak
