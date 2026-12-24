import Replay
/-! ML-KEM-1024 has no translation. The program that KEM_CALL names, the example call of the crate kem-bytes, answers each call. -/
open Aeneas Aeneas.Std
namespace Replay

unsafe def askImpl (words : Array String) : ByteArray :=
  match unsafeIO (do IO.Process.run { cmd := (← IO.getEnv "KEM_CALL").getD "call", args := words }) with
  | .ok s => unhex s.trimAscii.toString
  | .error _ => .empty
@[implemented_by askImpl] opaque ask (words : Array String) : ByteArray
def kemKey (seed : Std.Array U8 64#usize) : Result (alloc.vec.Vec U8) := .ok (vec (ask #["key", hex (ofArray seed)]))
def kemValid (key : Slice U8) : Result Bool := .ok ((ask #["valid", hex (ofSlice key)]).size = 1)
def encapsulate (key : Slice U8) (coins : Std.Array U8 32#usize) :
    Result (Option (alloc.vec.Vec U8 × Std.Array U8 32#usize)) :=
  let a := ask #["encapsulate", hex (ofSlice key), hex (ofArray coins)]
  .ok (if a.size = 1600 then some (vec (a.extract 0 1568), array _ (a.extract 1568 1600)) else none)
def decapsulate (seed : Std.Array U8 64#usize) (c : ByteArray) : Option (Std.Array U8 32#usize) :=
  let a := ask #["decapsulate", hex (ofArray seed), hex c]
  if a.size = 32 then some (array _ a) else none

end Replay
