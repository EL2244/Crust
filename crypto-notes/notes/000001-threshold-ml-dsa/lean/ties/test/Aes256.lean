import Replay
/-! AES-256 for runs of translated code, on columns of four bytes with the first row in the low byte. -/
open Aeneas Aeneas.Std Replay

namespace Aes
def double (x : UInt8) : UInt8 := (x <<< 1) ^^^ (if x >>> 7 = 1 then 0x1b else 0)
def box : ByteArray := Id.run do
  let mut t := ByteArray.mk (.replicate 256 0x63)
  let mut p : UInt8 := 1
  let mut q : UInt8 := 1
  for _ in [0:255] do
    p := p ^^^ double p
    q := q ^^^ (q <<< 1)
    q := q ^^^ (q <<< 2)
    q := q ^^^ (q <<< 4)
    if q >>> 7 = 1 then q := q ^^^ 0x09
    let turn (k : UInt8) := (q <<< k) ||| (q >>> (8 - k))
    t := t.set! p.toNat (q ^^^ turn 1 ^^^ turn 2 ^^^ turn 3 ^^^ turn 4 ^^^ 0x63)
  return t
def mixed : Array UInt32 := .ofFn (n := 256) fun i =>
  let s := box[i.val]!
  (double s).toUInt32 ||| s.toUInt32 <<< 8 ||| s.toUInt32 <<< 16 ||| (double s ^^^ s).toUInt32 <<< 24
@[inline] def turn (x k : UInt32) : UInt32 := (x <<< k) ||| (x >>> (32 - k))
@[inline] def row (x k : UInt32) : Nat := ((x >>> k) &&& 255).toNat
@[inline] def sub (a b c d : UInt32) : UInt32 :=
  box[row a 0]!.toUInt32 ||| box[row b 8]!.toUInt32 <<< 8 ||| box[row c 16]!.toUInt32 <<< 16 ||| box[row d 24]!.toUInt32 <<< 24
@[inline] def mix (a b c d : UInt32) : UInt32 :=
  mixed[row a 0]! ^^^ turn mixed[row b 8]! 8 ^^^ turn mixed[row c 16]! 16 ^^^ turn mixed[row d 24]! 24
def column (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| b[i + 1]!.toUInt32 <<< 8 ||| b[i + 2]!.toUInt32 <<< 16 ||| b[i + 3]!.toUInt32 <<< 24
def schedule (key : ByteArray) : Array UInt32 := Id.run do
  let mut w := Array.ofFn (n := 8) fun i => column key (4 * i.val)
  let mut r : UInt8 := 1
  for i in [8:60] do
    let mut x := w[i - 1]!
    if i % 8 = 0 then
      x := turn x 24
      x := sub x x x x ^^^ r.toUInt32
      r := double r
    else if i % 8 = 4 then x := sub x x x x
    w := w.push (w[i - 8]! ^^^ x)
  return w
/-- Appends the encryption of one block. -/
def encrypt (w : Array UInt32) (a b c d : UInt32) (out : Array U8) : Array U8 := Id.run do
  let mut (a, b, c, d) := (a ^^^ w[0]!, b ^^^ w[1]!, c ^^^ w[2]!, d ^^^ w[3]!)
  for r in [1:14] do
    (a, b, c, d) := (mix a b c d ^^^ w[4 * r]!, mix b c d a ^^^ w[4 * r + 1]!, mix c d a b ^^^ w[4 * r + 2]!, mix d a b c ^^^ w[4 * r + 3]!)
  let mut out := out
  for x in [sub a b c d ^^^ w[56]!, sub b c d a ^^^ w[57]!, sub c d a b ^^^ w[58]!, sub d a b c ^^^ w[59]!] do
    for k in [0, 8, 16, 24] do out := out.push (byte (x >>> k).toUInt8)
  return out
def blocks (key : List U8) (input : Slice (Std.Array U8 16#usize)) : Slice (Std.Array U8 16#usize) :=
  let w := schedule (bytes key)
  sliceOf (input.val.map fun x =>
    let b := ofArray x
    array _ (bytes (encrypt w (column b 0) (column b 4) (column b 8) (column b 12) #[]).toList))
/-- Counter mode, 64 blocks at a time. -/
def pour {S : Type} (take : S → Usize → Slice U8 → Result S) (key : List U8) (first count : Nat) (sink : S) : Except String S := do
  let w := schedule (bytes key)
  let mut sink := sink
  for i in [0:(count + 63) / 64] do
    let mut out := Array.mkEmpty 1024
    for j in [64 * i:min count (64 * i + 64)] do
      let n := (first + j).toUInt64
      out := encrypt w n.toUInt32 (n >>> 32).toUInt32 0 0 out
    sink ← run (take sink (usize (64 * i)) (sliceOf out.toList))
  return sink
end Aes
