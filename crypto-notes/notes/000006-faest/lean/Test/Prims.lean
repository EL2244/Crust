import Faest.Spec.Instances
import Standards.Fips202.Fast
/-! Fast primitives for testing only: SHAKE on bytes and table-based AES. -/
namespace Test
open Faest

/-- The permutation of note 000014, on an array of lanes. -/
def keccakF (s : Array UInt64) : Array UInt64 :=
  let t := Standards.Fips202.Fast.permute 24 (.of fun x y => s[x + 5 * y]!)
  Array.ofFn fun i : Fin 25 => t.lane i (i / 5)

def shake (rate : Nat) (m : ByteArray) (outLen : Nat) : ByteArray := Id.run do
  let padLen := rate - m.size % rate
  let mut p := m
  for i in [0:padLen] do
    p := p.push ((if i = 0 then 0x1f else 0) ||| (if i = padLen - 1 then 0x80 else 0))
  let mut s : Array UInt64 := Array.replicate 25 0
  for b in [0:p.size / rate] do
    for i in [0:rate / 8] do
      let mut w : UInt64 := 0
      for j in [0:8] do w := w ||| ((p[b*rate + 8*i + j]!).toUInt64 <<< (8*j).toUInt64)
      s := s.set! i (s[i]! ^^^ w)
    s := keccakF s
  let mut out := ByteArray.empty
  while out.size < outLen do
    for i in [0:rate] do
      out := out.push ((s[i/8]! >>> (8*(i%8)).toUInt64).toUInt8)
    s := keccakF s
  return out.extract 0 outLen

def natOfBytes (b : ByteArray) : Nat := Id.run do
  let mut r := 0
  let n := b.size
  let mut i := n
  -- process from the top, 7 bytes at a time
  while i > 0 do
    let c := min 7 i
    let mut w : UInt64 := 0
    for j in [0:c] do w := (w <<< 8) ||| (b[i-1-j]!).toUInt64
    r := (r <<< (8*c)) ||| w.toNat
    i := i - c
  return r

def bytesOfNat (x n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x := x
  while out.size < n do
    let w := (x % 2^56).toUInt64
    x := x >>> 56
    for j in [0:7] do
      if out.size < n then out := out.push (w >>> (8*j).toUInt64).toUInt8
  return out

def packBits (l : List Bool) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut cur : UInt8 := 0
  let mut k : UInt8 := 0
  for b in l do
    if b then cur := cur ||| (1 <<< k)
    k := k + 1
    if k == 8 then
      out := out.push cur; cur := 0; k := 0
  return if k == 0 then out else panic! "input is not a whole number of bytes"

def unpackBits (b : ByteArray) : List Bool :=
  b.toList.flatMap fun x => (List.range 8).map fun i => (x >>> i.toUInt8) &&& 1 == 1

def sboxTab : ByteArray := ⟨(List.range 256).toArray.map fun i => (sbox (byte i)).val.toNat.toUInt8⟩
@[inline] def xt (a : UInt8) : UInt8 := (a <<< 1) ^^^ (if a &&& 0x80 != 0 then 0x1b else 0)

def fastKS (key : ByteArray) : ByteArray := Id.run do
  let nk := key.size / 4
  let mut k := key
  let mut rcon : UInt8 := 1
  for i in [nk:4*(nk+7)] do
    let mut a := k[4*i-4]!; let mut b := k[4*i-3]!; let mut c := k[4*i-2]!; let mut d := k[4*i-1]!
    if i % nk == 0 then
      let t := a
      a := sboxTab[b.toNat]! ^^^ rcon; b := sboxTab[c.toNat]!; c := sboxTab[d.toNat]!; d := sboxTab[t.toNat]!
      rcon := xt rcon
    else if nk > 6 && i % nk == 4 then
      a := sboxTab[a.toNat]!; b := sboxTab[b.toNat]!; c := sboxTab[c.toNat]!; d := sboxTab[d.toNat]!
    let o := 4*(i-nk)
    k := (((k.push (k[o]! ^^^ a)).push (k[o+1]! ^^^ b)).push (k[o+2]! ^^^ c)).push (k[o+3]! ^^^ d)
  return k

def fastEnc (ks : ByteArray) (x : ByteArray) : ByteArray := Id.run do
  let R := ks.size / 16 - 1
  let mut s := x
  for i in [0:16] do s := s.set! i (s[i]! ^^^ ks[i]!)
  let mut t := s
  for r in [1:R+1] do
    for i in [0:16] do t := t.set! i sboxTab[(s[4*((i/4 + i%4)%4) + i%4]!).toNat]!
    if r < R then
      for c in [0:4] do
        let a0 := t[4*c]!; let a1 := t[4*c+1]!; let a2 := t[4*c+2]!; let a3 := t[4*c+3]!
        let u := a0 ^^^ a1 ^^^ a2 ^^^ a3
        s := s.set! (4*c) (a0 ^^^ u ^^^ xt (a0 ^^^ a1) ^^^ ks[16*r+4*c]!)
        s := s.set! (4*c+1) (a1 ^^^ u ^^^ xt (a1 ^^^ a2) ^^^ ks[16*r+4*c+1]!)
        s := s.set! (4*c+2) (a2 ^^^ u ^^^ xt (a2 ^^^ a3) ^^^ ks[16*r+4*c+2]!)
        s := s.set! (4*c+3) (a3 ^^^ u ^^^ xt (a3 ^^^ a0) ^^^ ks[16*r+4*c+3]!)
    else
      for i in [0:16] do s := s.set! i (t[i]! ^^^ ks[16*r+i]!)
  return s

def fastAES (lam : Nat) (k : BitVec lam) (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (natOfBytes (fastEnc (fastKS (bytesOfNat k.toNat (lam/8))) (bytesOfNat x.toNat 16)))

def tagByte : Tag → UInt8
  | .H0 => 0 | .H1 => 1 | .H20 => 8 | .H21 => 9 | .H22 => 10 | .H23 => 11 | .H3 => 3 | .H4 => 4 | .H5 => 5
  | .H7 => 7 | .Hlbl => 12

def shakeRO (lam m : Nat) (q : Query) : BitVec m :=
  BitVec.ofNat m (natOfBytes (shake (if lam = 128 then 168 else 136) ((packBits q.inp).push (tagByte q.tag)) (m/8)))

/-- Run a coin-free oracle program. -/
partial def runProg {m : Nat} {α : Type} [Inhabited α] (H : Query → BitVec m) : Prog (RO m) α → α
  | .pure a => a
  | .unif _ _ => panic! "coin"
  | .query q k => runProg H (k (H q))

end Test
