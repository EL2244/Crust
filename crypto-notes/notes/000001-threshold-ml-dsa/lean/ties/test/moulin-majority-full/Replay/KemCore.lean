import Replay.Sha3
/-! # ML-KEM-1024 (FIPS 203) on byte arrays

The numbers of algorithms are those of FIPS 203. A polynomial is an array of 256 numbers below q. All functions are
total. SampleNTT reads at most 64 blocks of SHAKE128, where about 3 serve, and fills with zeros if these do not serve. -/
namespace Replay.Kem
open Replay.Sha3

abbrev Poly := Array Nat
abbrev q : Nat := 3329
@[inline] def build (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn fun i : Fin n => f i.val
@[inline] def byteAt (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat

def bitRev7 (i : Nat) : Nat := (List.range 7).foldl (fun a k => 2 * a + i / 2 ^ k % 2) 0
def zetas : Array Nat := build 128 fun i => 17 ^ bitRev7 i % q
def gammas : Array Nat := build 128 fun i => 17 ^ (2 * bitRev7 i + 1) % q

/-- Algorithm 9. -/
def ntt (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut i := 1
  for layer in [0:7] do
    let len := 128 >>> layer
    for block in [0:128 / len] do
      let start := 2 * len * block
      let z := zetas[i]!
      i := i + 1
      for j in [start:start + len] do
        let t := z * f[j + len]! % q
        let a := f[j]!
        f := (f.set! (j + len) ((a + q - t) % q)).set! j ((a + t) % q)
  return f

/-- Algorithm 10. -/
def nttInv (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut i := 127
  for layer in [0:7] do
    let len := 2 <<< layer
    for block in [0:128 / len] do
      let start := 2 * len * block
      let z := zetas[i]!
      i := i - 1
      for j in [start:start + len] do
        let t := f[j]!
        let u := f[j + len]!
        f := (f.set! j ((t + u) % q)).set! (j + len) (z * (u + q - t) % q)
  return f.map fun x => x * 3303 % q

/-- Algorithms 11 and 12. -/
def mulNtt (f g : Poly) : Poly := build 256 fun k =>
  let i := k / 2
  let a0 := f[2 * i]!; let a1 := f[2 * i + 1]!; let b0 := g[2 * i]!; let b1 := g[2 * i + 1]!
  if k % 2 = 0 then (a0 * b0 + a1 * b1 % q * gammas[i]!) % q else (a0 * b1 + a1 * b0) % q
def add (f g : Poly) : Poly := build 256 fun i => (f[i]! + g[i]!) % q
def sub (f g : Poly) : Poly := build 256 fun i => (f[i]! + q - g[i]!) % q
def zero : Poly := build 256 fun _ => 0
def dot (a b : Array Poly) : Poly := (List.range 4).foldl (fun s j => add s (mulNtt a[j]! b[j]!)) zero

/-- Algorithm 5, appended to out. -/
def encode (d : Nat) (f : Poly) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  let mut held := 0
  let mut bits := 0
  for x in f do
    held := held + x <<< bits
    bits := bits + d
    for _ in [0:2] do
      if 8 ≤ bits then
        out := out.push (held % 256).toUInt8
        held := held / 256
        bits := bits - 8
  return out

/-- Algorithm 6 on the bytes from place at on, with no reduction. -/
def decode (d : Nat) (b : ByteArray) («at» : Nat) : Poly := let m := 2 ^ d; build 256 fun i =>
  let p := «at» + d * i / 8
  (byteAt b p + 256 * byteAt b (p + 1) + 65536 * byteAt b (p + 2)) >>> (d * i % 8) % m
def decode12 (b : ByteArray) («at» : Nat) : Poly := (decode 12 b «at»).map (· % q)
def compress (d : Nat) (f : Poly) : Poly := let m := 2 ^ d; f.map fun x => (x * (2 * m) + q) / (2 * q) % m
def decompress (d : Nat) (f : Poly) : Poly := let m := 2 ^ d; f.map fun y => (2 * q * y + m) / (2 * m)

/-- The values of one block of 168 bytes that Algorithm 7 keeps. -/
def keepBlock (b : ByteArray) (f : Poly) : Poly := Id.run do
  let mut f := f
  for k in [0:56] do
    let c1 := byteAt b (3 * k + 1)
    let d1 := byteAt b (3 * k) + 256 * (c1 % 16)
    let d2 := c1 / 16 + 16 * byteAt b (3 * k + 2)
    if d1 < q && f.size < 256 then f := f.push d1
    if d2 < q && f.size < 256 then f := f.push d2
  return f
def sampleFrom : Nat → St → Poly → Poly
  | 0, _, f => build 256 fun i => f[i]?.getD 0
  | k + 1, s, f => if f.size < 256 then sampleFrom k (permute s) (keepBlock (pushLanes s 21 0 .empty) f) else f
/-- Algorithm 7. -/
def sampleNtt (rho : ByteArray) (j i : Nat) : Poly :=
  sampleFrom 64 (absorbed 21 0x1F ((rho.push j.toUInt8).push i.toUInt8)) #[]
/-- Algorithm 8 at eta = 2, on PRF(s, n). -/
def sampleCbd (s : ByteArray) (n : Nat) : Poly :=
  let b := shake256 (s.push n.toUInt8) 128
  build 256 fun i =>
    let x := byteAt b (i / 2) >>> (4 * (i % 2))
    (x % 2 + x / 2 % 2 + q - x / 4 % 2 - x / 8 % 2) % q
def vector (f : Nat → Poly) : Array Poly := Array.ofFn fun i : Fin 4 => f i.val
def matrix (rho : ByteArray) : Array (Array Poly) := Array.ofFn fun i : Fin 4 => vector fun j => sampleNtt rho j i.val
def encodeAll (d : Nat) (v : Array Poly) (out : ByteArray) : ByteArray := v.foldl (fun o f => encode d f o) out

/-- Algorithm 13. It gives the encryption key and the decryption key. -/
def pkeGen (d : ByteArray) : ByteArray × ByteArray :=
  let g := sha3_512 (d.push 4)
  let rho := g.extract 0 32
  let sigma := g.extract 32 64
  let a := matrix rho
  let s := vector fun i => ntt (sampleCbd sigma i)
  let t := vector fun i => add (dot a[i]! s) (ntt (sampleCbd sigma (4 + i)))
  (encodeAll 12 t .empty ++ rho, encodeAll 12 s .empty)

/-- Algorithm 14. -/
def pkeEncrypt (ek m r : ByteArray) : ByteArray :=
  let t := vector fun i => decode12 ek (384 * i)
  let a := matrix (ek.extract 1536 1568)
  let y := vector fun i => ntt (sampleCbd r i)
  let u := vector fun i => add (nttInv (dot (vector fun j => a[j]![i]!) y)) (sampleCbd r (4 + i))
  let v := add (add (nttInv (dot t y)) (sampleCbd r 8)) (decompress 1 (decode 1 m 0))
  encode 5 (compress 5 v) (encodeAll 11 (u.map (compress 11)) .empty)

/-- Algorithm 15. -/
def pkeDecrypt (dk c : ByteArray) : ByteArray :=
  let u := vector fun i => ntt (decompress 11 (decode 11 c (352 * i)))
  let v := decompress 5 (decode 5 c 1408)
  let s := vector fun i => decode12 dk (384 * i)
  encode 1 (compress 1 (sub v (nttInv (dot s u)))) .empty

/-- Algorithm 16, on d and then z. -/
def keyGen (seed : ByteArray) : ByteArray × ByteArray :=
  let (ek, dk) := pkeGen (seed.extract 0 32)
  (ek, dk ++ ek ++ sha3_256 ek ++ seed.extract 32 64)

/-- Algorithm 17. It gives the ciphertext and the secret. -/
def encaps (ek m : ByteArray) : ByteArray × ByteArray :=
  let g := sha3_512 (m ++ sha3_256 ek)
  (pkeEncrypt ek m (g.extract 32 64), g.extract 0 32)

/-- Algorithm 18. -/
def decaps (dk c : ByteArray) : ByteArray :=
  let m := pkeDecrypt dk c
  let g := sha3_512 (m ++ dk.extract 3104 3136)
  if (pkeEncrypt (dk.extract 1536 3104) m (g.extract 32 64)).data = c.data then g.extract 0 32
  else shake256 (dk.extract 3136 3168 ++ c) 32

/-- The check of an encapsulation key (section 7.2). -/
def validKey (ek : ByteArray) : Bool :=
  ek.size == 1568 && (List.range 4).all fun i => (decode 12 ek (384 * i)).all (· < q)

/-- The crate's further test: no block of 48 bytes of t is zero. -/
def filled (ek : ByteArray) : Bool := (List.range 32).all fun k => (List.range 48).any fun i => byteAt ek (48 * k + i) != 0

end Replay.Kem
