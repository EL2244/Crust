/-! # Keccak and ML-KEM-1024 on machine words, for runs of translated code
These functions answer the calls that leave the translated crates. Nothing is proved of them: a run compares its bytes with
the vectors that the Rust code wrote. -/
namespace Native

structure State where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)
  deriving Inhabited
@[inline] def rot (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))
def constants : Array UInt64 := #[0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def rounds (n r : Nat) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64) : State :=
  match n with
  | 0 => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
  | n + 1 =>
  let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
  let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
  let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
  let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
  let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
  let d0 := c4 ^^^ rot c1 1
  let d1 := c0 ^^^ rot c2 1
  let d2 := c1 ^^^ rot c3 1
  let d3 := c2 ^^^ rot c4 1
  let d4 := c3 ^^^ rot c0 1
  let b0 := a0 ^^^ d0
  let b10 := rot (a1 ^^^ d1) 1
  let b20 := rot (a2 ^^^ d2) 62
  let b5 := rot (a3 ^^^ d3) 28
  let b15 := rot (a4 ^^^ d4) 27
  let b16 := rot (a5 ^^^ d0) 36
  let b1 := rot (a6 ^^^ d1) 44
  let b11 := rot (a7 ^^^ d2) 6
  let b21 := rot (a8 ^^^ d3) 55
  let b6 := rot (a9 ^^^ d4) 20
  let b7 := rot (a10 ^^^ d0) 3
  let b17 := rot (a11 ^^^ d1) 10
  let b2 := rot (a12 ^^^ d2) 43
  let b12 := rot (a13 ^^^ d3) 25
  let b22 := rot (a14 ^^^ d4) 39
  let b23 := rot (a15 ^^^ d0) 41
  let b8 := rot (a16 ^^^ d1) 45
  let b18 := rot (a17 ^^^ d2) 15
  let b3 := rot (a18 ^^^ d3) 21
  let b13 := rot (a19 ^^^ d4) 8
  let b14 := rot (a20 ^^^ d0) 18
  let b24 := rot (a21 ^^^ d1) 2
  let b9 := rot (a22 ^^^ d2) 61
  let b19 := rot (a23 ^^^ d3) 56
  let b4 := rot (a24 ^^^ d4) 14
  rounds n (r + 1)
    (b0 ^^^ (~~~b1 &&& b2) ^^^ constants[r]!)
    (b1 ^^^ (~~~b2 &&& b3))
    (b2 ^^^ (~~~b3 &&& b4))
    (b3 ^^^ (~~~b4 &&& b0))
    (b4 ^^^ (~~~b0 &&& b1))
    (b5 ^^^ (~~~b6 &&& b7))
    (b6 ^^^ (~~~b7 &&& b8))
    (b7 ^^^ (~~~b8 &&& b9))
    (b8 ^^^ (~~~b9 &&& b5))
    (b9 ^^^ (~~~b5 &&& b6))
    (b10 ^^^ (~~~b11 &&& b12))
    (b11 ^^^ (~~~b12 &&& b13))
    (b12 ^^^ (~~~b13 &&& b14))
    (b13 ^^^ (~~~b14 &&& b10))
    (b14 ^^^ (~~~b10 &&& b11))
    (b15 ^^^ (~~~b16 &&& b17))
    (b16 ^^^ (~~~b17 &&& b18))
    (b17 ^^^ (~~~b18 &&& b19))
    (b18 ^^^ (~~~b19 &&& b15))
    (b19 ^^^ (~~~b15 &&& b16))
    (b20 ^^^ (~~~b21 &&& b22))
    (b21 ^^^ (~~~b22 &&& b23))
    (b22 ^^^ (~~~b23 &&& b24))
    (b23 ^^^ (~~~b24 &&& b20))
    (b24 ^^^ (~~~b20 &&& b21))
def State.permute (s : State) : State := rounds 24 0 s.a0 s.a1 s.a2 s.a3 s.a4 s.a5 s.a6 s.a7 s.a8 s.a9 s.a10 s.a11 s.a12 s.a13 s.a14 s.a15 s.a16 s.a17 s.a18 s.a19 s.a20 s.a21 s.a22 s.a23 s.a24
/-- The word of the bytes from place i on, lowest first, with zeros past the place top. -/
@[inline] def word (y : ByteArray) (i top : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for k in [0:8] do
    if i + k < top then w := w ||| ((y.get! (i + k)).toUInt64 <<< (8 * k).toUInt64)
  return w
/-- Takes in the bytes from place i to the place top, at most one block. -/
def State.xor (s : State) (y : ByteArray) (i top : Nat) : State :=
  { s with a0 := s.a0 ^^^ word y (i + 0) top, a1 := s.a1 ^^^ word y (i + 8) top, a2 := s.a2 ^^^ word y (i + 16) top, a3 := s.a3 ^^^ word y (i + 24) top, a4 := s.a4 ^^^ word y (i + 32) top, a5 := s.a5 ^^^ word y (i + 40) top, a6 := s.a6 ^^^ word y (i + 48) top, a7 := s.a7 ^^^ word y (i + 56) top, a8 := s.a8 ^^^ word y (i + 64) top, a9 := s.a9 ^^^ word y (i + 72) top, a10 := s.a10 ^^^ word y (i + 80) top, a11 := s.a11 ^^^ word y (i + 88) top, a12 := s.a12 ^^^ word y (i + 96) top, a13 := s.a13 ^^^ word y (i + 104) top, a14 := s.a14 ^^^ word y (i + 112) top, a15 := s.a15 ^^^ word y (i + 120) top, a16 := s.a16 ^^^ word y (i + 128) top, a17 := s.a17 ^^^ word y (i + 136) top, a18 := s.a18 ^^^ word y (i + 144) top, a19 := s.a19 ^^^ word y (i + 152) top, a20 := s.a20 ^^^ word y (i + 160) top }
def State.word (s : State) : Nat → UInt64
  | 0 => s.a0 | 1 => s.a1 | 2 => s.a2 | 3 => s.a3 | 4 => s.a4 | 5 => s.a5 | 6 => s.a6 | 7 => s.a7 | 8 => s.a8 | 9 => s.a9 | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14 | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19 | 20 => s.a20 | _ => 0
@[inline] def putWord (out : ByteArray) (w : UInt64) : ByteArray :=
  ((((((((out.push (w >>> 0).toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8)
/-- The state before the first permutation of the output. -/
def absorb (rate : Nat) (domain : UInt8) (y : ByteArray) : State := Id.run do
  let mut s : State := default
  let whole := y.size / rate
  for b in [0:whole] do s := (s.xor y (rate * b) (rate * (b + 1))).permute
  let mut last := (y.extract (rate * whole) y.size).push domain
  for _ in [last.size:rate] do last := last.push 0
  last := last.set! (rate - 1) (last.get! (rate - 1) ||| 0x80)
  return s.xor last 0 rate
def State.block (s : State) (rate : Nat) (out : ByteArray) : ByteArray := Id.run do
  let mut out := out
  for i in [0:rate / 8] do out := putWord out (s.word i)
  return out
def squeeze (rate : Nat) (s : State) (n : Nat) : ByteArray := Id.run do
  let mut s := s
  let mut out := ByteArray.emptyWithCapacity (n + rate)
  for _ in [0:(n + rate - 1) / rate] do
    s := s.permute
    out := s.block rate out
  return out.extract 0 n
def sha3_256 (y : ByteArray) : ByteArray := squeeze 136 (absorb 136 6 y) 32
def sha3_512 (y : ByteArray) : ByteArray := squeeze 72 (absorb 72 6 y) 64
def shake128 (y : ByteArray) (n : Nat) : ByteArray := squeeze 168 (absorb 168 0x1f y) n
def shake256 (y : ByteArray) (n : Nat) : ByteArray := squeeze 136 (absorb 136 0x1f y) n
def leftEncode (x : Nat) : ByteArray :=
  let n := x.log2 / 8 + 1
  ⟨((List.range n).reverse.map fun i => (x / 256 ^ i % 256).toUInt8).toArray.insertIdx 0 n.toUInt8⟩
def encodeString (y : ByteArray) : ByteArray := leftEncode (8 * y.size) ++ y
def bytepad (strings : List ByteArray) : ByteArray := Id.run do
  let mut out := strings.foldl (fun a s => a ++ encodeString s) (leftEncode 136)
  for _ in [0:(136 - out.size % 136) % 136] do out := out.push 0
  return out
def cshake (label input : ByteArray) : State := absorb 136 4 (bytepad [.empty, label] ++ input)
def kmac (key label input : ByteArray) : State :=
  absorb 136 4 (bytepad ["KMAC".toUTF8, label] ++ bytepad [key] ++ input ++ ⟨#[0, 1]⟩)
/-- Four states, and the number of words that were read of their blocks. -/
structure Four where (a b c d : State) (place : Nat)
/-- The next n words of each state, side by side. -/
def Four.words (f : Four) (n : Nat) : Four × Array UInt64 := Id.run do
  let mut f := f
  let mut got : Array UInt64 := .emptyWithCapacity (4 * n)
  for _ in [0:n] do
    if f.place = 17 then f := ⟨f.a.permute, f.b.permute, f.c.permute, f.d.permute, 0⟩
    got := (((got.push (f.a.word f.place)).push (f.b.word f.place)).push (f.c.word f.place)).push (f.d.word f.place)
    f := { f with place := f.place + 1 }
  return (f, got)
/-- The blocks of 136 bytes with the numbers l, l + 4 and so on. -/
def laneInput (y : ByteArray) (rounds l : Nat) : ByteArray := Id.run do
  let mut x := ByteArray.emptyWithCapacity (136 * rounds)
  for r in [0:rounds] do x := y.copySlice (136 * (4 * r + l)) x x.size 136
  return x
def hex (y : ByteArray) : String := y.foldl (fun s b => (s.push (Nat.digitChar (b.toNat / 16))).push (Nat.digitChar (b.toNat % 16))) ""

/-! ## ML-KEM-1024 of FIPS 203 -/
namespace Kem
abbrev Poly := Array Nat
def q : Nat := 3329
def rev7 (i : Nat) : Nat := (List.range 7).foldl (fun a k => 2 * a + i / 2 ^ k % 2) 0
def zetas : Array Nat := (Array.range 128).map fun i => 17 ^ rev7 i % q
def ntt (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut k := 1
  for l in [0:7] do
    let len := 128 / 2 ^ l
    for b in [0:128 / len] do
      let z := zetas[k]!
      k := k + 1
      for j in [2 * len * b:2 * len * b + len] do
        let t := z * f[j + len]! % q
        f := (f.set! (j + len) ((f[j]! + q - t) % q)).set! j ((f[j]! + t) % q)
  return f
def intt (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut k := 127
  for l in [0:7] do
    let len := 2 * 2 ^ l
    for b in [0:128 / len] do
      let z := zetas[k]!
      k := k - 1
      for j in [2 * len * b:2 * len * b + len] do
        let t := f[j]!
        let u := f[j + len]!
        f := (f.set! j ((t + u) % q)).set! (j + len) (z * (u + q - t) % q)
  return f.map (· * 3303 % q)
def add (f g : Poly) : Poly := f.zipWith (fun a b => (a + b) % q) g
def mul (f g : Poly) : Poly := Id.run do
  let mut h := Array.emptyWithCapacity 256
  for i in [0:128] do
    let γ := 17 ^ (2 * rev7 i + 1) % q
    h := (h.push ((f[2 * i]! * g[2 * i]! + f[2 * i + 1]! * g[2 * i + 1]! % q * γ) % q)).push
      ((f[2 * i]! * g[2 * i + 1]! + f[2 * i + 1]! * g[2 * i]!) % q)
  return h
def zero : Poly := Array.replicate 256 0
def dot (a b : Nat → Poly) : Poly := (List.range 4).foldl (fun s j => add s (mul (a j) (b j))) zero
def bit (y : ByteArray) (i : Nat) : Nat := (y.get! (i / 8)).toNat / 2 ^ (i % 8) % 2
def encode (d : Nat) (f : Poly) : ByteArray :=
  ⟨(Array.range (32 * d)).map fun i => ((List.range 8).foldl (fun a k => a + f[(8 * i + k) / d]! / 2 ^ ((8 * i + k) % d) % 2 * 2 ^ k) 0).toUInt8⟩
def decode (d : Nat) (y : ByteArray) (at' : Nat) : Poly :=
  (Array.range 256).map fun i => (List.range d).foldl (fun a k => a + bit y (8 * at' + d * i + k) * 2 ^ k) 0
def compress (d : Nat) (f : Poly) : Poly := f.map fun x => (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d
def decompress (d : Nat) (f : Poly) : Poly := f.map fun y => (2 * q * y + 2 ^ d) / 2 ^ (d + 1)
def entry (rho : ByteArray) (i j : Nat) : Poly := Id.run do
  let y := shake128 ((rho.push j.toUInt8).push i.toUInt8) 1680
  let mut a := Array.emptyWithCapacity 256
  for t in [0:560] do
    let c k := (y.get! (3 * t + k)).toNat
    for d in [c 0 + 256 * (c 1 % 16), c 1 / 16 + 16 * c 2] do
      if d < q ∧ a.size < 256 then a := a.push d
  return a
def noise (seed : ByteArray) (n : Nat) : Poly :=
  let y := shake256 (seed.push n.toUInt8) 128
  (Array.range 256).map fun i => (bit y (4 * i) + bit y (4 * i + 1) + q - bit y (4 * i + 2) - bit y (4 * i + 3)) % q
def joined (f : Nat → ByteArray) : ByteArray := (List.range 4).foldl (fun a i => a ++ f i) .empty
/-- The encapsulation key and the secret vector of the seed d. -/
def keys (d : ByteArray) : ByteArray × Array Poly :=
  let g := sha3_512 (d.push 4); let rho := g.extract 0 32; let σ := g.extract 32 64
  let s := (Array.range 4).map fun i => ntt (noise σ i)
  (joined (fun i => encode 12 (add (dot (entry rho i) (s[·]!)) (ntt (noise σ (4 + i))))) ++ rho, s)
def encrypt (ek m r : ByteArray) : ByteArray :=
  let rho := ek.extract 1536 1568
  let y := (Array.range 4).map fun i => ntt (noise r i)
  let u i := add (intt (dot (entry rho · i) (y[·]!))) (noise r (4 + i))
  let v := add (add (intt (dot (fun j => (decode 12 ek (384 * j)).map (· % q)) (y[·]!))) (noise r 8)) (decompress 1 (decode 1 m 0))
  joined (fun i => encode 11 (compress 11 (u i))) ++ encode 5 (compress 5 v)
def decrypt (s : Array Poly) (c : ByteArray) : ByteArray :=
  let w := intt (dot (s[·]!) fun i => ntt (decompress 11 (decode 11 c (352 * i))))
  encode 1 (compress 1 ((decompress 5 (decode 5 c 1408)).zipWith (fun v x => (v + q - x) % q) w))
def publicKey (seed : ByteArray) : ByteArray := (keys (seed.extract 0 32)).1
/-- The test of kem-bytes that no block of 48 bytes of t is zero. -/
def filled (ek : ByteArray) : Bool := (List.range 32).all fun k => (List.range 48).any fun i => ek.get! (48 * k + i) != 0
def encapsulate (ek m : ByteArray) : Option (ByteArray × ByteArray) :=
  if ek.size = 1568 ∧ ((List.range 4).all fun j => (decode 12 ek (384 * j)).all (· < q)) ∧ filled ek then
    let g := sha3_512 (m ++ sha3_256 ek)
    some (encrypt ek m (g.extract 32 64), g.extract 0 32)
  else none
def decapsulate (seed c : ByteArray) : Option ByteArray :=
  if c.size = 1568 then
    let (ek, s) := keys (seed.extract 0 32)
    let m := decrypt s c
    let g := sha3_512 (m ++ sha3_256 ek)
    some (if encrypt ek m (g.extract 32 64) == c then g.extract 0 32 else shake256 (seed.extract 32 64 ++ c) 32)
  else none
end Kem
end Native
