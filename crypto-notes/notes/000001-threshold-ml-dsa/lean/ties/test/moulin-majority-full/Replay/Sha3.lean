/-! # Keccak-f[1600] and the sponge on machine words

These functions are written for speed in compiled code. Replay.Sha3Eq proves that they give the bytes of the
specification's sponge. -/
namespace Replay.Sha3

/-- The 25 lanes. Lane x + 5 y is A[x, y]. -/
structure St where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)

def St.zero : St := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The rotation by n places, for n from 1 to 63. -/
@[inline] def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- One round with the constant c. -/
def round (s : St) (c : UInt64) : St :=
  let c0 := s.a0 ^^^ s.a5 ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a1 ^^^ s.a6 ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a2 ^^^ s.a7 ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a3 ^^^ s.a8 ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a4 ^^^ s.a9 ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  let b0 := s.a0 ^^^ d0
  let b1 := rotl (s.a6 ^^^ d1) 44
  let b2 := rotl (s.a12 ^^^ d2) 43
  let b3 := rotl (s.a18 ^^^ d3) 21
  let b4 := rotl (s.a24 ^^^ d4) 14
  let b5 := rotl (s.a3 ^^^ d3) 28
  let b6 := rotl (s.a9 ^^^ d4) 20
  let b7 := rotl (s.a10 ^^^ d0) 3
  let b8 := rotl (s.a16 ^^^ d1) 45
  let b9 := rotl (s.a22 ^^^ d2) 61
  let b10 := rotl (s.a1 ^^^ d1) 1
  let b11 := rotl (s.a7 ^^^ d2) 6
  let b12 := rotl (s.a13 ^^^ d3) 25
  let b13 := rotl (s.a19 ^^^ d4) 8
  let b14 := rotl (s.a20 ^^^ d0) 18
  let b15 := rotl (s.a4 ^^^ d4) 27
  let b16 := rotl (s.a5 ^^^ d0) 36
  let b17 := rotl (s.a11 ^^^ d1) 10
  let b18 := rotl (s.a17 ^^^ d2) 15
  let b19 := rotl (s.a23 ^^^ d3) 56
  let b20 := rotl (s.a2 ^^^ d2) 62
  let b21 := rotl (s.a8 ^^^ d3) 55
  let b22 := rotl (s.a14 ^^^ d4) 39
  let b23 := rotl (s.a15 ^^^ d0) 41
  let b24 := rotl (s.a21 ^^^ d1) 2
  { a0 := b0 ^^^ (~~~b1 &&& b2) ^^^ c
    a1 := b1 ^^^ (~~~b2 &&& b3)
    a2 := b2 ^^^ (~~~b3 &&& b4)
    a3 := b3 ^^^ (~~~b4 &&& b0)
    a4 := b4 ^^^ (~~~b0 &&& b1)
    a5 := b5 ^^^ (~~~b6 &&& b7)
    a6 := b6 ^^^ (~~~b7 &&& b8)
    a7 := b7 ^^^ (~~~b8 &&& b9)
    a8 := b8 ^^^ (~~~b9 &&& b5)
    a9 := b9 ^^^ (~~~b5 &&& b6)
    a10 := b10 ^^^ (~~~b11 &&& b12)
    a11 := b11 ^^^ (~~~b12 &&& b13)
    a12 := b12 ^^^ (~~~b13 &&& b14)
    a13 := b13 ^^^ (~~~b14 &&& b10)
    a14 := b14 ^^^ (~~~b10 &&& b11)
    a15 := b15 ^^^ (~~~b16 &&& b17)
    a16 := b16 ^^^ (~~~b17 &&& b18)
    a17 := b17 ^^^ (~~~b18 &&& b19)
    a18 := b18 ^^^ (~~~b19 &&& b15)
    a19 := b19 ^^^ (~~~b15 &&& b16)
    a20 := b20 ^^^ (~~~b21 &&& b22)
    a21 := b21 ^^^ (~~~b22 &&& b23)
    a22 := b22 ^^^ (~~~b23 &&& b24)
    a23 := b23 ^^^ (~~~b24 &&& b20)
    a24 := b24 ^^^ (~~~b20 &&& b21) }

def permute (s : St) : St :=
  let s := round s 0x0000000000000001
  let s := round s 0x0000000000008082
  let s := round s 0x800000000000808A
  let s := round s 0x8000000080008000
  let s := round s 0x000000000000808B
  let s := round s 0x0000000080000001
  let s := round s 0x8000000080008081
  let s := round s 0x8000000000008009
  let s := round s 0x000000000000008A
  let s := round s 0x0000000000000088
  let s := round s 0x0000000080008009
  let s := round s 0x000000008000000A
  let s := round s 0x000000008000808B
  let s := round s 0x800000000000008B
  let s := round s 0x8000000000008089
  let s := round s 0x8000000000008003
  let s := round s 0x8000000000008002
  let s := round s 0x8000000000000080
  let s := round s 0x000000000000800A
  let s := round s 0x800000008000000A
  let s := round s 0x8000000080008081
  let s := round s 0x8000000000008080
  let s := round s 0x0000000080000001
  let s := round s 0x8000000080008008
  s

/-- Lane l, and 0 from 25 on. -/
def St.get (s : St) (l : Nat) : UInt64 :=
  match l with
  | 0 => s.a0
  | 1 => s.a1
  | 2 => s.a2
  | 3 => s.a3
  | 4 => s.a4
  | 5 => s.a5
  | 6 => s.a6
  | 7 => s.a7
  | 8 => s.a8
  | 9 => s.a9
  | 10 => s.a10
  | 11 => s.a11
  | 12 => s.a12
  | 13 => s.a13
  | 14 => s.a14
  | 15 => s.a15
  | 16 => s.a16
  | 17 => s.a17
  | 18 => s.a18
  | 19 => s.a19
  | 20 => s.a20
  | 21 => s.a21
  | 22 => s.a22
  | 23 => s.a23
  | 24 => s.a24
  | _ => 0

/-- The eight bytes from place i on, low byte first, with zeros past the end. -/
@[inline] def word (b : ByteArray) (i : Nat) : UInt64 :=
  (b.get! i).toUInt64 ^^^
    (b.get! (i + 1)).toUInt64 <<< 8 ^^^
    (b.get! (i + 2)).toUInt64 <<< 16 ^^^
    (b.get! (i + 3)).toUInt64 <<< 24 ^^^
    (b.get! (i + 4)).toUInt64 <<< 32 ^^^
    (b.get! (i + 5)).toUInt64 <<< 40 ^^^
    (b.get! (i + 6)).toUInt64 <<< 48 ^^^
    (b.get! (i + 7)).toUInt64 <<< 56

/-- The word for lane l of a block of n lanes that starts at place i. -/
def laneIn (b : ByteArray) (i n l : Nat) : UInt64 := if l < n then word b (i + 8 * l) else 0

/-- Adds the block of n lanes that starts at place i. -/
def xorLanes (s : St) (b : ByteArray) (i n : Nat) : St :=
  { a0 := s.a0 ^^^ laneIn b i n 0
    a1 := s.a1 ^^^ laneIn b i n 1
    a2 := s.a2 ^^^ laneIn b i n 2
    a3 := s.a3 ^^^ laneIn b i n 3
    a4 := s.a4 ^^^ laneIn b i n 4
    a5 := s.a5 ^^^ laneIn b i n 5
    a6 := s.a6 ^^^ laneIn b i n 6
    a7 := s.a7 ^^^ laneIn b i n 7
    a8 := s.a8 ^^^ laneIn b i n 8
    a9 := s.a9 ^^^ laneIn b i n 9
    a10 := s.a10 ^^^ laneIn b i n 10
    a11 := s.a11 ^^^ laneIn b i n 11
    a12 := s.a12 ^^^ laneIn b i n 12
    a13 := s.a13 ^^^ laneIn b i n 13
    a14 := s.a14 ^^^ laneIn b i n 14
    a15 := s.a15 ^^^ laneIn b i n 15
    a16 := s.a16 ^^^ laneIn b i n 16
    a17 := s.a17 ^^^ laneIn b i n 17
    a18 := s.a18 ^^^ laneIn b i n 18
    a19 := s.a19 ^^^ laneIn b i n 19
    a20 := s.a20 ^^^ laneIn b i n 20
    a21 := s.a21 ^^^ laneIn b i n 21
    a22 := s.a22 ^^^ laneIn b i n 22
    a23 := s.a23 ^^^ laneIn b i n 23
    a24 := s.a24 ^^^ laneIn b i n 24 }

def zeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | k + 1, b => zeros k (b.push 0)

/-- The message with the byte d of its domain and the padding, at a rate of r bytes. -/
def pad (r : Nat) (d : UInt8) (m : ByteArray) : ByteArray :=
  let q := r - m.size % r
  if q = 1 then m.push (d + 0x80) else (zeros (q - 2) (m.push d)).push 0x80

/-- Absorbs k blocks of n lanes, from block i on. -/
def absorbFrom (n : Nat) (p : ByteArray) : Nat → Nat → St → St
  | 0, _, s => s
  | k + 1, i, s => absorbFrom n p k (i + 1) (permute (xorLanes s p (8 * n * i) n))

/-- The state after the message, at a rate of n lanes. Its first 8 n bytes are the first block of the output. -/
def absorbed (n : Nat) (d : UInt8) (m : ByteArray) : St :=
  let p := pad (8 * n) d m
  absorbFrom n p (p.size / (8 * n)) 0 .zero

/-- Byte j of a state. -/
def St.byte (s : St) (j : Nat) : UInt8 := (s.get (j / 8) >>> (8 * (j % 8)).toUInt64).toUInt8

@[inline] def pushWord (b : ByteArray) (w : UInt64) : ByteArray :=
  (((((((b.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8

/-- Appends k lanes of the state, from lane l on. -/
def pushLanes (s : St) : Nat → Nat → ByteArray → ByteArray
  | 0, _, b => b
  | k + 1, l, b => pushLanes s k (l + 1) (pushWord b (s.get l))

/-- Appends k blocks of output, and gives the state that holds the block after them. -/
def squeeze (n : Nat) : Nat → St → ByteArray → St × ByteArray
  | 0, s, b => (s, b)
  | k + 1, s, b => let b := pushLanes s n 0 b; squeeze n k (permute s) b

/-- The first len bytes of the output. -/
def output (n : Nat) (d : UInt8) (m : ByteArray) (len : Nat) : ByteArray :=
  let s := absorbed n d m
  if len ≤ 8 * n then (pushLanes s n 0 .empty).extract 0 len
  else (squeeze n (len / (8 * n) + 1) s .empty).2.extract 0 len

def sha3_256 (m : ByteArray) : ByteArray := output 17 0x06 m 32
def sha3_512 (m : ByteArray) : ByteArray := output 9 0x06 m 64
def shake128 (m : ByteArray) (len : Nat) : ByteArray := output 21 0x1F m len
def shake256 (m : ByteArray) (len : Nat) : ByteArray := output 17 0x1F m len

/-! ## Bytes as lists -/
@[inline] def fin8 (x : UInt8) : Fin 256 := ⟨x.toNat, x.toNat_lt⟩
def pushAll : List (Fin 256) → ByteArray → ByteArray
  | [], b => b
  | x :: l, b => pushAll l (b.push x.val.toUInt8)
def ofBytes (l : List (Fin 256)) : ByteArray := pushAll l .empty
/-- The first k bytes of b, before the list l. -/
def consAll (b : ByteArray) : Nat → List (Fin 256) → List (Fin 256)
  | 0, l => l
  | k + 1, l => consAll b k (fin8 (b.get! k) :: l)
def toBytes (b : ByteArray) : List (Fin 256) := consAll b b.size []

end Replay.Sha3
