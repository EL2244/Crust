import Fips.Keccak
import Fips.Lanes
/-! A fast twin of the two functions on machine words, for tests. No theorem uses it. -/
open MlDsa
namespace KeccakFast

def rcs : Array UInt64 := ((List.range 24).map fun i => (Keccak.roundConstant i).toUInt64).toArray
@[inline] def rol (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

def round (a : Array UInt64) (k : UInt64) : Array UInt64 :=
  let c0 := a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!
  let c1 := a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!
  let c2 := a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!
  let c3 := a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!
  let c4 := a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!
  let d0 := c4 ^^^ rol c1 1
  let d1 := c0 ^^^ rol c2 1
  let d2 := c1 ^^^ rol c3 1
  let d3 := c2 ^^^ rol c4 1
  let d4 := c3 ^^^ rol c0 1
  let b0 := a[0]! ^^^ d0
  let b1 := rol (a[6]! ^^^ d1) 44
  let b2 := rol (a[12]! ^^^ d2) 43
  let b3 := rol (a[18]! ^^^ d3) 21
  let b4 := rol (a[24]! ^^^ d4) 14
  let b5 := rol (a[3]! ^^^ d3) 28
  let b6 := rol (a[9]! ^^^ d4) 20
  let b7 := rol (a[10]! ^^^ d0) 3
  let b8 := rol (a[16]! ^^^ d1) 45
  let b9 := rol (a[22]! ^^^ d2) 61
  let b10 := rol (a[1]! ^^^ d1) 1
  let b11 := rol (a[7]! ^^^ d2) 6
  let b12 := rol (a[13]! ^^^ d3) 25
  let b13 := rol (a[19]! ^^^ d4) 8
  let b14 := rol (a[20]! ^^^ d0) 18
  let b15 := rol (a[4]! ^^^ d4) 27
  let b16 := rol (a[5]! ^^^ d0) 36
  let b17 := rol (a[11]! ^^^ d1) 10
  let b18 := rol (a[17]! ^^^ d2) 15
  let b19 := rol (a[23]! ^^^ d3) 56
  let b20 := rol (a[2]! ^^^ d2) 62
  let b21 := rol (a[8]! ^^^ d3) 55
  let b22 := rol (a[14]! ^^^ d4) 39
  let b23 := rol (a[15]! ^^^ d0) 41
  let b24 := rol (a[21]! ^^^ d1) 2
  #[b0 ^^^ (~~~b1 &&& b2) ^^^ k,
    b1 ^^^ (~~~b2 &&& b3),
    b2 ^^^ (~~~b3 &&& b4),
    b3 ^^^ (~~~b4 &&& b0),
    b4 ^^^ (~~~b0 &&& b1),
    b5 ^^^ (~~~b6 &&& b7),
    b6 ^^^ (~~~b7 &&& b8),
    b7 ^^^ (~~~b8 &&& b9),
    b8 ^^^ (~~~b9 &&& b5),
    b9 ^^^ (~~~b5 &&& b6),
    b10 ^^^ (~~~b11 &&& b12),
    b11 ^^^ (~~~b12 &&& b13),
    b12 ^^^ (~~~b13 &&& b14),
    b13 ^^^ (~~~b14 &&& b10),
    b14 ^^^ (~~~b10 &&& b11),
    b15 ^^^ (~~~b16 &&& b17),
    b16 ^^^ (~~~b17 &&& b18),
    b17 ^^^ (~~~b18 &&& b19),
    b18 ^^^ (~~~b19 &&& b15),
    b19 ^^^ (~~~b15 &&& b16),
    b20 ^^^ (~~~b21 &&& b22),
    b21 ^^^ (~~~b22 &&& b23),
    b22 ^^^ (~~~b23 &&& b24),
    b23 ^^^ (~~~b24 &&& b20),
    b24 ^^^ (~~~b20 &&& b21)]

def f (a : Array UInt64) : Array UInt64 := rcs.foldl round a

def xorByte (a : Array UInt64) (p b : Nat) : Array UInt64 :=
  a.modify (p / 8) (· ^^^ (b.toUInt8.toUInt64 <<< (8 * (p % 8)).toUInt64))

def rate : Dom → Nat | .shake128 => 168 | _ => 136

/-- The state before the first permutation of the squeezing phase. -/
def absorbed (d : Dom) (x : Bytes) : Array UInt64 :=
  let (a, p) := x.foldl (init := (Array.replicate 25 0, 0)) fun (a, p) b =>
    let a := xorByte a p b
    if p + 1 = rate d then (f a, 0) else (a, p + 1)
  xorByte (xorByte a p 0x1F) (rate d - 1) 0x80

/-- A stream that has been read up to some length. -/
structure Cache where
  d : Dom := .shake256
  x : Bytes := []
  a : Array UInt64 := absorbed .shake256 []
  out : ByteArray := .empty

def Cache.grow (c : Cache) : Nat → Cache
  | 0 => c
  | n + 1 =>
    let a := f c.a
    let out := (List.range (rate c.d)).foldl (fun o p => o.push (a[p / 8]! >>> (8 * (p % 8)).toUInt64).toUInt8) c.out
    Cache.grow { c with a, out } n

/-- The cache for the stream of d on x, read up to n bytes at least. -/
def Cache.want (c : Cache) (d : Dom) (x : Bytes) (n : Nat) : Cache :=
  let c := if c.d = d && c.x == x then c else { d, x, a := absorbed d x, out := .empty }
  c.grow ((n - c.out.size + rate d - 1) / rate d)

/-- One oracle point, with the cache of the last stream. -/
def Cache.ask (c : Cache) (q : XQ) : Chunk × Cache :=
  let c := c.want q.1 q.2.1 (64 * (q.2.2 + 1))
  let o := c.out
  (fun i => (o.get! (64 * q.2.2 + i)).toFin, c)

/-- The first n bytes of a stream. -/
def bytes (d : Dom) (x : Bytes) (n : Nat) : Bytes :=
  let o := (Cache.want { d, x, a := absorbed d x } d x n).out
  (List.range n).map fun i => (o.get! i).toNat

/-- The oracle without a cache. -/
def oracle (q : XQ) : Chunk := (Cache.ask {} q).1

end KeccakFast
