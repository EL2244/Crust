/-!
# The registered root of a short list, on machine words

The program takes the rows of the registry and hashes the tree over their code words. The 64 leaves under a node of height
three share the power z^64 of their points, so the offsets are added up first. This file imports no library, so that the
program can be compiled.
-/

namespace Aggregate.Honest.Reg

/-! ## The permutation and the hash -/

/-- A state of 25 lanes. -/
structure St where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)

def St.lane (s : St) : Nat → UInt64
  | 0 => s.a0  | 1 => s.a1  | 2 => s.a2  | 3 => s.a3  | 4 => s.a4
  | 5 => s.a5  | 6 => s.a6  | 7 => s.a7  | 8 => s.a8  | 9 => s.a9
  | 10 => s.a10  | 11 => s.a11  | 12 => s.a12  | 13 => s.a13  | 14 => s.a14
  | 15 => s.a15  | 16 => s.a16  | 17 => s.a17  | 18 => s.a18  | 19 => s.a19
  | 20 => s.a20  | 21 => s.a21  | 22 => s.a22  | 23 => s.a23  | 24 => s.a24
  | _ => 0

@[inline] def rot (x a b : UInt64) : UInt64 := x <<< a ||| x >>> b

/-- One round with the constant rc. -/
def round (rc : UInt64) (s : St) : St :=
  let c0 := s.a0 ^^^ (s.a5 ^^^ (s.a10 ^^^ (s.a15 ^^^ s.a20)))
  let c1 := s.a1 ^^^ (s.a6 ^^^ (s.a11 ^^^ (s.a16 ^^^ s.a21)))
  let c2 := s.a2 ^^^ (s.a7 ^^^ (s.a12 ^^^ (s.a17 ^^^ s.a22)))
  let c3 := s.a3 ^^^ (s.a8 ^^^ (s.a13 ^^^ (s.a18 ^^^ s.a23)))
  let c4 := s.a4 ^^^ (s.a9 ^^^ (s.a14 ^^^ (s.a19 ^^^ s.a24)))
  let d0 := rot c1 1 63
  let d1 := rot c2 1 63
  let d2 := rot c3 1 63
  let d3 := rot c4 1 63
  let d4 := rot c0 1 63
  let b0 := s.a0 ^^^ c4 ^^^ d0
  let b1 := rot (s.a6 ^^^ c0 ^^^ d1) 44 20
  let b2 := rot (s.a12 ^^^ c1 ^^^ d2) 43 21
  let b3 := rot (s.a18 ^^^ c2 ^^^ d3) 21 43
  let b4 := rot (s.a24 ^^^ c3 ^^^ d4) 14 50
  let b5 := rot (s.a3 ^^^ c2 ^^^ d3) 28 36
  let b6 := rot (s.a9 ^^^ c3 ^^^ d4) 20 44
  let b7 := rot (s.a10 ^^^ c4 ^^^ d0) 3 61
  let b8 := rot (s.a16 ^^^ c0 ^^^ d1) 45 19
  let b9 := rot (s.a22 ^^^ c1 ^^^ d2) 61 3
  let b10 := rot (s.a1 ^^^ c0 ^^^ d1) 1 63
  let b11 := rot (s.a7 ^^^ c1 ^^^ d2) 6 58
  let b12 := rot (s.a13 ^^^ c2 ^^^ d3) 25 39
  let b13 := rot (s.a19 ^^^ c3 ^^^ d4) 8 56
  let b14 := rot (s.a20 ^^^ c4 ^^^ d0) 18 46
  let b15 := rot (s.a4 ^^^ c3 ^^^ d4) 27 37
  let b16 := rot (s.a5 ^^^ c4 ^^^ d0) 36 28
  let b17 := rot (s.a11 ^^^ c0 ^^^ d1) 10 54
  let b18 := rot (s.a17 ^^^ c1 ^^^ d2) 15 49
  let b19 := rot (s.a23 ^^^ c2 ^^^ d3) 56 8
  let b20 := rot (s.a2 ^^^ c1 ^^^ d2) 62 2
  let b21 := rot (s.a8 ^^^ c2 ^^^ d3) 55 9
  let b22 := rot (s.a14 ^^^ c3 ^^^ d4) 39 25
  let b23 := rot (s.a15 ^^^ c4 ^^^ d0) 41 23
  let b24 := rot (s.a21 ^^^ c0 ^^^ d1) 2 62
  ⟨b0 ^^^ (~~~b1 &&& b2) ^^^ rc, b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4),
    b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1),
   b5 ^^^ (~~~b6 &&& b7), b6 ^^^ (~~~b7 &&& b8), b7 ^^^ (~~~b8 &&& b9),
    b8 ^^^ (~~~b9 &&& b5), b9 ^^^ (~~~b5 &&& b6),
   b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13), b12 ^^^ (~~~b13 &&& b14),
    b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11),
   b15 ^^^ (~~~b16 &&& b17), b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19),
    b18 ^^^ (~~~b19 &&& b15), b19 ^^^ (~~~b15 &&& b16),
   b20 ^^^ (~~~b21 &&& b22), b21 ^^^ (~~~b22 &&& b23), b22 ^^^ (~~~b23 &&& b24),
    b23 ^^^ (~~~b24 &&& b20), b24 ^^^ (~~~b20 &&& b21)⟩

/-- The last twelve rounds of Keccak-f. -/
def perm (s : St) : St :=
  [0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001,
    0x8000000080008008].foldl (fun s rc => round rc s) s

/-- One call: sixteen words of the message, a zero lane and the capacity of s. -/
def call (m : List UInt64) (s : St) : St :=
  perm ⟨m.getD 0 0, m.getD 1 0, m.getD 2 0, m.getD 3 0, m.getD 4 0, m.getD 5 0, m.getD 6 0, m.getD 7 0,
    m.getD 8 0, m.getD 9 0, m.getD 10 0, m.getD 11 0, m.getD 12 0, m.getD 13 0, m.getD 14 0, m.getD 15 0, 0,
    s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24⟩

def chain : Nat → List UInt64 → St → St
  | 0, m, s => call m s
  | n + 1, m, s => chain n (m.drop 16) (call (m.take 16) s)

/-- The seven words of the hash of m, under a salt, a tag and a domain. -/
def hash (salt : List UInt64) (tag dom : Nat) (m : List UInt64) : List UInt64 :=
  let s := chain ((m.length - 1) / 16) m ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, salt.getD 0 0, salt.getD 1 0,
    salt.getD 2 0, salt.getD 3 0, salt.getD 4 0, salt.getD 5 0,
    tag.toUInt64 ^^^ (dom * 2 ^ 16 + m.length * 2 ^ 40).toUInt64, salt.getD 6 0⟩
  [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6]

/-! ## Leaves -/

/-- The prime and the generator of half h. -/
def prime (h : Nat) : Nat := if h = 0 then 8380417 else 8257537
@[inherit_doc prime] def gen (h : Nat) : Nat := if h = 0 then 10 else 5

/-- The product, on machine words where it fits. -/
@[inline] def mul (a b : Nat) : Nat := if a < 2 ^ 31 ∧ b < 2 ^ 31 then (a.toUInt64 * b.toUInt64).toNat else a * b

/-- r times b to the power e, modulo q, for e under 2^f. -/
def power (q : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, r, _, _ => r
  | f + 1, r, b, e => if e = 0 then r else power q f (if e % 2 = 1 then mul r b % q else r) (mul b b % q) (e / 2)

/-- The powers x^0 to x^(n - 1) modulo q, after those in a. -/
def powers (q x : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | n + 1, p, a => powers q x n (mul p x % q) (a.push p)

/-- t plus the sum of f k over k below n. -/
@[specialize] def total (f : Nat → Nat) : Nat → Nat → Nat
  | 0, t => t
  | n + 1, t => total f n (t + f n)

/-- The point of leaf i in half h. -/
def point (h i : Nat) : Nat :=
  let y := i / 2 ^ 18 * 2 ^ 9 + i % 2 ^ 9
  power (prime h) 24 1 (gen h)
    (i / 2 ^ 9 % 512 + total (fun b => if y.testBit b then 2 ^ (12 - b) else 0) 13 0 * ((prime h - 1) / 8192))

/-- The rows: half, offset, row and coefficient. The offset after the n keys holds the rows of all later offsets. -/
abbrev Rows := Array (Array (Array (Array Nat)))
@[inherit_doc Rows] def Rows.at (R : Rows) (h s c u : Nat) : Nat := (((R.getD h #[]).getD s #[]).getD c #[]).getD u 0

variable (R : Rows) (n : Nat) (salt : List UInt64)

/-- The columns of half h with the offsets added up, where y is z^64. -/
def columns (h y : Nat) : Array (Array Nat) :=
  let p := powers (prime h) y 256 1 #[]
  let last := total (fun s => p.getD (n + s) 0) (256 - n) 0 % prime h
  Array.ofFn (n := 292) fun j => Array.ofFn (n := 64) fun k => total (fun s => mul (p.getD s 0) (R.at h s (j / 4) (64 * (j % 4) + k)))
    n (mul last (R.at h n (j / 4) (64 * (j % 4) + k))) % prime h

/-- The exponent of power column j. -/
def exponent (j : Nat) : Nat :=
  if j < 7 then j + 1 else if j < 14 then (j - 6) * 8 else if j < 29 then (j - 13) * 64 else (j - 28) * 1024

/-- The first m words of half h at the point z, from its columns. -/
def words (h z m : Nat) (C : Array (Array Nat)) : List UInt64 :=
  let p := powers (prime h) z 64 1 #[]
  let dot (j : Nat) := let c := C.getD j #[]; total (fun k => mul (c.getD k 0) (p.getD k 0)) 64 0 % prime h
  let value (i : Nat) := if i < 144 then dot (148 + i) else
    if i < 188 then power (prime h) 24 1 z (exponent (i - 144)) % prime h else dot (i - 188)
  (List.range m).map fun w => (value (2 * w) + 2 ^ 32 * value (2 * w + 1)).toUInt64

/-- A value of z^64 with its columns. -/
def shared (h i : Nat) : Nat × Array (Array Nat) :=
  let y := power (prime h) 24 1 (point h i) 64
  (y, columns R n h y)

/-- Half h of leaf i. The columns in k serve if they belong to this point. -/
def half (k : Nat × Array (Array Nat)) (h i m : Nat) : List UInt64 :=
  let z := point h i
  let y := power (prime h) 24 1 z 64
  words h z m (if y = k.1 then k.2 else columns R n h y)

/-! ## The tree -/

/-- The digest at height 2 d and index i, with the columns k and k'. -/
def low (k k' : Nat × Array (Array Nat)) : Nat → Nat → List UInt64
  | 0, i => hash salt 1 886794 (half R n k 0 i 168 ++ half R n k' 1 i 94)
  | d + 1, i => hash salt 1 886795 ((List.range 4).flatMap fun j => low k k' d (4 * i + j))

/-- The values of f on l, each in a task. -/
def spread {α β : Type} (f : α → β) (l : List α) : List β := (l.map fun a => Task.spawn fun _ => f a).map Task.get

/-- The digest at height 2 (d + 3) and index i. -/
def high : Nat → Nat → List UInt64
  | 0, i => low R n salt (shared R n 0 (64 * i)) (shared R n 1 (64 * i)) 3 i
  | d + 1, i => hash salt 1 886795 (if d < 4 then (List.range 4).flatMap fun j => high d (4 * i + j)
      else (spread (fun j => high d (4 * i + j)) (List.range 4)).flatten)

/-- The root: the hash of the class's constants, the count of keys and the cap. -/
def root : List UInt64 :=
  hash salt 0 0x1d ([8, 3, 8, 512, 25, 19, 4, 2, 1, n.toUInt64] ++ (spread (high R n salt 6) (List.range 16)).flatten)

end Aggregate.Honest.Reg
