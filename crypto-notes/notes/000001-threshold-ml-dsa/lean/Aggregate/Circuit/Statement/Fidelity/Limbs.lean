import Aggregate.Circuit.Statement.Fidelity.Recorder
/-! # Machine words for E4

This module holds an element of the field E4 of section 1 of specs/aggregate-proof-system.md as four 64-bit limbs,
lowest first. It defines multiplication in K, and addition, multiplication, powers of Y, repeated squaring and the
inverse in E4 on these words. It imports only the definitions of the recorder of the circuit's
rows, and `ops` lets that recorder run on these words. It also maps the coefficients of a recording along any function
between two types. -/

namespace Aggregate.Iop.Fidelity

/-- An element of E4 held as machine words. The fields `a`, `b`, `c` and `d` are the limbs in K, lowest first, so that the
element is a + b Y + c Y^2 + d Y^3. -/
structure Q where
  (a b c d : UInt64)
deriving DecidableEq

/-- The product of the word `s` and X in K. It shifts `s` left by one bit and XORs in 0x1b when the top bit was set, which
reduces by X^64 + X^4 + X^3 + X + 1. -/
def xt (s : UInt64) : UInt64 := (s <<< 1) ^^^ (if s >>> 63 = 1 then 0x1b else 0)

/-- The result is `r` plus the product in K of `s` and the low bits of `y`, as many bits as the first argument counts, so
a count of 64 gives the full product. Each step adds `s` to `r` when the low bit of `y` is set, then multiplies `s` by
X and shifts `y` right by one bit. It stops early when `y` is zero. -/
def kgo : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | n + 1, s, y, r => if y = 0 then r else kgo n (xt s) (y >>> 1) (if y &&& 1 = 1 then r ^^^ s else r)

/-- The product of two words `x` and `y` in K. It returns zero at once when `x` is zero, and otherwise runs `kgo` over all
64 bits of `y`. -/
def kmul (x y : UInt64) : UInt64 := if x = 0 then 0 else kgo 64 x y 0

/-- The sum of two elements of E4, which XORs them limb by limb. -/
def Q.add (p q : Q) : Q := ⟨p.a ^^^ q.a, p.b ^^^ q.b, p.c ^^^ q.c, p.d ^^^ q.d⟩

/-- The product of an element of E4 and the word `k`, read as an element of K. Each limb is multiplied by `k` in K. -/
def Q.k (p : Q) (k : UInt64) : Q := ⟨kmul p.a k, kmul p.b k, kmul p.c k, kmul p.d k⟩

/-- The product of an element of E4 and Y, reduced by Y^4 + Y^3 + (X + 1) Y + 1. The limbs `a`, `b`, `c`, `d` become `d`,
`a` + (X + 1) `d`, `b` and `c` + `d`. -/
def Q.y (p : Q) : Q := ⟨p.d, p.a ^^^ kmul p.d 3, p.b, p.c ^^^ p.d⟩

/-- The test that limbs `b`, `c` and `d` are zero, so that the element lies in K. -/
def Q.low (p : Q) : Bool := p.b = 0 && p.c = 0 && p.d = 0

/-- The product of two elements of E4. When `q` lies in K it multiplies `p` by the word `q.a`. Otherwise it sums `p` times
`q.a`, `p` Y times `q.b`, `p` Y^2 times `q.c` and `p` Y^3 times `q.d`. -/
def Q.mul (p q : Q) : Q :=
  if q.low then p.k q.a else
    ((p.k q.a).add (p.y.k q.b)).add ((p.y.y.k q.c).add (p.y.y.y.k q.d))

instance : Zero Q := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Q := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Q := ⟨Q.add⟩
instance : Mul Q := ⟨Q.mul⟩

/-- The element whose limbs are the four given numbers, lowest first, each reduced modulo 2^64. -/
def Q.of4 (a b c d : Nat) : Q := ⟨a.toUInt64, b.toUInt64, c.toUInt64, d.toUInt64⟩

/-- `p.limb l` is limb `l` of `p`, seen as an element of K and placed in the lowest limb of an element of E_4. The other
three limbs are zero. For `l` of 4 or more the result is zero. -/
def Q.limb (p : Q) (l : Nat) : Q :=
  ⟨if l = 0 then p.a else if l = 1 then p.b else if l = 2 then p.c else if l = 3 then p.d else 0,
    0, 0, 0⟩

/-- The power Y^i in E4, computed by `i` multiplications by Y starting from 1. -/
def Q.yPow : Nat → Q
  | 0 => 1
  | i + 1 => (yPow i).y

/-- `p.frob n` squares `p` in E_4 `n` times, so it is `p` to the power 2^n. This is the map `frob` of section 1 of specs/aggregate-proof-system.md, applied `n` times. -/
def Q.frob (p : Q) : Nat → Q
  | 0 => p
  | n + 1 => frob (p * p) n

/-- The product of `r` and `p` to the power 2^(n + 1) - 2. Each of the `n` steps squares `p` and multiplies `r` by the
square, so `r` collects p^2, p^4, up to p^(2^n). -/
def Q.invGo : Nat → Q → Q → Q
  | 0, _, r => r
  | n + 1, p, r => invGo n (p * p) (r * (p * p))

/-- The inverse in E4, computed as `p` to the power 2^256 - 2. It maps zero to zero. -/
def Q.inv (p : Q) : Q := Q.invGo 255 p 1

/-- The operations that the recorder of the circuit's rows needs on these words. It holds the test for zero, the test
`Q.low` for lying in K, the map from a number to the element with that number as its low limb cut to 64 bits, and the
powers of Y from `Q.yPow`. -/
def ops : Ops Q := ⟨fun p => p = 0, Q.low, fun n => Q.of4 n 0 0 0, Q.yPow⟩

variable {R R' : Type} (φ : R → R')

/-- `Lc.map` applies `φ` to the coefficient of each term of the linear form `l`. Each variable keeps its place and its
number. -/
def Lc.map (l : Lc R) : Lc R' := List.map (fun t => (t.1, φ t.2)) l

/-- `Sh.map` applies `φ` to every coefficient in the recording `s`: in its plain rows, in both factors and the sum of its
grouped rows, in its linear rows and in its pending forms. The row numbers, the lists of calls of the permutation and
of AND slots, the counters and the flag `bad` stay as they are. -/
def Sh.map (s : Sh R) : Sh R' :=
  { plain := s.plain.map fun r => (r.1, r.2.1.map φ, r.2.2.1.map φ, r.2.2.2.map φ)
    grp := s.grp.map fun r => (r.1, r.2.1.map fun p => (p.1.map φ, p.2.map φ), r.2.2.map φ)
    lin := s.lin.map fun r => (r.1, r.2.map φ)
    pend := s.pend.map (Lc.map φ)
    ran := s.ran, ands := s.ands, nP := s.nP, nG := s.nG, nL := s.nL
    words := s.words, units := s.units, nand := s.nand, bad := s.bad }

end Aggregate.Iop.Fidelity
