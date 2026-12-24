import Graupel.Statement.Circuit.Calls
/-! # Graupel's circuit: residues, look-ups, lifts and signs

This is the first part of the program of a block, from level 29 down to level 9. It forms the eight residues φ from
the seed ciphertexts and the streams, looks up the number of the run or the quarter of each residue modulo 769, and
lifts the values of the step maps and the signs to the modulus 769 ^ 4.

The program is a transcription of the reference code. Operations that the code runs side by side stand here in one
order, and the levels of the products in a look-up are written out. The code that expands a block's identifier into
streams and into ring elements with these values is outside the transcription. -/
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Function Graupel.Proof.Rows

/-- The constant that holds stream (i, g, b) of the block on each slot row. -/
def seedFactor (i : Fin 8) (g : Fin 8) (b : Fin 48) : Const := fun E => E.C.stream (E.α i g b)
/-- The inner product for residue `i`, on the wires `k` of the 48 seed ciphertexts. It forms eight sums of 48 products
with streams at level 29 and joins them by Horner's rule over the map from X to X ^ 449. The part on the seed rows
then enters the noise bound by `absorb`. -/
def seedSum (k : Fin 48 → ℕ) (i : Fin 8) : Build Ct := do
  let inner ← each fun g : Fin 8 => ptdot ⟨0, 29, 1, 1⟩ (List.ofFn fun b => (⟨k b, 29, 1, 1⟩, seedFactor i g b))
  let y ← loop (fun i y => do add (← apply y (.dealt 2)) (inner (.ofNat 8 (6 - i)))) (inner 7) 7
  cover { y with wire := ← absorb y.wire (seedFactor i) }
/-- Residue `i`: the inner product plus its Frobenius image, at level 28. -/
def seedTrace (k : Fin 48 → ℕ) (i : Fin 8) : Build Ct := do
  let y ← seedSum k i
  let image ← apply y .frob
  rescale (← add y image) 1
/-- The 48 seed ciphertexts, and then the eight residues. -/
def inputs : Build (Fin 8 → Ct) := do
  let k ← each fun b => emit (.seed b)
  each (seedTrace k)

/-- A plan for a polynomial of degree up to 48 b. The baby steps are the powers below `b`, or the odd ones alone if `odd`
holds. A recipe (e, i, j, l) forms x ^ e from x ^ i and x ^ j at level l and drops one level. -/
structure Scheme where (b : ℕ) (odd : Bool) (recipes : List (ℕ × ℕ × ℕ × ℕ))
/-- The plan for an odd polynomial of degree up to 767, on an input at level 28. -/
def odd767 : Scheme := ⟨16, true, (List.range 9).map (fun i => (2 ^ (i + 1), 2 ^ i, 2 ^ i, 28 - i)) ++
  [(3, 1, 2, 24), (5, 1, 4, 23), (7, 3, 4, 23), (9, 1, 8, 22), (11, 3, 8, 22), (13, 5, 8, 22), (15, 7, 8, 22),
    (48, 32, 16, 23), (80, 64, 16, 22), (96, 64, 32, 22), (112, 64, 48, 22), (384, 256, 128, 20)]⟩
/-- The plan for a polynomial of degree up to 384, on an input at level 27. -/
def all384 : Scheme := ⟨8, false, (List.range 8).map (fun i => (2 ^ (i + 1), 2 ^ i, 2 ^ i, 27 - i)) ++
  [(3, 1, 2, 23), (5, 1, 4, 22), (6, 2, 4, 22), (7, 3, 4, 22), (24, 16, 8, 23), (40, 32, 8, 22), (48, 32, 16, 22),
    (56, 32, 24, 22), (192, 128, 64, 20)]⟩
/-- Forms the powers of a list of recipes in turn. `w e` is the record of x ^ e. -/
def powers (w : ℕ → Ct) : List (ℕ × ℕ × ℕ × ℕ) → Build (ℕ → Ct)
  | [] => pure w
  | (e, a, b, l) :: t => do powers (update w e (← mulSum [(w a, w b)] none l ((w a).factor * (w b).factor) 1 rk 1)) t
/-- Part `j` of the polynomial with the coefficients `c`: the terms of degree 8 b j to 8 b (j + 1) - 1, divided by x ^ (8
b j). An odd plan skips the even baby steps, so it serves odd polynomials alone. The part works at level `l`, drops
one level and ends with the unit `f`. -/
def piece (p : Scheme) (c : ℕ → ZP) (w : ℕ → Ct) (j l : ℕ) (f : U) : Build Ct := do
  let babies := (List.range' 1 (p.b - 1)).filter fun r => !p.odd || r % 2 == 1
  let job (i : ℕ) (g : U) := let n := 8 * p.b * j + p.b * i
    lincomb (babies.map fun r => (w r, ((c (n + r)).val : ZMod P4))) (c n).val l g 1 1
  let leaves ← each fun i : Fin 7 => job (i + 1) (f * gone l 1 / (w (p.b * (i + 1))).factor)
  mulSum (List.ofFn fun i : Fin 7 => (leaves i, w (p.b * (i + 1)))) (← job 0 (f * gone l 1)) l (f * gone l 1) 1 rk 1
/-- The polynomial with the coefficients `c` at `x`, from six parts and the powers x ^ s to x ^ (4 s), for s = 8 b. A plan
that is not odd also adds the term of degree 6 s. The result has level 18 and the unit 1. -/
def lookUp (p : Scheme) (c : ℕ → ZP) (x : Ct) : Build Ct := do
  let w ← powers (fun _ => x) p.recipes
  let s := 8 * p.b; let top := gone 19 1; let rest := top / (w (4 * s)).factor * gone 20 1
  let q ← each fun j : Fin 3 => piece p c w (j + 1) 21 (top / (w (s * (j + 1))).factor)
  let q5 ← piece p c w 5 21 (rest / (w s).factor)
  let q4 ← piece p c w 4 21 rest
  let q4 ← if p.odd then pure q4 else lincomb [(q4, 1), (w (2 * s), (c (6 * s)).val)] 0 20 rest 1 1
  let r ← mulSum [(q5, w s)] q4 20 rest 1 rk 1
  mulSum [(q 0, w s), (q 1, w (2 * s)), (q 2, w (3 * s)), (r, w (4 * s))] (← piece p c w 0 20 top) 19 top 1 rk 1
/-- The signed number of the run of step map `t`, modulo 769. -/
def cellWire (t : Fin 2) : Ct → Build Ct := lookUp odd767 fun e => if e % 2 = 1 then (cellPoly t).coeff (e / 2) else 0
/-- The value 707 ^ h for the quarter h of a residue, as a polynomial in its square. -/
def quarter (x : Ct) : Build Ct := do lookUp all384 signPoly.coeff (← mul x x 1 rk)

/-- The value of step map `t` modulo 769 ^ 4, from the signed number y modulo 769. It forms w(y) by a tree of products and
the four polynomials of `lifts` in y ^ 2, and it returns w² (w a₃ + y a₂) + w a₁ + y a₀ at level 9 with the unit 1. -/
def liftTable (t : Fin 2) (y : Ct) : Build Ct := do
  let y ← widen y
  let z ← mul y y 0
  let zz ← mul z z 0
  let last ← mul y (← lincomb [(z, 1)] (-225) z.level z.factor 4 4) 2
  let leaf ← each fun i : Fin 7 => let a : ZMod P4 := (i + 1) ^ 2; let b : ZMod P4 := (14 - i) ^ 2
    do rescale (← lincomb [(zz, 1), (z, -(a + b))] (a * b) z.level zz.factor 4 4) 2
  let z2 ← rescale zz 2
  let z1 ← rescale z 2
  let node (i : ℕ) := if h : i < 7 then leaf ⟨i, h⟩ else last
  let four ← each fun i : Fin 4 => mul (node (2 * i)) (node (2 * i + 1)) 1
  let z3 ← mul z2 z1 1
  let z4 ← mul z2 z2 1
  let n0 ← mul (four 0) (four 1) 2
  let n1 ← mul (four 2) (four 3) 2
  let high ← each fun i : Fin 4 => mul z4 (![z1, z2, z3, z4] i) 2
  let base := [z1, z2, ← rescale z3 2, ← rescale z4 2, high 0, high 1, high 2]
  let wf := n0.factor * n1.factor / gone 13 1; let stop := gone 10 1; let wd := wf / gone 12 2
  let inner := stop / (wd * wd)
  let part ← each fun i : Fin 4 => do
    let d := if i.val < 2 then 3 else 1
    let f := ![stop, stop / wd, inner, inner / wf] i * gone 13 d
    let c (n : ℕ) : ZMod P4 := (lifts t i).getD n 0
    let upper ← lincomb (base.zip ((List.range' 9 7).map c)) (c 8) 13 (f / (high 3).factor) 4 (4 - i)
    let lower ← lincomb (base.zip ((List.range' 1 7).map c)) (c 0) 13 f 4 (4 - i)
    mulSum [(upper, high 3)] lower 13 f 4 mid d
  let w ← mul n0 n1 1
  let w2 ← mul w w 2
  let w1 ← rescale w 2
  let both ← mulSum [(w, part 3), (y, part 2)] none 12 inner 4 mid 2
  mulSum [(w2, both), (w1, part 1), (y, part 0)] none 10 stop 4 mid 1

/-- The product of the values at the three slots (z, m, a) with the same m and a. It drops two levels, and the third
factor is scaled so that the result has the unit 1. -/
def cosetProduct (c : Ct) : Build Ct := do
  let one ← apply c .z2
  let two ← apply c .z4
  let first ← mul c one 1
  mul first (← rescale (← lincomb [(two, 1)] 0 c.level (gone c.level 2 / first.factor) 1 1) 1) 1
/-- Lifts a sign e from modulus 769 to modulus 769 ^ 4 by 35 e - 35 e ^ 3 + 21 e ^ 5 - 5 e ^ 7. It drops four levels and
leaves the factor 16 in the unit. -/
def liftSign (x : Ct) : Build Ct := do
  let e ← widen x
  let e2 ← mul e e 0
  let e3 ← mul e2 e 0
  let e4 ← mul e2 e2 2
  let a ← rescale (← lincomb [(e, 35), (e3, -35)] 0 e.level 1 4 4) 2
  let b ← rescale (← lincomb [(e, 21), (e3, -5)] 0 e.level 1 4 4) 2
  let rest ← lincomb [(a, 1)] 0 (e.level - 2) (e4.factor * b.factor) 4 4
  let c ← mulSum [(e4, b)] rest (e.level - 2) (e4.factor * b.factor) 4 mid 2
  pure { c with factor := c.factor * unitOf 16 }
/-- The two signs of a residue from y = 707 ^ h, each multiplied over the three values of z. The first is 354 y ^ 3 + 416
y, where the scalars are (1 + 707) / 2 and (1 - 707) / 2 modulo 769, and the second is y ^ 2. -/
def signPair (u : Ct) : Build (Ct × Ct) := do
  let u2 ← mul u u 1
  let odd ← rescale (← lincomb [(u, 354)] 0 u.level (gone u.level 1) 1 1) 1
  let rest ← lincomb [(u, 416)] 0 u2.level u2.factor 1 1
  let first ← mulSum [(u2, odd)] rest u2.level u2.factor 1 mid 1
  pure (← cosetProduct first, ← cosetProduct (← truncate u2 first.level))
end Graupel.Proof.Noise.Slots
