import NistP.Inversion.InverseWordDefs
import NistP.Inversion.SizeDefs

/-!
# Inversion with fewer words in some passes (definitions)

After each pass the four long numbers are cut to public widths: one for the long number and one for the short
number (`SizeDefs.lean`), and the cofactors follow suit (`d` goes with `f`, `e` with `g`).  A plan may give both numbers of
a pair the same width; then the counter does not matter.  This file needs no library beyond Lean's core and
everything in it is computable.
-/
namespace NistP.Inversion

/-- What `w` bits in two's complement keep of `a`: its residue modulo `2^w` in `[-2^(w-1), 2^(w-1))`. -/
def cut (w : Nat) (a : Int) : Int := a.bmod (2 ^ w)

/-- One pass of a plan: the matrix that meets the cofactors is scaled by `2^a`, and they are divided by `2^k` (for `k = 0`
they are neither divided nor reduced); then the long and the short number and their cofactors are cut to so many
bits. -/
structure Widths where
  a : Nat
  k : Nat
  long : Nat
  short : Nat
  colong : Nat
  coshort : Nat

/-- The cut after a pass. -/
def Long.cut (c : Widths) (s : Long) : Long :=
  if 0 ≤ s.y then ⟨s.y, Inversion.cut c.long s.f, Inversion.cut c.short s.g,
    Inversion.cut c.colong s.d, Inversion.cut c.coshort s.e⟩
  else ⟨s.y, Inversion.cut c.short s.f, Inversion.cut c.long s.g,
    Inversion.cut c.coshort s.d, Inversion.cut c.colong s.e⟩

/-- The cofactors times `2^a`, which is the same as scaling the matrix that meets them next. -/
def Long.raise (a : Nat) (s : Long) : Long := { s with d := 2 ^ a * s.d, e := 2 ^ a * s.e }

/-- `b` passes of `N` steps, each followed by its cut. -/
def cutBlocks (r : Rule) (M w : Int) (N : Nat) (plan : Nat → Widths) (s : Long) : Nat → Long
  | 0 => s
  | b + 1 =>
    (block (r.drop (N * b)) M w N (plan b).k ((cutBlocks r M w N plan s b).raise (plan b).a)).cut (plan b)

/-- The whole inversion, with `e` started at `e₀`; the sign of `f` is read from its bit 1. -/
def cutInverse (r : Rule) (M w : Int) (N : Nat) (plan : Nat → Widths) (e₀ : Int) (b : Nat) (x : Int) : Int :=
  let s := cutBlocks r M w N plan ⟨0, M, x, 0, e₀⟩ b
  (if s.f % 4 = 3 then -s.d else s.d) % M

/-- The matrix with its columns, its rows, or both exchanged. -/
def Mat.exchange (T : Mat) (cols rows : Bool) : Mat :=
  let A : Mat := if cols then ⟨T.v, T.u, T.r, T.q⟩ else T
  if rows then ⟨A.q, A.r, A.u, A.v⟩ else A

/-! ## An inversion whose update lags one pass -/

/-- `Portable.pass` with a cut after the update; the sign bit of `z = -1 - y` is set just when `0 ≤ y`. -/
def Portable.cutPass (M w : Int) (N : Nat) (c : Widths) (s : Portable) : Portable :=
  let f := cut (if s.z.msb then c.long else c.short) ((s.P.u * s.f + s.P.v * s.g) / 2 ^ (2 * N))
  let g := cut (if s.z.msb then c.short else c.long) ((s.P.q * s.f + s.P.r * s.g) / 2 ^ (2 * N))
  let A := halvedGroup N s.f0 s.g0 s.z (word (f / 2 ^ N)) (word (g / 2 ^ N))
  let B := halvedGroup N A.2.f0 A.2.g0 A.1 (A.2.f >>> N) (A.2.g >>> N)
  ⟨f, g, cut (if s.z.msb then c.colong else c.coshort) (montDiv M w c.k (2 ^ c.a * (s.P.u * s.d + s.P.v * s.e))),
    cut (if s.z.msb then c.coshort else c.colong) (montDiv M w c.k (2 ^ c.a * (s.P.q * s.d + s.P.r * s.e))),
    B.2.mat.mul A.2.mat, B.1, B.2.f0, B.2.g0⟩

/-- The state after `i + 1` turns of the loop; the first turn has no matrix to apply and cuts nothing. -/
def Portable.cutPasses (M w : Int) (N : Nat) (plan : Nat → Widths) (x : Int) : Nat → Portable
  | 0 => (Portable.start M x N).pass M w N
  | i + 1 => (cutPasses M w N plan x i).cutPass M w N (plan i)

/-- `portableInverse` with cuts, in `b + 1` passes. -/
def portableCut (n : Nat) (δ w : Int) (N : Nat) (plan : Nat → Widths) (b : Nat) (x : Int) : Int :=
  let M := 2 ^ n - δ
  let s := Portable.cutPasses M w N plan x b
  let σ : Int := if s.f0.getLsbD 1 then -1 else 1
  foldFinish n δ 32 (montDiv M w (plan b).k (2 ^ (plan b).a * (σ * s.P.u * s.d + σ * s.P.v * s.e)))

/-! ## Plans -/

/-- The number of bits by which the first `i` passes divide the cofactors. -/
def divided (plan : Nat → Widths) : Nat → Nat
  | 0 => 0
  | i + 1 => divided plan i + (plan i).k

/-- The number of bits by which they scale them. -/
def raised (plan : Nat → Widths) : Nat → Nat
  | 0 => 0
  | i + 1 => raised plan i + (plan i).a

/-- A bound on both cofactors after `i` passes. -/
def coBound (M N e₀ : Nat) (plan : Nat → Widths) : Nat → Nat
  | 0 => e₀
  | i + 1 => (2 ^ (plan i).a * (2 ^ N * coBound M N e₀ plan i) + (2 ^ (plan i).k - 1) * M) / 2 ^ (plan i).k

/-- The plans that a table allows.  A width for `f` or `g` holds the table's size and a sign, or else `spare` bits more
than there are steps left; the long width has at least `spare` bits.  A width for a cofactor holds `coBound` and a
sign; the short one may go by the table while nothing has been divided. -/
def Sizes.allows (S : Sizes) (M e₀ spare : Nat) (plan : Nat → Widths) : Bool :=
  (List.range S.passes).all fun i =>
    let c := plan i
    let rest := S.N * (S.passes - (i + 1)) + spare
    let B := coBound M S.N e₀ plan (i + 1)
    decide (spare ≤ c.long ∧ (S.long.getD i 0 < c.long ∨ rest ≤ c.long) ∧
      (S.short.getD i 0 < c.short ∨ rest ≤ c.short) ∧ 2 * B < 2 ^ c.colong ∧
      (2 * B < 2 ^ c.coshort ∨
        divided plan (i + 1) = 0 ∧ 2 * (e₀ * 2 ^ raised plan (i + 1)) * 2 ^ S.co.getD i 0 ≤ 2 ^ c.coshort))

/-- The limbs of `W` bits that hold a number below `2^k` and its sign. -/
def limbsFor (W k : Nat) : Nat := k / W + 1

/-- The plan in limbs of `W` bits: `f` and `g` by the table, the cofactors divided by `2^(N+j)` in every pass
and held in `bits + 6` bits and a sign.  With `ordered` false the short number gets the width of the long one. -/
def Sizes.inLimbs (S : Sizes) (W j : Nat) (ordered : Bool) : Nat → Widths := fun i =>
  let l := W * limbsFor W (S.long.getD i 0)
  ⟨0, S.N + j, l, if ordered then W * limbsFor W (S.short.getD i 0) else l,
    W * limbsFor W (S.bits + 6), W * limbsFor W (S.bits + 6)⟩

/-- A plan for `e₀ = 1` and matrices scaled to `2^K`, `K = N + a`, that leaves the cofactors undivided, and so short, in the
first `m` passes, divides them by `2^(2K)` in the next `m` and by `2^K` in the others. -/
def Sizes.deferred (S : Sizes) (W a m : Nat) (ordered : Bool) : Nat → Widths := fun i =>
  let c := S.inLimbs W 0 ordered i
  let K := S.N + a
  let l := W * limbsFor W (K * (i + 1) + 1)
  if i < m then { c with
    a := a, k := 0, colong := l, coshort := if ordered then W * limbsFor W (S.co.getD i 0 + a * (i + 1)) else l }
  else { c with a := a, k := if i < 2 * m then 2 * K else K }

/-- The plan that needs no bound on sizes: `f` and `g` keep their full limbs, or the limbs that hold `spare` bits more
than there are steps left if these are fewer. -/
def Sizes.byStepsLeft (S : Sizes) (W j spare : Nat) : Nat → Widths := fun i =>
  let l := W * limbsFor W (min S.bits (S.N * (S.passes - (i + 1)) + spare - 1))
  ⟨0, S.N + j, l, l, W * limbsFor W (S.bits + 6), W * limbsFor W (S.bits + 6)⟩

end NistP.Inversion
