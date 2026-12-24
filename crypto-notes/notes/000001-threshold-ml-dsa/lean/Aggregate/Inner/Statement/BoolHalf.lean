import Aggregate.Circuit.Statement.MessageRows
import Aggregate.Inner.Statement.Basics
import Aggregate.Inner.Statement.Slots
import Aggregate.Outer.Statement.Constraints
/-! # The Boolean half and the closing rounds of the inner proof

This module defines `slotTable`, which holds the slot circuit's table T and its constants Kc, and the fixed constants
and closed forms `rr`, `kr` and `wrow` of section 8 of specs/aggregate-inner-proof.md. It also defines the verifier
of that section as a protocol, from the skip round through the linear check to the claims that it hands on. The module
closes with four statements. The first is the soundness of this half, and the second is a control stating that true
claims pass on a table that meets the circuit. The other two state the form of the test when the list has one message,
and tie the circuit to the slot circuit of section 2. -/
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap pub eachCirc)
open scoped Classical

namespace Aggregate.Iop.Inner

/-- Word `j` of slot `i` of the table `a`, read as a 64-bit word through the basis `β`. Indices `j` from 2^13 on give the
zero word. -/
noncomputable def words {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (n lr0 : ℕ) (a : Tab K) (i j : ℕ) : W :=
  if j < 2 ^ 13 then BitVec.ofNat 64 (wordNat β (slot n lr0 a i j)) else 0

/-- The circuit `c` has the shape of the slot circuit: its field `tl` is 8, it has 10 units and 519 generic rows. Unit `u`
starts at step 24 u and uses the round constants of Keccak-f. -/
def Form (c : CCirc) : Prop :=
  c.tl = 8 ∧ c.units.length = 10 ∧ c.genRows.length = 519 ∧
    ∀ u (h : u < c.units.length), c.units[u].t0 = 24 * u ∧ c.units[u].rc = RC

/-- The expression of the circuit `c` that row (`cr`, `idx`) of the table T names. For `cr = 1` it is input `idx mod 32`
of unit `idx / 32`, and for any other `cr` it is expression `idx mod 8` of generic row `idx / 8`, in the order `a1,
b1, c1, a2, b2, c2`. It is the constant expression 0 if that unit or row does not exist, if the input number is 25 or
more, or if the expression number is 6 or more. -/
def exprAt (c : CCirc) (cr idx : ℕ) : WordExpr :=
  if cr = 1 then
    match c.units[idx / 32]? with
    | some u => if h : idx % 32 < 25 then u.input ⟨idx % 32, h⟩ else kc 0
    | none => kc 0
  else
    match c.genRows[idx / 8]? with
    | some r => [r.a1, r.b1, r.c1, r.a2, r.b2, r.c2].getD (idx % 8) (kc 0)
    | none => kc 0

/-- The claim that a term puts bit `b` of word `j` on bit `b'`. A rotation of word `w` under mask `m` by `r` does so when
`j = w`, bit `b` of `m` is set and `b' = (b + r) mod 64`. A spread of bit `s` of word `w` under mask `m` does so when
`j = w`, `b = s` and bit `b'` of `m` is set. -/
def puts : Term → ℕ → ℕ → ℕ → Prop
  | .rot w m r, j, b, b' => j = w ∧ m.getLsbD b = true ∧ b' = (b + r) % 64
  | .spread w s m, j, b, b' => j = w ∧ b = s ∧ m.getLsbD b' = true

/-- The table `T` together with `Kc`, at row `ρ = b' + 64 c + 128 idx` and column `col`. For `col < 2^19`, with `col = b +
64 j`, the entry is the count, taken in `E`, of the terms of the expression at `(c, idx)` that put bit `b` of word `j`
on bit `b'`; in characteristic 2 this is their parity. Column 2^19 holds bit `b'` of that expression's constant, with
the message positions set to zero, and every other column is zero. -/
noncomputable def slotTable (E : Type) [Field E] (c : CCirc) (ρ col : ℕ) : E :=
  if col < 2 ^ 19 then
    ((exprAt c (ρ / 64 % 2) (ρ / 128)).terms.map fun t =>
      if puts t (col / 64) (col % 64) (ρ % 64) then (1 : E) else 0).sum
  else if col = 2 ^ 19 ∧ (exprAt (remap c (fun p k => if p ∈ pub then 0 else k) id)
    (ρ / 64 % 2) (ρ / 128)).konst.getLsbD (ρ % 64) = true then 1 else 0

/-- The data that the Boolean half uses besides the proof. `x` generates the words of `K`, `A` is the root of the byte
field's modulus, `t₁`, `t₂` and `t₃` are the constants `cb_8`, `cb_16` and `cb_32`, and `Y` is the element of `E` in
`zk`. `s` is the slot count that the transcript absorbs, `c` is the slot circuit, and `msg j i` is word `i` of row `j`
of the message table. -/
structure Bool8 (K E : Type) where
  (x A t₁ t₂ t₃ : K)
  Y : E
  s : ℕ
  c : CCirc
  msg : ℕ → ℕ → W

namespace Bool8
variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E)

/-- The circuit that slot `j` must meet. At each message position it puts word `i` of row `j` of the message table, where
`i` is that position's rank. Every other constant and every round constant stays for `j < s` and becomes zero from `s`
on. -/
noncomputable def inSlot (j : ℕ) : CCirc :=
  remap B.c (fun p k => if p ∈ pub then B.msg j (pub.idxOf p) else if j < B.s then k else 0)
    fun r => if j < B.s then r else 0

/-- The claim that each slot `j < 2^n` of the table `a` meets its own circuit `inSlot j`. -/
def Circuit [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (n lr0 : ℕ) (a : Tab K) :
    Prop := ∀ j < 2 ^ n, (B.inSlot j).check (words β n lr0 a j)

/-- The constants of `B` are as section 8 fixes them. `A` is a root of x^8 + x^4 + x^3 + x + 1, the products of powers of
`A` with the bits of `t₁`, `t₂` and `t₃` are linearly independent over GF(2), and `Y` lies outside `K`. The basis `β`
sends bit z to `x` to the power z, and the circuit has the shape `Form`. -/
def Ok [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) : Prop :=
  B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0 ∧
  LinearIndependent (ZMod 2) (fun p : Fin 8 × Fin 2 × Fin 2 × Fin 2 =>
    B.A ^ (p.1 : ℕ) * B.t₁ ^ (p.2.1 : ℕ) * B.t₂ ^ (p.2.2.1 : ℕ) * B.t₃ ^ (p.2.2.2 : ℕ)) ∧
  LinearIndependent K ![(1 : E), B.Y] ∧ (∀ z, β z = B.x ^ (z : ℕ)) ∧ Form B.c

/-- The map `f8`, in `E`: the sum of `A^i` over the set bits `i < 8` of the byte `v`. -/
def f8 (v : ℕ) : E := ∑ i ∈ range 8, if v.testBit i then algebraMap K E B.A ^ i else 0

/-- The twist `tw(y) = t1^(bit 0 of y) t2^(bit 1 of y)`, taken in `E`. -/
def tw (y : ℕ) : E := algebraMap K E (B.t₁ ^ (y % 2) * B.t₂ ^ (y / 2 % 2))

/-- The constant `g_k`, defined as `A^k`. This equals `f8(x^k)` for the byte `x = 2`, since `f8` maps that byte to `A` and
respects products. -/
def g (k : ℕ) : E := algebraMap K E B.A ^ k

/-- The constant `d_k = g_5 / (g_k g_((k+2) mod 5))`. -/
def d (k : ℕ) : E := B.g 5 / (B.g k * B.g ((k + 2) % 5))

/-- The table `zk`. It holds `tw(y)` for `y < 4`, `f8(0x20) + f8(0x08) t1` at 4, and `Y tw(a) f8(4^b)` at `16 + 4 a + b`
for `a, b < 4`. It is zero elsewhere. -/
def zk (y : ℕ) : E :=
  if y < 4 then B.tw y else if y = 4 then B.f8 0x20 + B.f8 0x08 * algebraMap K E B.t₁
  else if 16 ≤ y ∧ y < 32 then B.Y * B.tw ((y - 16) / 4) * B.f8 (4 ^ (y % 4)) else 0

/-- The fixed first coordinate `r0 = t3 / (1 + t3)` of the point `rt`. -/
def r0 : E := algebraMap K E (B.t₃ / (1 + B.t₃))

/-- The Lagrange weight `lag[i]` at `z`: the Lagrange basis polynomial of the point `f8(i)` among `f8(0..64)`, evaluated
at `z`. -/
noncomputable def lag (z : E) (i : ℕ) : E := (Lagrange.basis (range 64) B.f8 i).eval z

/-- The value `G(z)` of the univariate skip. `G` is the polynomial of degree at most 126 that is zero at `f8(0..64)` and
takes `gs[k]` at `f8(64 + k)`. -/
noncomputable def skip (gs : Fin 63 → E) (z : E) : E :=
  (Lagrange.interpolate (range 127) B.f8 fun i => if i < 64 then 0 else point gs (i - 64)).eval z

end Bool8

/-- The rotation `RHO[i]` of lane `i = x + 5 y` of Keccak, reduced mod 64. Indices from 25 on give 0. -/
def rotOf (i : ℕ) : ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14].getD i 0

/-- The lane `pi(i) = y + 5 ((2 x + 3 y) mod 5)` to which Keccak's step pi moves lane `i = x + 5 y`. -/
def dst (i : ℕ) : ℕ := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- The values that the closed forms read. `lag` holds the Lagrange weights at the skip challenge, and `al` holds the
coins of the linear check, of which the closed forms read a_0 to a_4. `rt` is the point against which the step rounds
run, `zt` holds the challenges of the step rounds, and `zy` holds those of the lane rounds. -/
structure Drawn (E : Type) where
  (lag al rt zt zy : ℕ → E)

namespace Bool8
variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

/-- The rotated weight `Cr_a(d) = sum_(b<64) eq(a, b) lag[(b + d) mod 64]`, with `a` read on 6 coordinates. -/
def cr (a : ℕ → E) (d : ℕ) : E := ∑ b ∈ range 64, eqv 6 a b * D.lag ((b + d) % 64)

/-- The lane weight `wb0[i] = zk[y] (g_k + g_((k+3) mod 5) + [k = 1] d_1^2)`, for lane `i = k + 5 y`. -/
def wb0 (i : ℕ) : E :=
  B.zk (i / 5) * (B.g (i % 5) + B.g ((i % 5 + 3) % 5) + if i % 5 = 1 then B.d 1 ^ 2 else 0)

/-- The lane weight `wo[i] = zk[y] g_k`, for lane `i = k + 5 y`. -/
def wo (i : ℕ) : E := B.zk (i / 5) * B.g (i % 5)

/-- The lane weight `wb1[i] = eq(zy, y) qa_k d_k`, for lane `i = k + 5 y`. Here `qa = (a_1 + a_3, a_2 + a_3, a_0 + a_2,
a_1, a_0)` is formed from the coins `al`. -/
def wb1 (i : ℕ) : E :=
  eqv 5 D.zy (i / 5) * [D.al 1 + D.al 3, D.al 2 + D.al 3, D.al 0 + D.al 2, D.al 1, D.al 0].getD (i % 5) 0 *
    B.d (i % 5)

/-- The lane weights `w` pulled back through one Keccak round and weighed by `wb` after pi. With `cs[x] = sum_y w[x + 5
y]`, lane `i` gets `Cr_a(RHO[i]) (w[i] + cs[(x+4) mod 5]) + Cr_a(RHO[i] + 1) cs[(x+1) mod 5]`, where `x = i mod 5`.
The result sums these over `i < 25`, each times `wb[pi(i)]`, and so gives `S0_a(w)` or `S1_a(w)`. -/
def pulled (wb : ℕ → E) (a w : ℕ → E) : E :=
  let cs := fun x => ∑ y ∈ range 5, w (x + 5 * y)
  ∑ i ∈ range 25, (cr D a (rotOf i) * (w i + cs ((i % 5 + 4) % 5)) +
    cr D a (rotOf i + 1) * cs ((i % 5 + 1) % 5)) * wb (dst i)

/-- The closed form `RR` at the point `p = (pj, ps)`, where `ps` starts at coordinate 13 and `el` is the `eq` table of
`p[8..13]`. The sums over `SH` pair `eq(q, t)` with `eq(p[0..8], t - 1)` for `t = 24 u + j`, `u < 10` and `1 <= j <
24`. The sum over `SM` pairs `eq(rt, t)` with `eq(p[0..8], t)` for `j < 24`. -/
def rr (p : ℕ → E) : E :=
  let ps := drop 13 p
  let el := eqv 5 (drop 8 p)
  let sh := fun q => ∑ u ∈ range 10, ∑ j ∈ Ico 1 24, eqv 8 q (24 * u + j) * eqv 8 p (24 * u + j - 1)
  D.al 4 * (pulled D B.wb0 ps el * sh D.rt + (∑ l ∈ range 25, el l * B.wo l) * cr D ps 0 *
    ∑ u ∈ range 10, ∑ j ∈ range 24, eqv 8 D.rt (24 * u + j) * eqv 8 p (24 * u + j)) +
  pulled D (B.wb1 D) ps el * sh D.zt

/-- The constant part `Kr = a_4 wo[0] sum_(u<10, j<24) eq(rt, 24 u + j) sum_b lag[b]`. The inner sum runs over the set
bits `b` of round constant `j` of Keccak-f. -/
def kr : E :=
  D.al 4 * B.wo 0 * ∑ u ∈ range 10, ∑ j ∈ range 24, eqv 8 D.rt (24 * u + j) *
    ∑ b ∈ range 64, if (RC.getD j 0).getLsbD b then D.lag b else 0

/-- The row weight `wrow` at `zc = (b', c, idx)`: `b'` is coordinates 0 to 5, `c` is coordinate 6, and `idx` starts at
coordinate 7. It is `(1 + c) gen + c (a_4 S0_b'(elo) B0 + S1_b'(elo) B1)`, with `ax = g_1` and the selectors, `yb`,
`Qk`, `Bk` and `elo` read from `idx` as in section 8 of specs/aggregate-inner-proof.md. -/
def wrow (zc : ℕ → E) : E :=
  let idx := drop 7 zc
  let sel := eqv 3 idx
  let yb := eqv 4 (drop 3 idx)
  let Q := fun q => ∑ t ∈ range 64, eqv 6 (drop 7 idx) t * eqv 8 q t
  let U := fun q => ∑ u ∈ range 10, eqv 8 (drop 5 idx) u * eqv 8 q (24 * u)
  (1 + zc 6) * (cr D zc 0 *
    (D.al 4 * (sel 2 + B.g 1 * sel 5) * (∑ y ∈ range 16, yb y * B.zk (16 + y)) * Q D.rt +
      (D.al 0 * sel 0 + D.al 1 * sel 1 + B.g 1 * D.al 2 * sel 3 + D.al 3 * sel 4) *
        (∑ y ∈ range 16, yb y * eqv 5 D.zy (16 + y)) * Q D.zt)) +
  zc 6 * (D.al 4 * pulled D B.wb0 zc (eqv 5 idx) * U D.rt + pulled D (B.wb1 D) zc (eqv 5 idx) * U D.zt)

/-- A link's weight in `known`, without its coin. It takes the extension of the link's weight table at bit point
`p[13..19]` and word point `p[0..logLen]`. It multiplies this by `eq` between `p[logLen..13]` and the matching bits of
7168, the first word of the plane block. -/
def linkWeight (logLen : ℕ) (l : Link E) (p : ℕ → E) : E :=
  (∑ b ∈ range 64, ∑ j ∈ range (2 ^ logLen), eqv 6 (drop 13 p) b * eqv logLen p j * l.wt b j) *
    ∏ k ∈ Ico logLen 13, if (7168 : ℕ).testBit k then p k else 1 + p k

/-- The first sample's weight in `known`, without its coin. It is `prod_(k<6) (1 + ps_k (1 + x^(2^k)))` times `eq(p1w,
pj)` on 13 coordinates, where `ps` starts at coordinate 13 of `p`. -/
def sampleWeight (p1w p : ℕ → E) : E :=
  (∏ k ∈ range 6, (1 + p (13 + k) * (1 + algebraMap K E B.x ^ 2 ^ k))) * eqPt 13 p1w p

end Bool8

/-- The extension at `zc = (b', c, idx)` of one message row `w` placed in the circuit table. Each of the 27 words `W_i`
contributes its bits at `b'`, times `eq(idx, pos_i)` and times `c` for a unit input or `1 + c` for the generic row.
The positions `pos_i` are inputs 8 to 16 of unit 0 for `i < 9`, inputs 0 to 16 of unit 1 for `9 <= i < 26`, and `c1`
of generic row 0 for `i = 26`. -/
def msgAt {E : Type} [Field E] (w : ℕ → W) (zc : ℕ → E) : E :=
  ∑ i ∈ range 27, (∑ b ∈ range 64, if (w i).getLsbD b then eqv 6 zc b else 0) *
    eqv 13 (drop 7 zc) (if i < 9 then 8 + i else if i < 26 then 32 + (i - 9) else 2) *
    if i < 26 then zc 6 else 1 + zc 6

section Listing
variable {K E : Type} [Field K] [Field E] [Algebra K E] [Fintype E]

/-- A run of rounds on the listed coordinates, in order. Each round reads a message from the prover, draws `x`, updates
the state by `step`, and sets that coordinate of the point to `x`. Every run in this module lists all coordinates that are read
later, so the point's starting values do not matter there. -/
noncomputable def boolRounds {M σ : Type} (step : ℕ → σ → M → E → σ) :
    List ℕ → σ × (ℕ → E) → Prot (σ × (ℕ → E))
  | [], st => ret st
  | k :: ks, st => send M fun m => draw E fun x =>
      boolRounds step ks (step k st.1 m x, Function.update st.2 k x)

/-- A round against a fixed point `r`: the claim becomes `claim + r_k d + x (d + e + x e)` for the message `(d, e)` and
the draw `x`. -/
def eqStep (r : ℕ → E) (k : ℕ) (claim : E) (m : E × E) (x : E) : E :=
  claim + r k * m.1 + x * (m.1 + m.2 + x * m.2)

/-- A plain round: the claim becomes `c0 + y (claim + c2 + y c2)` for the message `(c0, c2)` and the draw `y`. -/
def plainStep (_ : ℕ) (claim : E) (m : E × E) (y : E) : E := m.1 + y * (claim + m.2 + y * m.2)

/-- A cubic lane round: the claim becomes `c0 + x (claim + c2 + c3 + x (c2 + x c3))` for the message `(c0, c2, c3)` and
the draw `x`. -/
def laneStep (_ : ℕ) (claim : E) (m : E × E × E) (x : E) : E :=
  m.1 + x * (claim + m.2.1 + m.2.2 + x * (m.2.1 + x * m.2.2))

/-- The linear check and the closing rounds: it draws eight coins (a_0..a_5, then lw_0 and lw_1), runs 19 plain rounds for
p = (pj, ps) and reads `v`. It requires 1 <= s <= 2^n, adds (RR + known) v + sel e0 Kr to the claim, runs 20 plain
rounds for zc, reads Tv and Kv, and requires claim = wrow(zc) (v Tv + e0 (sel Kv + Mv)), where Mv is the sum over
slots j < 2^n of eq(zo, j) times `msgAt` of message row j at zc. It draws `lam` and returns the claim on the bits of
O1 at (zo, pj, ps) with value `v`, and the claim (zc, p, lam; (1 + lam) Tv + lam e0 Kv) on the circuit table. -/
noncomputable def Bool8.closing (B : Bool8 K E) (n lr0 : ℕ) (l₀ l₁ : Link E) (p1w : ℕ → E)
    (z : E) (rt zo zt zy : ℕ → E) (f : Fin 4 → E) (cb : E) (moved : Fin 3 → E) :
    Prot (PointClaim E × Leaving E) :=
  draw (Fin 8 → E) fun a =>
  let D : Drawn E := ⟨B.lag z, point a, rt, zt, zy⟩
  (boolRounds plainStep (List.range 19) (a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb +
    a 5 * moved 2 + (a 6 * moved 0 + a 7 * moved 1), 0)).bind fun s =>
  send E fun v =>
  let p := s.2
  let known := a 6 * Bool8.linkWeight 10 l₀ p + a 7 * Bool8.linkWeight 9 l₁ p +
    a 5 * B.sampleWeight p1w p
  let sel := ∑ j ∈ range B.s, eqv n zo j
  let e0 := eqv 19 p 0
  check (1 ≤ B.s ∧ B.s ≤ 2 ^ n) <|
  (boolRounds plainStep (List.range 20)
    (s.1 + (B.rr D p + known) * v + sel * e0 * B.kr D, 0)).bind fun t =>
  send (E × E) fun m =>
  check (t.1 = B.wrow D t.2 * (v * m.1 +
    e0 * (sel * m.2 + ∑ j ∈ range (2 ^ n), eqv n zo j * msgAt (B.msg j) t.2))) <|
  draw E fun lam =>
  ret (⟨drop lr0 p, drop 13 p, fun k => if k < n then zo k else p (k - n), v⟩,
    ⟨0, t.2, fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else lam,
      (1 + lam) * m.1 + lam * e0 * m.2⟩)

/-- The verifier of section 8 of specs/aggregate-inner-proof.md, given the links `l₀` and `l₁` and the sample (`p₁`,
`v₁`) of O1. It draws `ro` and `rt` (whose first coordinate is `r0`), reads `gs`, draws z and ub, runs the `n` slot
rounds, reads cb and three moved values, and tests these values against the links' slot points and p1s. It adds cb to
the claim, runs eight step rounds and five lane rounds, requires zk~(zy) (p_0 p_1 + p_2 p_3) = claim, and ends with
`closing`. -/
noncomputable def Bool8.boolean (B : Bool8 K E) (n lr0 : ℕ) (l₀ l₁ : Link E) (p₁ : ℕ → E) (v₁ : E) :
    Prot (PointClaim E × Leaving E) :=
  draw (Fin (n + 7) → E) fun r =>
  let ro := point r
  let rt := fun k => if k = 0 then B.r0 else ro (n + k - 1)
  send (Fin 63 → E) fun gs =>
  draw (E × (Fin 3 → E)) fun zu =>
  (boolRounds (fun k (c : E × E) (m : (E × E) × E × E) x => (eqStep ro k c.1 m.1 x, plainStep k c.2 m.2 x))
    (List.range n).reverse
    ((B.skip gs zu.1, zu.2 0 * l₀.val + zu.2 1 * l₁.val + zu.2 2 * v₁), ro)).bind fun s₁ =>
  send (E × (Fin 3 → E)) fun m =>
  check (s₁.1.2 = zu.2 0 * eqPt n l₀.pl s₁.2 * m.2 0 + zu.2 1 * eqPt n l₁.pl s₁.2 * m.2 1 +
    zu.2 2 * eqPt n p₁ s₁.2 * m.2 2) <|
  (boolRounds (eqStep rt) (List.range 8).reverse (s₁.1.1 + m.1, rt)).bind fun s₂ =>
  (boolRounds laneStep (List.range 5).reverse (s₂.1, 0)).bind fun s₃ =>
  send (Fin 4 → E) fun f =>
  check ((∑ y ∈ range 32, eqv 5 s₃.2 y * B.zk y) * (f 0 * f 1 + f 2 * f 3) = s₃.1) <|
  B.closing n lr0 l₀ l₁ (drop n p₁) zu.1 rt s₁.2 s₂.2 s₃.2 f m.1 m.2

end Listing

/-- The parts `P` take their Boolean half, their circuit predicate and their first table from `B`. That table has 20 row
bits and 20 column bits, and its entries are `slotTable E B.c`. -/
def Bool8.Fills {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
    (B : Bool8 K E) (P : Parts K E) : Prop :=
  P.boolean = B.boolean P.n P.lr0 ∧ P.Circuit = B.Circuit P.β P.n P.lr0 ∧
    P.data.rb 0 = 20 ∧ P.data.cb 0 = 20 ∧ P.data.tab 0 = slotTable E B.c

/-- Soundness of the Boolean half for one table. The fields `K` and `E` have characteristic 2, `P` has its layout, and `B`
satisfies `Ok` and `Fills`. The bound `κ₀` is at least 127 / |E| and at least (n + 7) / |E|. Then `P.BooleanOk κ₀`
holds. -/
def BoolStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (B : Bool8 K E) (κ₀ : ℚ),
    P.Layout → B.Ok P.β → B.Fills P → (127 : ℚ) / Fintype.card E ≤ κ₀ →
    ((P.n + 7 : ℕ) : ℚ) / Fintype.card E ≤ κ₀ → P.BooleanOk κ₀

/-- The control for the Boolean half: on a table that meets the circuit, true claims pass. Assume `P.Layout`, `Ok` and
`Fills`, 0 <= δ < 1, 1 <= s <= 2^n, and a table `a` that meets the circuit. Assume also two links that hold on `a`
with 10 and 9 word coordinates, and a true sample claim on the slot oracle. Then the Boolean half is not doomed at δ
for the outputs whose claim on group 0 and whose claim that leaves both hold. -/
def BoolLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (B : Bool8 K E) (δ : ℚ) (a : Tab K),
    P.Layout → B.Ok P.β → B.Fills P → 0 ≤ δ → δ < 1 → 1 ≤ B.s → B.s ≤ 2 ^ P.n → P.Circuit a →
    ∀ l₀ l₁ p v, l₀.Holds P.β P.n P.lr0 10 a → l₁.Holds P.β P.n P.lr0 9 a →
      Sample1 P.n P.lr0 p v a →
      ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.Holds P.data)
        (P.boolean l₀ l₁ p v)

/-- Let s <= 2^n, and let the message table hold the words `w` in rows below s and zeros above. Then the sum over rows j
of eq(zo, j) times `msgAt` of row j equals the sum of eq(zo, j) over j < s, times `msgAt w`. So with one message the
closing test takes its simpler form. -/
def OneMessageStmt : Prop :=
  ∀ (E : Type) [Field E] (n s : ℕ) (w : ℕ → W) (zo zc : ℕ → E), s ≤ 2 ^ n →
    ∑ j ∈ range (2 ^ n), eqv n zo j * msgAt (fun i => if j < s then w i else 0) zc =
      (∑ j ∈ range s, eqv n zo j) * msgAt w zc

/-- The fixed circuit `eachCirc` has the shape `Form`. Let `B` use that circuit, let `B.s` be 16 plus the count of set
bits of the bitmap with s <= 2^n, and let each set offset's slot hold in its message rows the words of that offset's
message. Then the circuit check `B.Circuit` on `a` gives the slot circuit `l.Circuit` on the words of `a`. -/
def SlotTieStmt : Prop :=
  Form eachCirc ∧
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (B : Bool8 K E) (l : Decode.InnerStmt) (n lr0 : ℕ) (a : Tab K),
    B.c = eachCirc → B.s = 16 + l.bm.card → B.s ≤ 2 ^ n →
    (∀ i ∈ l.bm, ∀ k < 27, B.msg (l.slot i) k = Slot.sw (l.M i) k) →
    B.Circuit β n lr0 a → l.Circuit (words β n lr0 a)

end Aggregate.Iop.Inner
