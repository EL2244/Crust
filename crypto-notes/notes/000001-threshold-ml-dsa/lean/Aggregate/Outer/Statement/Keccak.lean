import Common.Seal
import Aggregate.Outer.Statement.Layout
import Standards.Fips202
/-! # Keccak by layers: step 3 of the outer verifier

This module states items 5 and 6 of the constraint system in terms of the Keccak-p rounds of FIPS 202. Call banks
below `ly.nn` use a reduced input state and put no condition on output lanes 17 to 24, while later call banks follow
item 5 in full. The module defines the round forms of section 7.1 of specs/aggregate-proof-system.md, the top layer,
the five lower layers and the linear check, which together make `step3` over a finite field `E`. It ends with a
soundness statement for witnesses that break item 5 or 6, and a control statement for witnesses that meet them. Both
statements take `E` of characteristic 2. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

section Steps
variable {R : Type} [CommRing R]

/-- A Keccak state, with entry `A x y z` at column `x`, row `y` and bit `z`. Indices `x` and `y` are read modulo 5 and `z`
modulo 64. On bits, addition is XOR and multiplication is AND. -/
abbrev State (R : Type) := Fin 5 → Fin 5 → Fin 64 → R

/-- The lane number x + 5 y of column `x` and row `y`. -/
def lane (x y : Fin 5) : ℕ := x + 5 * y

/-- Bit `z` of the constant word `w`, as 1 or 0 in the ring `R`. -/
def bitOf (w : ℕ) (z : Fin 64) : R := if w.testBit z then 1 else 0

/-- The rotation offsets of FIPS 202, Table 2, reduced modulo 64, for the lane of column `x` and row `y`. The table is
written row by row, one row for each `y`. -/
def RHO (x y : Fin 5) : Fin 64 :=
  ![![0, 1, 62, 28, 27], ![36, 44, 6, 55, 20], ![3, 10, 43, 25, 39], ![41, 45, 15, 21, 8],
    ![18, 2, 61, 56, 14]] y x

/-- The 24 round constants of Keccak-f[1600], from round 0 to round 23. -/
def RC : List ℕ :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
   0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
   0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The constant RC(j, i) of round 12 + 6 j + i. It is 0 past the end of `RC`. -/
def rc (j i : ℕ) : ℕ := RC.getD (12 + 6 * j + i) 0

/-- Half `j` of the permutation on bits: rounds 12 + 6 j to 17 + 6 j of FIPS 202 in note 000014. The two halves make
KECCAK-p[1600, 12]. -/
@[irreducible] def half (j : ℕ) (A : State (ZMod 2)) : State (ZMod 2) := Seal.wrap <| fun x y z =>
  if ((List.range 6).foldl (fun B i => Standards.Fips202.Rnd (b := 1600) B (12 + 6 * j + i : ℕ))
    (Standards.Fips202.array fun x y z => A x y z = 1))[x][y][z] then 1 else 0

end Steps

section Relation
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  (ly : Layout) (W : ℕ → K)

/-- Bit `z` of column `c` of instance `n` in the witness `W`. The word sits at logical address c + 64 n, which `ly.phys`
turns into its physical address. The basis `β` reads the word as bits. -/
noncomputable def word (n c : ℕ) (z : Fin 64) : ZMod 2 := bit β (W (ly.phys (c + 64 * n))) z

/-- In the input state of instance `n` in call bank `b`, lanes below 16 are the columns of the same number and lane 16 is
zero. In banks from `ly.nn` on, lane l from 17 to 24 is column l - 1. In banks below `ly.nn`, lane 23 is column 22 and
the other lanes from 17 on are zero. -/
noncomputable def sIn (b n : ℕ) : State (ZMod 2) := fun x y z =>
  if lane x y < 16 then word β ly W n (lane x y) z
  else if ly.nn ≤ b ∧ 17 ≤ lane x y then word β ly W n (lane x y - 1) z
  else if lane x y = 23 then word β ly W n 22 z else 0

/-- The middle state that the witness holds for instance `n` has column 24 + l as lane l. `UnitOk` requires it to be the
state after six rounds. -/
noncomputable def middle (n : ℕ) : State (ZMod 2) := fun x y z => word β ly W n (24 + lane x y) z

/-- Instance `n` of call bank `b` computes one call of the permutation. The six rounds of half 0 map `sIn` to `middle`,
and the six rounds of half 1 map `middle` to a state whose lanes l < 7 are columns 49 + l. In banks from `ly.nn` on,
lanes 17 to 24 of that state are also columns 39 + l. -/
def UnitOk (b n : ℕ) : Prop :=
  half 0 (sIn β ly W b n) = middle β ly W n ∧ ∀ x y,
    (lane x y < 7 → half 1 (middle β ly W n) x y = word β ly W n (49 + lane x y)) ∧
    (ly.nn ≤ b → 17 ≤ lane x y → half 1 (middle β ly W n) x y = word β ly W n (39 + lane x y))

/-- Instance `n` of an AND bank satisfies item 6 of the constraint system. For each y < 8, column 16 + y is column y AND
column 8 + y, bit by bit. -/
def AndOk (n : ℕ) : Prop :=
  ∀ y < 8, ∀ z, word β ly W n (16 + y) z = word β ly W n y z * word β ly W n (8 + y) z

/-- Items 5 and 6 of the constraint system hold for `W`. For each u < 2^`ly.lu`, instance u + 2^`ly.lu` b meets `UnitOk`
in every call bank b < `ly.nb`. It meets `AndOk` in every AND bank b with `ly.nb` <= b < `ly.nb` + `ly.na`. -/
def Item5 : Prop :=
  ∀ u < 2 ^ ly.lu, (∀ b < ly.nb, UnitOk β ly W b (u + 2 ^ ly.lu * b)) ∧
    ∀ b, ly.nb ≤ b → b < ly.nb + ly.na → AndOk β ly W (u + 2 ^ ly.lu * b)

end Relation

variable {E : Type} [Field E] [Fintype E]

/-- The round form Cubic. It reads c0, c2 and c3, passes the nonce test of Pow(3), and draws r. It returns the new claim
c0 + r (claim + (r + 1)(c2 + (r + 1) c3)) together with r. -/
noncomputable def cubic (claim : E) : Prot (E × E) :=
  send (E × E × E) fun c => ground (powG 3) E fun r =>
    ret (c.1 + r * (claim + (r + 1) * (c.2.1 + (r + 1) * c.2.2)), r)

/-- The round form Eq_n with offset `o`. It reads h_1 to h_n, passes the nonce test of Pow(n), and draws r. It returns the
claim plus o (h_1 + ... + h_n) plus the sum of r^i h_i, together with r. -/
noncomputable def eqRound (n : ℕ) (o claim : E) : Prot (E × E) :=
  send (Fin n → E) fun h => ground (powG n) E fun r =>
    ret (claim + o * ∑ i, h i + ∑ i : Fin n, r ^ (i.1 + 1) * h i, r)

/-- The round form Close with lane weights `w`. It reads B_0 to B_4, passes the nonce test of Pow(5), and draws eta. It
adds the sum of w_x (B_x + B_(x+2) + B_(x+1) B_(x+2)) and the sum of eta^(x+1) B_x to the claim, and returns the new
claim and eta. -/
noncomputable def close (w : Fin 5 → E) (claim : E) : Prot (E × E) :=
  send (Fin 5 → E) fun B => ground (powG 5) E fun η =>
    ret (claim + ∑ x, w x * (B x + B (x + 2) + B (x + 1) * B (x + 2)) +
      ∑ x : Fin 5, η ^ (x.1 + 1) * B x, η)

/-- One round of the linear check. It reads c0 and c2, passes the nonce test of Pow(2), and draws r. It returns c0 + r
(claim + c2 + r c2) together with r. -/
noncomputable def column (claim : E) : Prot (E × E) :=
  send (E × E) fun c => ground (powG 2) E fun r => ret (c.1 + r * (claim + c.2 + r * c.2), r)

/-- Runs `round k` for k = 0 up to n - 1 and passes each new claim to the next round. It returns the last claim and a
point whose coordinate k is the challenge of round k. All other coordinates of the point are zero. -/
noncomputable def rounds (round : ℕ → E → Prot (E × E)) (claim : E) : ℕ → Prot (E × (ℕ → E))
  | 0 => ret (claim, 0)
  | n + 1 => (rounds round claim n).bind fun o => (round n o.1).bind fun d =>
      ret (d.1, Function.update o.2 n d.2)

/-- The weight pl_y = eq(r[6..9], y) of row `y` at the coordinates of `r` on y. -/
def pl (r : ℕ → E) (y : ℕ) : E := eqv 3 (fun b => r (6 + b)) y

/-- The coordinate of `r` on instance bit u_i in the round order u_3, ..., j, bk_0, ..., u_0, u_1, u_2, which starts at
index 9. Bits u_0 to u_2 come after j and the `ly.lf` bank bits. -/
def onU (ly : Layout) (r : ℕ → E) (i : ℕ) : E :=
  r (9 + if i < 3 then ly.lu - 2 + ly.lf + i else i - 3)

/-- The coordinate of `r` on the half j, at index 9 + `ly.lu` - 3 in the round order. -/
def onJ (ly : Layout) (r : ℕ → E) : E := r (9 + (ly.lu - 3))

/-- The coordinate of `r` on bank bit bk_i, at index 9 + `ly.lu` - 2 + i in the round order. -/
def onB (ly : Layout) (r : ℕ → E) (i : ℕ) : E := r (9 + (ly.lu - 2 + i))

/-- The banks of each bank class, as half-open ranges. Class 0 holds the call banks below `ly.nn`, and class 1 holds the
call banks b with `ly.nn` <= b < `ly.nb`. Class 2 holds the AND banks b with `ly.nb` <= b < `ly.nb` + `ly.na`, and
every other class holds the free banks from `ly.nb` + `ly.na` up to, but below, 2^`ly.lf`. -/
def banks (ly : Layout) : ℕ → Finset ℕ
  | 0 => range ly.nn
  | 1 => Ico ly.nn ly.nb
  | 2 => Ico ly.nb (ly.nb + ly.na)
  | _ => Ico (ly.nb + ly.na) (2 ^ ly.lf)

/-- A word carried down to the linear check, as a triple (kind, source, coefficient). The kind is 4 j + cl for half j and
bank class cl. The source is a column (`inl`) or a constant word (`inr`). -/
abbrev Carried (E : Type) := ℕ × (ℕ ⊕ ℕ) × E

/-- What a layer hands on. The field `claim` holds the running claim, `η` the challenge of the layer's Close, `r` its
point, and `car` the list of carried words. -/
structure Form (E : Type) where
  (claim η : E)
  r : ℕ → E
  car : List (Carried E)

/-- The carried round constants of round `i`, all with coefficient `c`. Constant RC(0, i) is carried for kinds 0 and 1,
and RC(1, i) for kinds 4 and 5. -/
def constants (i : ℕ) (c : E) : List (Carried E) :=
  [(0, .inr (rc 0 i), c), (1, .inr (rc 0 i), c), (4, .inr (rc 1 i), c), (5, .inr (rc 1 i), c)]

/-- The lane weight w_x of the top layer at point `r`. It is zeta^x (1 + rj (pl_2 + pl_3 + pl_4 + CA pl_4)) for x < 2, and
zeta^x (1 + rj (pl_1 + pl_2 + pl_3 + pl_4 + CA (pl_3 + pl_4))) otherwise. Here CA sums eq(rb, bk) over the call banks
of class 1. -/
def topWeight (ly : Layout) (ζ : E) (r : ℕ → E) (x : Fin 5) : E :=
  let Ab := ∑ b ∈ banks ly 1, eqv ly.lf (onB ly r) b
  ζ ^ x.1 * if x.1 < 2 then 1 + onJ ly r * (pl r 2 + pl r 3 + pl r 4 + Ab * pl r 4)
    else 1 + onJ ly r * (pl r 1 + pl r 2 + pl r 3 + pl r 4 + Ab * (pl r 3 + pl r 4))

/-- The carried words of origin 5 always end with the constants of round 5 at coefficient w_0 pl_0. With cw_l = w_x pl_y
for lane l = x + 5 y, they hold at coefficient cw_l column 24 + l for kinds 0 and 1, column 49 + l for kinds 4 and 5
when l < 7, and column 39 + l for kind 5 alone when l is at least 17. When `ly.na` is positive, kind 2 carries columns
y, 8 + y and 16 + y for y < 8 at (w_1 + w_4 + eta^2) pl_y, (w_0 + w_2 + eta^3) pl_y and w_0 pl_y. -/
def topCarried (ly : Layout) (w : Fin 5 → E) (η : E) (r : ℕ → E) : List (Carried E) :=
  ((List.finRange 5).flatMap fun y => (List.finRange 5).flatMap fun x =>
    let l := lane x y
    let cw := w x * pl r y
    [(0, .inl (24 + l), cw), (1, .inl (24 + l), cw)] ++
    (if l < 7 then [(4, .inl (49 + l), cw), (5, .inl (49 + l), cw)] else []) ++
    (if 17 ≤ l then [(5, .inl (39 + l), cw)] else [])) ++
  (if 0 < ly.na then (List.range 8).flatMap fun y =>
    [(2, .inl y, (w 1 + w 4 + η ^ 2) * pl r y), (2, .inl (8 + y), (w 0 + w 2 + η ^ 3) * pl r y),
      (2, .inl (16 + y), w 0 * pl r y)] else []) ++
  constants 5 (w 0 * pl r 0)

/-- The top layer passes the nonce test of Pow(13 + fv) and draws zeta and the 9 + fv coordinates of r0, with fv =
`ly.fv`. From claim 0 it runs the rounds Eq_n(r0_k), with n = 3 on the y, j and bank coordinates and n = 2 on the
others, and then Close with `topWeight`. It returns the resulting `Form` with the carried words of `topCarried`. -/
noncomputable def top (ly : Layout) : Prot (Form E) :=
  ground (powG (13 + ly.fv)) (E × (Fin (9 + ly.fv) → E)) fun d =>
    (rounds (fun k => eqRound
      (if (6 ≤ k ∧ k < 9) ∨ (9 + (ly.lu - 3) ≤ k ∧ k < 9 + (ly.lu - 2 + ly.lf)) then 3 else 2)
      (if h : k < 9 + ly.fv then d.2 ⟨k, h⟩ else 0)) 0 (9 + ly.fv)).bind fun o =>
    (close (topWeight ly d.1 o.2) o.1).bind fun c =>
    ret ⟨c.1, c.2, o.2, topCarried ly (topWeight ly d.1 o.2) c.2 o.2⟩

/-- This is the weight g at lane pi(l) for l = x + 5 y, where g_(x'+5y') = eta^(x'+1) pl_y' and pi(l) = y + 5 ((2 x + 3 y)
mod 5). It equals eta^(y+1) times `pl` of the point `f.r` at (2 x + 3 y) mod 5, with eta = `f.η`. -/
def gamPi (f : Form E) (x y : Fin 5) : E := f.η ^ (y.1 + 1) * pl f.r (2 * x + 3 * y : Fin 5)

/-- The sum over z of eq(rz, z + d) s_z, where rz is the first six coordinates of the layer's point. With s_z = eq(rz', z)
it is R(d), and with the slices s_z it is Rs(d). -/
def shifted (f : Form E) (s : Fin 64 → E) (d : Fin 64) : E := ∑ z, eqv 6 f.r (z + d : Fin 64) * s z

/-- The term Ga_l = g_pi(l) Rs(RHO[l]) for lane l = x + 5 y. -/
def Ga (f : Form E) (s : Fin 64 → E) (x y : Fin 5) : E := gamPi f x y * shifted f s (RHO x y)

/-- The term Gb_l = g_pi(l) Rs(RHO[l] + 1) for lane l = x + 5 y. -/
def Gb (f : Form E) (s : Fin 64 → E) (x y : Fin 5) : E := gamPi f x y * shifted f s (RHO x y + 1)

/-- The lane weight w_x of a lower layer, whose new point is `r`. It sums over y < 5 the terms pl'_y g_pi(l0) R(RHO[l0]),
ps g_pi(l1) R(RHO[l1]) and ps g_pi(l4) R(RHO[l4] + 1). Here l0, l1 and l4 are the lanes of columns x, x + 1 and x + 4
in row y, and ps = pl'_0 + ... + pl'_4. -/
def lowWeight (f : Form E) (r : ℕ → E) (x : Fin 5) : E :=
  let s : Fin 64 → E := fun z => eqv 6 r z
  let ps := ∑ y ∈ range 5, pl r y
  ∑ y : Fin 5, (pl r y * Ga f s x y + ps * Ga f s (x + 1) y + ps * Gb f s (x + 4) y)

/-- Lower layer `i` runs nine Cubic rounds, then Eq_2(rt_k) on each of the `ly.fv` old coordinates of the front row, and
then Close with `lowWeight`. It multiplies the coefficient of every older carried word by kf_i = pl'_0 R(0). It then
appends the constants of round `i` at coefficient w_0 pl'_0. -/
noncomputable def lower (ly : Layout) (i : ℕ) (f : Form E) : Prot (Form E) :=
  (rounds (fun k => if k < 9 then cubic else eqRound 2 (f.r k)) f.claim (9 + ly.fv)).bind fun o =>
  (close (lowWeight f o.2) o.1).bind fun c =>
  let kf := pl o.2 0 * shifted f (fun z => eqv 6 o.2 z) 0
  ret ⟨c.1, c.2, o.2, (f.car.map fun e => (e.1, e.2.1, e.2.2 * kf)) ++
    constants i (lowWeight f o.2 0 * pl o.2 0)⟩

/-- This gives the column that holds lane `l` of the input state of a half for kind `k`, if there is one. Kinds 0 and 1
map lanes below 16 to themselves, kind 0 maps lane 23 to column 22, and kind 1 maps each lane l from 17 on to column l
- 1. Kinds 4 and 5 map lane l to column 24 + l, and every other case gives none. -/
def laneColumn (k l : ℕ) : Option ℕ :=
  if k = 0 then (if l < 16 then some l else if l = 23 then some 22 else none)
  else if k = 1 then (if l < 16 then some l else if 17 ≤ l then some (l - 1) else none)
  else if k = 4 ∨ k = 5 then some (24 + l) else none

/-- The weight eq(rj, j) of the half j = k / 4 of kind `k`. It is rj when k / 4 = 1 and 1 + rj otherwise. -/
def jf (ly : Layout) (f : Form E) (k : ℕ) : E := if k / 4 = 1 then onJ ly f.r else 1 + onJ ly f.r

/-- The part of the linear check that the verifier computes itself. It sums over the carried constants of kind k the
product of `jf`, the sum of eq(rb, bk) over the banks of class k mod 4, the coefficient, and the sum over z of eq(rz,
z) times bit z of the constant. -/
def known (ly : Layout) (f : Form E) : E :=
  (f.car.map fun e => jf ly f e.1 * (∑ b ∈ banks ly (e.1 % 4), eqv ly.lf (onB ly f.r) b) *
    e.2.1.elim (fun _ => 0) fun w => e.2.2 * ∑ z : Fin 64, eqv 6 f.r z * bitOf w z).sum

/-- The weight qb of kind `k` at the column-round point `p`. It is `jf` times the sum, over the banks bk of class k mod 4,
of eq(rb, bk) eq(sb, bk). Here sb = p[6..], and the product over the `ly.lf` bits is written out for characteristic 2. -/
def qb (ly : Layout) (f : Form E) (p : ℕ → E) (k : ℕ) : E :=
  jf ly f k * ∑ b ∈ banks ly (k % 4), ∏ i ∈ range ly.lf,
    if b.testBit i then onB ly f.r i * p (6 + i) else (1 + onB ly f.r i) * (1 + p (6 + i))

/-- The left side of the final test of the linear check. It is the sum over lanes l of V_l Wt_l, plus Rs(0) times the sum
over carried columns of qb coef eq(rc, column). V_l sums qb eq(rc, c) over kinds 0, 1, 4 and 5, where c is the column
of lane l under `laneColumn`. -/
def lastSum (ly : Layout) (f : Form E) (p : ℕ → E) (s : Fin 64 → E) : E :=
  ∑ x, ∑ y, (([0, 1, 4, 5].map fun k =>
      (laneColumn k (lane x y)).elim 0 fun c => qb ly f p k * eqv 6 p c).sum *
    (Ga f s x y + ∑ y', (Ga f s (x + 1) y' + Gb f s (x + 4) y'))) +
  shifted f s 0 *
    (f.car.map fun e => e.2.1.elim (fun c => qb ly f p e.1 * e.2.2 * eqv 6 p c) fun _ => 0).sum

/-- The linear check adds `known` to the claim, runs 6 + `ly.lf` rounds of `column`, and reads the 64 slices `s`. It
requires `lastSum` to equal the claim left by these rounds. It returns `s` and the point rp, made of the instance
coordinates ru, then rc || sb from the column rounds, then zeros. -/
noncomputable def lincheck (ly : Layout) (f : Form E) : Prot ((ℕ → E) × (Fin 64 → E)) :=
  (rounds (fun _ => column) (f.claim + known ly f) (6 + ly.lf)).bind fun o =>
  send (Fin 64 → E) fun s => check (lastSum ly f o.2 s = o.1) <|
  ret (fun i => if i < ly.lu then onU ly f.r i else if i < ly.lu + 6 + ly.lf then o.2 (i - ly.lu)
    else 0, s)

/-- Step 3 of the outer verifier. It runs the top layer, then the lower layers for i = 4 down to 0, then the linear check.
It returns the point rp and the slices s_0 to s_63. -/
noncomputable def step3 (ly : Layout) : Prot ((ℕ → E) × (Fin 64 → E)) :=
  ([4, 3, 2, 1, 0].foldl (fun p i => p.bind (lower ly i)) (top ly)).bind (lincheck ly)

/-- The tests that the layout must pass. It requires `ly.lu` at least 4, at least one call or AND bank, `ly.mu` at most
29, `ly.lu` + 6 at most `ly.mu`, and `ly.nn` at most `ly.nb`. It also requires `ly.nb` + `ly.na` at most 2^(`ly.mu` -
6 - `ly.lu`). -/
def Fits (ly : Layout) : Prop :=
  4 ≤ ly.lu ∧ 1 ≤ ly.nb + ly.na ∧ ly.mu ≤ 29 ∧ ly.lu + 6 ≤ ly.mu ∧ ly.nn ≤ ly.nb ∧
    ly.nb + ly.na ≤ 2 ^ (ly.mu - 6 - ly.lu)

/-- Soundness of step 3 for a field `E` of characteristic 2. Take a layout that passes `Fits`, a bound κ at least the pass
chance of Pow(1) over the size of `E`, and a witness `W` that breaks `Item5`. It claims that `step3` is `Doomed` at
error κ for the target `Slices β ly.mu W`. So step 3 refuses or hands on false slices unless some round leaves doom,
and each round does so with chance at most κ. -/
def LayersStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (ly : Layout) (κ : ℚ) (W : ℕ → K),
    Fits ly → pass (powG 1) / Fintype.card E ≤ κ → ¬ Item5 β ly W →
    Doomed (ENNReal.ofReal κ) (fun o => Slices β ly.mu W o.1 o.2) (step3 (E := E) ly)

/-- A control for `LayersStmt`, since a step that refuses every proof would also be sound. Take a layout that passes
`Fits`, a witness `W` that meets `Item5`, and δ from 0 up to, but below, the pass chance of Pow(13 + fv). It claims
that `step3` is not `Doomed` at δ for the same target `Slices β ly.mu W`. -/
def LayersCompleteStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (ly : Layout) (δ : ℚ) (W : ℕ → K),
    Fits ly → 0 ≤ δ → δ < pass (powG (13 + ly.fv)) → Item5 β ly W →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => Slices β ly.mu W o.1 o.2) (step3 (E := E) ly)

end Aggregate.Iop.Keccak
