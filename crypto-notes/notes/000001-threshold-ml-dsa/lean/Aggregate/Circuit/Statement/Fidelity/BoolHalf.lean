import Aggregate.Circuit.Statement.Fidelity.Gadgets
import Aggregate.Circuit.Statement.Fidelity.Transcript
/-! # The inner proof's Boolean half and closing rounds as circuit rows

This module records, as rows of the outer circuit, the inner verifier of section 8 of specs/aggregate-inner-proof.md.
It covers the zerocheck with its univariate skip, the linear check and the closing rounds, and it stops where the
opening of section 9 begins. Each recording makes its rows in a fixed order. The slot circuit has 8 bits of steps, 13
bits of words and 10 calls of the permutation, each of 24 rounds. The module imports no library, so that it can run on
machine words. -/

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Fidelity.Transcript

/-- The field constants of section 8 of specs/aggregate-inner-proof.md, as coefficients of type `R`. `A` is the root al of the byte
field, `t1` and `t2` are cb_8 and cb_16, and `r0` is t3 / (1 + t3). `step k` is the constant that scales the subspace
polynomial of level k + 1 on the skip domain, and `d k` is the constant d_k. -/
structure Cn (R : Type) where
  (A t1 t2 r0 : R)
  (step d : Nat → R)

variable {R : Type} [Add R] [Mul R] (O : Ops R) (lb : R → Nat → R) (C : Cn R)

/-- The constants of `Cn`, fixed as 64-bit words through `O.ck`. It lists `A`, `t1` = cb_8, `t2` = cb_16, `r0`, six step
constants and five values d_k. Indices past these lists give 0. -/
def words : Cn R :=
  ⟨O.ck 0x033ce8beddc8a656, O.ck 0x4087b8cbb37a32ec, O.ck 16820830284098177968,
    O.ck 11390254567257268196,
    fun k => O.ck ([5313623929546259084, 17410004451884903872, 6840247247740520325,
      18174738647891815068, 6695336625821358735, 909273441170553856].getD k 0),
    fun k => O.ck ([909273441170553857, 233317187178767958, 1846737356058583256,
      5847396588373319944, 1].getD k 0)⟩

/-- The power a^n, computed as a product of n factors a that starts from the constant 1. -/
def pw (a : R) : Nat → R
  | 0 => O.ck 1
  | n + 1 => pw a n * a

/-- The map f8 of section 8 of specs/aggregate-inner-proof.md. It returns the sum of `A`^i over the set bits i < 8 of the byte `v`. -/
def f8 (v : Nat) : R :=
  (List.range 8).foldl (fun s i => if v.testBit i then s + pw O C.A i else s) (O.ck 0)

/-- The value of the subspace polynomial of level k on the skip domain at the point f8(z). Level 0 is f8(z), and level k +
1 is (w^2 + w) times `step k`, where w is the value at level k. -/
def whatC : Nat → Nat → R
  | 0, z => f8 O C z
  | k + 1, z => let w := whatC k z; (w * w + w) * C.step k

/-- The twist tw(y) of section 8 of specs/aggregate-inner-proof.md. It equals t1^(bit 0 of y) times t2^(bit 1 of y). -/
def tw (y : Nat) : R := pw O C.t1 (y % 2) * pw O C.t2 (y / 2 % 2)

/-- The table zk of section 8 of specs/aggregate-inner-proof.md. It gives tw(y) for y < 4, f8(0x20) + f8(0x08) t1 at 4, and `O.y 1` times
tw(a) f8(4^b) at 16 + 4 a + b for a, b < 4. All other entries are 0. -/
def zk (y : Nat) : R :=
  if y < 4 then tw O C y else if y = 4 then f8 O C 0x20 + f8 O C 0x08 * C.t1
  else if 16 ≤ y ∧ y < 32 then O.y 1 * tw O C ((y - 16) / 4) * f8 O C (4 ^ (y % 4)) else O.ck 0

/-- The constant g_k = f8(2^k), computed as `A`^k. -/
def g (k : Nat) : R := pw O C.A k

/-- The lane weight wb0 of section 8 of specs/aggregate-inner-proof.md, for lane i = k + 5 y. It equals zk[y] (g_k + g_((k+3) mod 5)),
with d_1^2 added inside the bracket when k = 1. -/
def wb0 (i : Nat) : R :=
  zk O C (i / 5) * (g O C (i % 5) + g O C ((i % 5 + 3) % 5) + if i % 5 = 1 then C.d 1 * C.d 1 else O.ck 0)

/-- The lane weight wo of section 8 of specs/aggregate-inner-proof.md. For lane i = k + 5 y it equals zk[y] g_k. -/
def wo (i : Nat) : R := zk O C (i / 5) * g O C (i % 5)

/-- The rotation RHO of Keccak lane i, for i < 25. Indices past the list give 0. -/
def rho (i : Nat) : Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14].getD i 0

/-- The lane permutation pi of Keccak. Lane x + 5 y goes to y + 5 ((2 x + 3 y) mod 5). -/
def dst (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- The 24 round constants of Keccak-f, in round order. -/
def rc : List Nat :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- Entry i of a list of linear forms. An index past the end gives the empty form, which is zero. -/
abbrev nth (l : List (Lc R)) (i : Nat) : Lc R := l.getD i []

/-- Records the values of the subspace polynomials at a point, starting from the form `w` at the first level. For each
level k in `ks`, it records a square and passes (w^2 + w) `step k` to the next level. The result lists `w` and every
later value. -/
def whatFrom (w : Lc R) : List Nat → M R (List (Lc R))
  | [] => pure [w]
  | k :: ks => do
    let s ← sq O w
    let r ← whatFrom (scale O (add O s w) (C.step k)) ks
    pure (w :: r)

/-- The seven values What_0 to What_6 of the subspace polynomials at the challenge `z`. It calls `whatFrom` on levels 0 to
5. -/
def whatAt (z : Lc R) : M R (List (Lc R)) := whatFrom O C z (List.range 6)

/-- The fold factor What_k + 1 + what[k][z]. What_k is entry k of the recorded list `w`, and what[k][z] is the constant
`whatC k z`. -/
def side (w : List (Lc R)) (k z : Nat) : Lc R := add O (nth w k) (cst O (O.ck 1 + whatC O C k z))

/-- Records G(z) for the univariate skip of section 8 of specs/aggregate-inner-proof.md. G has degree at most 126, vanishes on f8(0..64),
and takes the value gs[k] at f8(64 + k). The code requires 63 values, appends their sum as a 64th value, folds the 64
values in six rounds with the factors `side`, and multiplies the result by What_6. -/
def skipEval (gs w : List (Lc R)) : M R (Lc R) := do
  let s ← dot O gs (gs.map fun _ => one O)
  need (gs.length == 63)
  let v ← turns (fun p k => each O (List.range (p.length / 2)) fun h => do
    let t ← mul O (side O C w k (64 + h * 2 ^ (k + 1))) (add O (nth p (2 * h)) (nth p (2 * h + 1)))
    pure (add O (nth p (2 * h + 1)) t)) (List.range 6) (gs ++ [s])
  mul O (nth v 0) (nth w 6)

/-- Records the 64 Lagrange weights lag at z of the points f8(0..64). It starts from the two factors of level 5 and splits
each weight in two at every level from 4 down to 0. Each split costs one multiplication. -/
def lagrangeFrom (w : List (Lc R)) : M R (List (Lc R)) :=
  turns (fun q k => do
    let lo ← each O (List.range q.length) fun h => mul O (nth q h) (side O C w k (h * 2 ^ (k + 1)))
    pure ((List.zipWith (fun l x => [l, add O l x]) lo q).flatten))
    [4, 3, 2, 1, 0] [side O C w 5 0, side O C w 5 32]

/-- The Lagrange weights of `lagrangeFrom`, with each weight of odd index passed through `fix`. Weights of even index stay
as they are. -/
def lagFixed (w : List (Lc R)) : M R (List (Lc R)) := do
  let lag ← lagrangeFrom O C w
  let fixed ← each O (List.range (lag.length / 2)) fun h => fix O (nth lag (2 * h + 1))
  pure ((List.range lag.length).map fun i => if i % 2 = 0 then nth lag i else nth fixed (i / 2))

/-- Records the multilinear extension of zk at the point `zy` of five coordinates. The first coordinate interpolates pairs
of entries of zk. The other four fold the 16 results by linear interpolation. -/
def zkAt (zy : List (Lc R)) : M R (Lc R) := do
  let t ← turns (fun p r => each O (List.range (p.length / 2)) fun h =>
      lerp O (nth p (2 * h)) (nth p (2 * h + 1)) r) zy.tail
    ((List.range 16).map fun h =>
      add O (cst O (zk O C (2 * h))) (scale O (nth zy 0) (zk O C (2 * h) + zk O C (2 * h + 1))))
  pure (nth t 0)

/-- Records the sum of eq(r, x) over the integers x below b, where `bits` are the binary digits of b, lowest first. It
scans the digits from the top down. A coordinate missing from `r` counts as zero. -/
def selector (r bits : List (Lc R)) : M R (Lc R) := do
  let o ← eachFold O (List.range bits.length).reverse (one O, []) fun (a : Lc R × Lc R) k => do
    let t ← mul O (nth bits k) (add O (nth r k) (one O))
    let t ← mul O t a.1
    let p ← mul O a.1 (eq1 O (nth r k) (nth bits k))
    pure (p, add O a.2 t)
  pure o.2

/-- Records sel = sum over j < s of eq(r, j), with n = |r| and n < 64. It requires s to be invertible and hints 64 Boolean
digits of s that recompose s. It also requires the digits above n to be zero, and digit n to exclude every lower
digit, so that 1 <= s <= 2^n. -/
def signerSelector (r : List (Lc R)) (s : Lc R) : M R (Lc R) := do
  let n := r.length
  let _ ← inv O s
  let b ← each O (List.range 64) fun _ => hintK O
  let _ ← each O (List.range 16) fun j => allBits O ((b.drop (4 * j)).take 4)
  let t ← combK O b ((List.range 64).map (2 ^ ·))
  zeroK O (add O s t)
  let _ ← each O (List.range (63 - n)) fun j => zeroK O (nth b (n + 1 + j))
  let _ ← each O (List.range n) fun j => assertMul (nth b n) (nth b j) []
  need (n < 64)
  selector O r (b.take (n + 1))

/-- The index idx_i of public message word i in the table MM. It gives 8 + i for i < 9, 23 + i for 9 <= i < 26, and 2 for
word 26. -/
def pos (i : Nat) : Nat := if i < 9 then 8 + i else if i < 26 then 32 + (i - 9) else 2

/-- Records the extension at `zc` = (b, cr, idx) of the table of the given message words. It equals the sum over words i
of eq(cr, cr_i) eq(idx, idx_i) sum_z eq(b, z) bit z of word i. Here cr_i is 1 for i < 26 and 0 otherwise, and idx_i is
`pos i`. -/
def msgAt (words zc : List (Lc R)) : M R (Lc R) := do
  let es ← eqWires O (zc.take 6)
  let t ← each O (List.range words.length) fun i => do
    let b ← bits O (nth words i)
    let d ← dot O b es
    prod O (((zc.drop 7).zipIdx.map fun x => if (pos i).testBit x.2 then x.1 else add O x.1 (one O)) ++
      [if i < 26 then nth zc 6 else add O (nth zc 6) (one O), d])
  pure (sum O t)

/-- Records the product of a list of forms, one multiplication for each factor after the first. The empty list gives the
constant 1. -/
def prodLoop : List (Lc R) → M R (Lc R)
  | [] => pure (one O)
  | f :: r => eachFold O r f (mul O)

/-- The data that the linear check of section 8 of specs/aggregate-inner-proof.md reuses. `lag` holds the 64 Lagrange weights, `al` the
six challenges a, and `rt`, `zt` and `zy` the points of the zerocheck. `wb1` holds the 25 lane weights wb1. -/
structure Rows (R : Type) where
  (lag al rt zt zy wb1 : List (Lc R))

/-- Builds `Rows` and records the lane weights wb1[i] = eq(zy, y) qa_k d_k for lane i = k + 5 y. Here qa = (a_1 + a_3, a_2
+ a_3, a_0 + a_2, a_1, a_0). -/
def rowsNew (lag al rt zt zy : List (Lc R)) : M R (Rows R) := do
  let quad := [add O (nth al 1) (nth al 3), add O (nth al 2) (nth al 3), add O (nth al 0) (nth al 2),
    nth al 1, nth al 0]
  let yt ← eqWires O zy
  let wb1 ← each O (List.range 25) fun i =>
    mul O (nth yt (i / 5)) (scale O (nth quad (i % 5)) (C.d (i % 5)))
  pure ⟨lag, al, rt, zt, zy, wb1⟩

/-- Records the sum over integers t from 1 to 2^n - 1 of eq(a, t) eq(b, t - 1), for two points of n coordinates. It
carries a borrow through the coordinates, lowest first. It requires the points to have the same, nonzero length. -/
def shiftedPairs (a b : List (Lc R)) : M R (Lc R) := do
  need (a.length == b.length && !a.isEmpty)
  let ab ← mul O (nth a 0) (nth b 0)
  let o ← eachFold O (List.range (a.length - 1)) (add O (nth a 0) ab, add O (nth b 0) ab)
    fun (s : Lc R × Lc R) j => do
      let ab ← mul O (nth a (j + 1)) (nth b (j + 1))
      let x ← mul O s.1 (eq1 O (nth a (j + 1)) (nth b (j + 1)))
      let y ← mul O s.2 (add O (nth a (j + 1)) ab)
      let w ← mul O s.2 (add O (nth b (j + 1)) ab)
      pure (add O x y, w)
  pure o.1

/-- The eq tables of the points `rt` and `zt`, written q0 and q1 in section 8 of specs/aggregate-inner-proof.md. Each table is recorded
in its own scope. -/
def slotTables (rw : Rows R) : M R (List (Lc R) × List (Lc R)) := do
  let a ← scope O (eqWires O rw.rt)
  let b ← scope O (eqWires O rw.zt)
  pure (a, b)

/-- Records the 25 values P_y(w) of section 8 of specs/aggregate-inner-proof.md, for lane weights `w`. The five column sums cs are fixed
as elements of E_4, and entry (64 - d) mod 64 of `r` stands for the correlation Cr_y(d). Lane m = x + 5 y gets Cr_y(RHO[m])
(w[m] + cs[(x+4) mod 5]) + Cr_y(RHO[m] + 1) cs[(x+1) mod 5]. -/
def pulled (r w : List (Lc R)) : M R (List (Lc R)) := do
  let cs ← seq (fun x => fix O (sum O ((List.range 5).map fun y => nth w (x + 5 * y)))) (List.range 5)
  each O (List.range 25) fun m =>
    dot O [nth r ((64 - rho m % 64) % 64), nth r ((64 - (rho m + 1) % 64) % 64)]
      [add O (nth w m) (nth cs ((m % 5 + 4) % 5)), nth cs ((m % 5 + 1) % 5)]

/-- The sum over i < n of form i of `x` times the constant e i. It costs no row. -/
def scaled (x : List (Lc R)) (n : Nat) (e : Nat → R) : Lc R :=
  (List.range n).foldl (fun s i => add O s (scale O (nth x i) (e i))) []

/-- The pair (S0_y, S1_y) of section 8 of specs/aggregate-inner-proof.md for the pulled values `u`. The first component is the sum of
wb0[pi(m)] u[m] and costs no row. The second is the recorded dot product of wb1[pi(m)] and u[m]. -/
def bySide (rw : Rows R) (u : List (Lc R)) : M R (Lc R × Lc R) := do
  let s1 ← dot O ((List.range 25).map fun m => nth rw.wb1 (dst m)) u
  pure (scaled O u 25 fun m => wb0 O C (dst m), s1)

/-- The steps t from 1 to 255 outside SH: those with t >= 240, and those that are multiples of 24. -/
def noShift : List Nat := (List.range 256).filter fun t => 1 ≤ t && (240 ≤ t || t % 24 == 0)
/-- The steps t from 240 to 255, which lie outside SM and hold no round. -/
def noRound : List Nat := (List.range 256).filter fun t => 240 ≤ t

/-- Records the sum over t in SH (section 8 of specs/aggregate-inner-proof.md) of eq(r, t) eq(pj, t - 1), when `r` and `pj` have eight
coordinates and `tk` and `et` are their eq tables. It adds the terms of `noShift` to the full shifted sum from
`shiftedPairs`. In characteristic 2 this addition removes those terms. -/
def shifts (r tk pj et : List (Lc R)) : M R (Lc R) := do
  let full ← shiftedPairs O r pj
  let out ← dot O (noShift.map (nth tk)) (noShift.map fun t => nth et (t - 1))
  pure (add O full out)

/-- Records the pair (RR, Kr) of section 8 of specs/aggregate-inner-proof.md at the point (`pj`, `ps`), with the tables q0 and q1 in
`tk`. The sums over SH come from `shifts`, and the sum over SM is eq(rt, pj[0..8]) plus the terms of `noRound`. Kr is
a_4 wo[0] times the sum over j < 24 of (sum over u < 10 of q0[24 u + j]) times the sum of lag[b] over the set bits b
of round constant j. -/
def closed (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (ps pj : List (Lc R)) :
    M R (Lc R × Lc R) := do
  let et ← eqWires O (pj.take 8)
  let el ← eqWires O (pj.drop 8)
  let el := el.take 25
  let r ← correlate O ps rw.lag
  let u ← pulled O r el
  let rv ← bySide O C rw u
  let sh0 ← shifts O rw.rt tk.1 (pj.take 8) et
  let sh1 ← shifts O rw.zt tk.2 (pj.take 8) et
  let full ← prodLoop O (List.zipWith (eq1 O) rw.rt (pj.take 8))
  let off ← dot O (noRound.map (nth tk.1)) (noRound.map (nth et))
  let out ← prod O [scaled O el 25 (wo O C), nth r 0, add O full off]
  let s0 ← mul O rv.1 sh0
  let s0 ← mul O (nth rw.al 4) (add O s0 out)
  let s1 ← mul O rv.2 sh1
  let a ← each O (List.range 24) fun j =>
    fix O (sum O ((List.range 10).map fun u => nth tk.1 (24 * u + j)))
  let v ← dot O a (rc.map fun m =>
    lincombK O rw.lag ((List.range 64).map fun s => if m.testBit s then 1 else 0))
  let crr ← mul O (nth rw.al 4) (scale O v (wo O C 0))
  pure (add O s0 s1, crr)

/-- Records eq(hi || 0 ... 0, r). This is the product of eq(hi_i, r_i) over the coordinates of `hi`, times (1 + r_i) for
each coordinate of `r` past the length of `hi`. It equals the sum over t below 2^|hi| of eq(hi, t) eq(r, t). -/
def tsum (hi r : List (Lc R)) : M R (Lc R) :=
  prodLoop O (List.zipWith (eq1 O) hi r ++ (r.drop hi.length).map fun x => add O x (one O))

/-- Records wrow of section 8 of specs/aggregate-inner-proof.md at `zc` = (b', c, idx). It computes gen from Cr_b'(0), the weights se_e,
the tables zk[16 + y] and eq(zy, 16 + y), and the sums Q0 and Q1. It returns (1 + c) gen + c (a_4 S0(elo) B0 + S1(elo)
B1), where the second term serves the inputs of the calls of the permutation. -/
def wRow (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (zc : List (Lc R)) : M R (Lc R) := do
  let idx := zc.drop 7
  let cb := nth zc 6
  let e8 ← eqWires O (idx.take 3)
  let w0 ← mul O (nth rw.al 4) (add O (nth e8 2) (scale O (nth e8 5) (g O C 1)))
  let w1 ← dot O [nth rw.al 0, nth rw.al 1, scale O (nth rw.al 2) (g O C 1), nth rw.al 3]
    [nth e8 0, nth e8 1, nth e8 3, nth e8 4]
  let yb := (idx.drop 3).take 4
  let y4 ← eqWires O yb
  let ysum1 ← prodLoop O (List.zipWith (eq1 O) yb rw.zy ++ [nth rw.zy 4])
  let t0 ← tsum O (idx.drop 7) rw.rt
  let t1 ← tsum O (idx.drop 7) rw.zt
  let corr ← correlate O (zc.take 6) rw.lag
  let g0 ← prod O [w0, scaled O y4 16 fun b => zk O C (16 + b), t0]
  let g1 ← prod O [w1, ysum1, t1]
  let gen ← mul O (nth corr 0) (add O g0 g1)
  let elo ← eqWires O (idx.take 5)
  let eu ← eqWires O (idx.drop 5)
  let u ← pulled O corr (elo.take 25)
  let a ← bySide O C rw u
  let b0 ← dot O (eu.take 10) ((List.range 10).map fun u => nth tk.1 (24 * u))
  let b1 ← dot O (eu.take 10) ((List.range 10).map fun u => nth tk.2 (24 * u))
  let s0 ← prod O [nth rw.al 4, a.1, b0]
  let unit ← dot O [s0, a.2] [one O, b1]
  let x ← mul O (add O cb (one O)) gen
  let y ← mul O cb unit
  pure (add O x y)

/-- Records the degree-2 update h0 + r (claim + h2 + r h2). -/
def interp (claim h0 h2 r : Lc R) : M R (Lc R) := do
  let t ← mul O r h2
  let t ← mul O r (sum O [claim, h2, t])
  pure (add O h0 t)

/-- Records one round of the zerocheck with its eq weight. With the weight coordinate `r` and the challenge `x`, it
returns claim + r d + x (d + b + x b). -/
def gruen (claim r d b x : Lc R) : M R (Lc R) := do
  let rd ← mul O r d
  interp O d (add O claim rd) b x

/-- Records the cubic round m0 + x (claim + m1 + m2 + x (m1 + x m2)). This is the round on the five coordinates of zy. -/
def cubic (claim m0 m1 m2 x : Lc R) : M R (Lc R) := do
  let t ← mul O x m2
  let t ← mul O x (add O m1 t)
  let t ← mul O x (sum O [claim, m1, m2, t])
  pure (add O m0 t)

/-- Records the update of a Plain round, m0 + r (claim + m1 + r m1). -/
def plainStep (claim m0 m1 r : Lc R) : M R (Lc R) := do
  let a ← mul O r m1
  let a ← mul O r (add O (add O a m1) claim)
  pure (add O a m0)

/-- Runs one round for each coordinate in `ks`. A round reads `w` elements of E_4, draws one challenge and updates the
state with `f`. It calls `flush` before each round and once at the end, and returns the last state and the challenges
in drawing order. -/
def rounds {α : Type} (w : Nat) (f : Nat → α → List (Lc R) → Lc R → M R α) :
    List Nat → α → T R (α × List (Lc R))
  | [], a => do
    lift (flush O)
    pure (a, [])
  | k :: ks, a => do
    lift (flush O)
    let m ← readEs O w
    let x ← chal O
    let b ← lift (f k a m x)
    let r ← rounds w f ks b
    pure (r.1, x :: r.2)

/-- Runs `n` Plain rounds from `claim`, each reading two elements. It returns the final claim and the challenges in
drawing order. -/
def plain (claim : Lc R) (n : Nat) : T R (Lc R × List (Lc R)) :=
  rounds O 2 (fun _ c m x => plainStep O c (nth m 0) (nth m 1) x) (List.range n) claim

/-- A link claim of section 7 of specs/aggregate-inner-proof.md, as section 8 absorbs it. `tau` is its slot point, `base` the first word
address of the plane block, `logLen` the count of word coordinates, and `value` the claimed value. -/
structure Link (R : Type) where
  tau : List (Lc R)
  (base logLen : Nat)
  value : Lc R

/-- Splits an element of E_4 into its limbs with `lb` and absorbs them into the transcript. -/
def absorbE (x : Lc R) : T R Unit := do
  let w ← lift (split O lb x)
  let _ ← seqT (absorb O) w
  pure ()

/-- Absorbs a link claim as section 8 of specs/aggregate-inner-proof.md requires. It absorbs `base`, then `logLen`, then the limbs of
`value`, then those of each coordinate of `tau`. -/
def absorbLink (l : Link R) : T R Unit := do
  absorb O (const O l.base)
  absorb O (const O l.logLen)
  let _ ← seqT (absorbE O lb) (l.value :: l.tau)
  pure ()

/-- What the zerocheck passes to the linear check. `what` holds w_0 = z and w_(k+1) = (w_k^2 + w_k) times `C.step k` for k
< 6, and `rt`, `zo`, `zt` and `zy` are the points of the zerocheck. `f` holds p_0 to p_3, `moved` holds mv_0 to mv_2,
and `cb` is the value cb. -/
structure Zerocheck (R : Type) where
  (what rt zo zt zy f moved : List (Lc R))
  cb : Lc R

/-- Records the zerocheck of section 8 of specs/aggregate-inner-proof.md, which draws ro and rt = r0 || 7 challenges, reads 63 values and
starts from the claim G(z). Its `n` slot rounds also reduce h, the batch of the two link values and `value`, and it
then requires h = sum_c ub_c eq(slot point of c, zo) mv_c. It adds the read value cb to the claim, runs eight rounds
on rt and five cubic rounds, and requires zk~(zy) (p_0 p_1 + p_2 p_3) = claim. -/
def zerocheck (n : Nat) (l0 l1 : Link R) (tau : List (Lc R)) (value : Lc R) : T R (Zerocheck R) := do
  let ro ← chals O n
  let rt ← chals O 7
  let rt := cst O C.r0 :: rt
  let gs ← readList O 63
  let z ← chal O
  let what ← lift (whatAt O C z)
  let claim ← lift (skipEval O C gs what)
  let ub ← chals O 3
  let h ← lift (dot O ub [l0.value, l1.value, value])
  let s1 ← rounds O 4 (fun k (c : Lc R × Lc R) m x => do
      let a ← gruen O c.1 (nth ro k) (nth m 0) (nth m 1) x
      let b ← interp O c.2 (nth m 2) (nth m 3) x
      pure (a, b)) (List.range n).reverse (claim, h)
  let zo := s1.2.reverse
  let cb ← readE O
  let moved ← readEs O 3
  lift do
    let t ← each O (List.range 3) fun j => do
      let q ← eqEval O ([l0.tau, l1.tau, tau].getD j []) zo
      mul O q (nth ub j)
    let t ← dot O t moved
    assertEq O s1.1.2 t
  let s2 ← rounds O 2 (fun k c m x => gruen O c (nth rt k) (nth m 0) (nth m 1) x)
    (List.range 8).reverse (add O s1.1.1 cb)
  let s3 ← rounds O 3 (fun _ c m x => cubic O c (nth m 0) (nth m 1) (nth m 2) x)
    (List.range 5).reverse s2.1
  let f ← readEs O 4
  lift do
    let k ← zkAt O C s3.2.reverse
    let a ← mul O (nth f 0) (nth f 1)
    let b ← mul O (nth f 2) (nth f 3)
    assertMul k (add O a b) s3.1
  pure ⟨what, rt, zo, s2.2.reverse, s3.2.reverse, f, moved, cb⟩

/-- Records one link's term of known. It is the product of lw, of `eval` at (`ps`, the first `logLen` coordinates of
`pj`), and of eq(pj[logLen..13], base >> logLen). -/
def linkWeight (eval : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Link R) (lw : Lc R)
    (ps pj : List (Lc R)) : M R (Lc R) := do
  let e ← eval ps (pj.take l.logLen)
  prod O (((List.range' l.logLen (13 - l.logLen)).map fun k =>
    if l.base.testBit k then nth pj k else add O (nth pj k) (one O)) ++ [lw, e])

/-- Records the sample's term of known. It equals a_5 eq(p1w, pj) times the product over k < 6 of (1 + ps_k (1 +
X^(2^k))). -/
def bindWeight (p1w : List (Lc R)) (al5 : Lc R) (ps pj : List (Lc R)) : M R (Lc R) :=
  prodLoop O ((ps.zipIdx.map fun x => add O (one O) (scale O x.1 (O.ck (1 ^^^ 2 ^ 2 ^ x.2)))) ++
    List.zipWith (eq1 O) p1w pj ++ [al5])

/-- What the closing rounds pass to the opening and to the fold. `zo` is the slot point, `pt` is the point (pj, ps), and
`v` is the value of the bits of the slot oracle at (`zo`, `pt`). The claim on the tables T and Kc has the point (`zc`,
`pt`), the batching challenge `lam` and the value `value`, and `mv` is the hinted message value when the message words
are not public, or none otherwise. -/
structure Closed (R : Type) where
  (zo pt zc : List (Lc R))
  (v lam value : Lc R)
  mv : Option (Lc R)

/-- Records the final test of the closing rounds. Without public words, it hints Mv, requires claim = wrow (v Tv + e0 (sel
Kv + Mv)) and returns the hint. With public words, it computes msg by `msgAt`, requires claim = wrow (v Tv + se (Kv +
msg)) and returns none. -/
def lastTest (rw : Rows R) (tk : List (Lc R) × List (Lc R)) (pub : Option (List (Lc R)))
    (zc : List (Lc R)) (claim v tv kv sel e0 se : Lc R) : M R (Option (Lc R)) :=
  match pub with
  | none => do
    let mv ← hintE O
    let wr ← wRow O C rw tk zc
    let k ← mul O sel kv
    let a ← mul O v tv
    let b ← mul O e0 (add O k mv)
    assertMul wr (add O a b) claim
    pure (some mv)
  | some words => do
    let wr ← wRow O C rw tk zc
    let msg ← msgAt O words zc
    let a ← mul O v tv
    let b ← mul O se (add O kv msg)
    assertMul wr (add O a b) claim
    pure none

/-- The state at the start of the closing rounds. `tk` holds the tables q0 and q1, `sel` the signer selector, `e0` = eq(p,
0), `se` = sel e0, and `claim` the updated claim. -/
structure Start (R : Type) where
  tk : List (Lc R) × List (Lc R)
  (sel e0 se claim : Lc R)

/-- Records the step of section 8 of specs/aggregate-inner-proof.md that adds the closing terms. It computes known from the two link
weights and the sample weight, then sel from `count` with `signerSelector`, and RR and Kr with `closed`. It returns
the claim plus (RR + known) v plus sel e0 Kr. -/
def closingStart (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (p1w lw : List (Lc R)) (count : Lc R) (rw : Rows R) (zo pt : List (Lc R)) (claim v : Lc R) :
    M R (Start R) := do
  let w0 ← linkWeight O eval0 l0 (nth lw 0) (pt.drop 13) (pt.take 13)
  let w1 ← linkWeight O eval1 l1 (nth lw 1) (pt.drop 13) (pt.take 13)
  let w2 ← bindWeight O p1w (nth rw.al 5) (pt.drop 13) (pt.take 13)
  flush O
  let sel ← signerSelector O zo count
  let tk ← slotTables O rw
  let k ← closed O C rw tk (pt.drop 13) (pt.take 13)
  let e0 ← prodLoop O (pt.map fun x => add O x (one O))
  let se ← mul O sel e0
  let a ← mul O (add O k.1 (sum O [w0, w1, w2])) v
  let b ← mul O se k.2
  pure ⟨tk, sel, e0, se, sum O [claim, a, b]⟩

/-- Records the linear check and the closing rounds of section 8 of specs/aggregate-inner-proof.md. It draws a and lw, forms the batched
claim, runs 19 Plain rounds to the point p, reads v, requires 1 <= `count` <= 2^n for n the length of zo, and adds the
closing terms. It then runs 20 Plain rounds to zc, reads Tv and Kv, makes the final test, draws `lam` and leaves the
value (1 + lam) Tv + lam e0 Kv. -/
def closing (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (p1w : List (Lc R)) (count : Lc R) (pub : Option (List (Lc R))) (Z : Zerocheck R) :
    T R (Closed R) := do
  let lag ← lift (lagFixed O C Z.what)
  let al ← chals O 6
  let lw ← chals O 2
  let rw ← lift (rowsNew O C lag al Z.rt Z.zt Z.zy)
  let x ← lift (dot O al (Z.f ++ [Z.cb, nth Z.moved 2]))
  let y ← lift (dot O lw (Z.moved.take 2))
  let s ← plain O (sum O [x, y]) 19
  let v ← readE O
  let S ← lift (closingStart O C eval0 eval1 l0 l1 p1w lw count rw Z.zo s.2 s.1 v)
  let t ← plain O S.claim 20
  let tv ← readE O
  let kv ← readE O
  let mv ← lift (lastTest O C rw S.tk pub t.2 t.1 v tv kv S.sel S.e0 S.se)
  let lam ← chal O
  let value ← lift do
    let ek ← mul O S.e0 kv
    let a ← mul O (add O lam (one O)) tv
    let b ← mul O lam ek
    flush O
    pure (add O a b)
  pure ⟨Z.zo, s.2, t.2, v, lam, value, mv⟩

/-- Records section 8 of specs/aggregate-inner-proof.md, from the absorption of the two link claims up to the opening. `n` is nu, `tau`
and `value` form the claim of the first sample, `p1w` is its word point, and `count` is s. `pub` holds the public
message words, or none when the message value is a hint. -/
def finish (n : Nat) (eval0 eval1 : List (Lc R) → List (Lc R) → M R (Lc R)) (l0 l1 : Link R)
    (tau p1w : List (Lc R)) (value count : Lc R) (pub : Option (List (Lc R))) : T R (Closed R) := do
  let _ ← eachT O [l0, l1] (absorbLink O lb)
  let Z ← zerocheck O C n l0 l1 tau value
  closing O C eval0 eval1 l0 l1 p1w count pub Z

end Aggregate.Iop.Fidelity.BoolHalf
