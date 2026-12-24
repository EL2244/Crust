import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
import Aggregate.Circuit.Statement.Fidelity.Trees
/-! # Rows of the inner verifier's arithmetic-table steps, R0 to R8

This module defines the rows that the outer circuit makes when it runs steps R0 to R8 of section 6 of specs/aggregate-inner-proof.md, for an inner proof with
two halves. It covers the draws of R0, the zerocheck of R1, the opening
of rows into cells and bits in R2 to R6, the rank check of R7 and the claim on the CLEAR region of R8. These steps
give six claims on the arithmetic table O3 and three claims on the wirings gamma, beta and alpha. A point is a
function on the natural numbers. -/

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree

/-- The layout numbers of one size class with two halves, where `n` is nu: there are 2^`n` keys, the block WE has 2^(`n` +
2) rows and the block WK has 2^`n` rows. The fields `hc`, `kb`, `lr`, `le`, `lc`, `mult`, `lm`, `one`, `wec` and `wkc`
are hc, KB, lr, le, lc, mult, lm, ONE, wec and wkc of section 1 of specs/aggregate-inner-proof.md, `we`, `wk`, `ck`
and `mc` are the first rows of WE, WK, CK and MC, and CK and MC have 2^`lck` and 2^`lmc` rows. The field `cut` is lv -
lm, the point zeta has `lclear` + 1 coordinates, and `kw0` and `kw1` list the pairs (offset, word) of Kw for half 0
and half 1. -/
structure Shape where
  (n hc kb lr le lc we wk ck lck mc lmc mult lm one wec wkc cut lclear : Nat)
  (kw0 kw1 : List (Nat × Nat))

/-- The number `hb` = `lr` - `lm` of section 6. -/
def Shape.hb (S : Shape) : Nat := S.lr - S.lm
/-- The number of coordinates of an address in the arithmetic table `O3`: 3 for the word, `le` for the entry and 2 for the
region. -/
def Shape.l3 (S : Shape) : Nat := 3 + S.le + 2
/-- The number `lm` + `cut`, which is `lv`, the number of coordinates of the table `V1` of bases without the half. -/
def Shape.lv1 (S : Shape) : Nat := S.lm + S.cut

/-- True exactly when the block `WK` starts outside the block `MC`, that is, unless `mc` <= `wk` < `mc` + 2^`lmc`. -/
def Shape.wkOut (S : Shape) : Bool := !(decide (S.mc ≤ S.wk) && decide (S.wk < S.mc + 2 ^ S.lmc))

/-- The columns `(g, w, h)` of the arithmetic table `O3`, with the region `g` outermost and `h` innermost. `w` ranges
below 5 in regions 0 and 2 (`TAU`, `EH`) and below 8 in regions 1 and 3 (`KP`, `CLEAR`), and `h` ranges below 2^(`le`
- `hc`). -/
def Shape.cols (S : Shape) : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun g => (List.range (if g % 2 = 0 then 5 else 8)).flatMap fun w =>
    (List.range (2 ^ (S.le - S.hc))).map fun h => (g, w, h)

/-- What step R3 gives: `v` is the value read after the twist's plain rounds, `va` is the value of the claim on alpha, and
`d` holds d_0 to d_63. The points `xp` (beta's row) and `pa` (alpha's row) still hold their half at coordinate `lc`,
and `pa` has five more coordinates from `lc` + 5 on. The point `lp` (alpha's column) still holds its half as its last
coordinate, `l3` + 1. -/
structure Cells (R : Type) where
  (v va : Lc R)
  (xp pa lp : Pt R)
  d : List (Lc R)

variable {R : Type} [Add R] [Mul R] (O : Ops R) (S : Shape)

/-- The complements 1 + x of each element of a list. -/
def nots (p : List (Lc R)) : List (Lc R) := p.map (compl O)

/-- The complements 1 + p_k of the coordinates `a` to `b` - 1 of the point `p`. -/
def notsOn (p : Pt R) (a b : Nat) : List (Lc R) := (List.range' a (b - a)).map fun k => compl O (p k)

/-- The point whose coordinate `j` is 1 if bit `j` of `x` is set, and zero otherwise. -/
def bitsOf (x : Nat) : Pt R := fun j => if x.testBit j then one O else []

/-- The point `p` with its coordinate `l` removed, so that the later coordinates move down by one. -/
def without (l : Nat) (p : Pt R) : Pt R := fun k => if k < l then p k else p (k + 1)

/-- The list x, x^2, x^4, ..., x^(2^n) of `n` + 1 entries, with a squaring row for each step. -/
def ladder : Nat → Lc R → M R (List (Lc R))
  | 0, x => pure [x]
  | n + 1, x => do
    let y ← sq O x
    let r ← ladder n y
    pure (x :: r)

/-- A loop of the round form `round` over the coordinates `ks`, with no eq factor, starting from `claim`. It gives the
final claim and the point of the challenges. -/
def rounds (round : Lc R → T R (Lc R × Lc R)) (ks : List Nat) (claim : Lc R) : T R (Lc R × Pt R) :=
  closed O (along O (fun _ c => round c) ks (claim, fun _ => []))

/-- The product of `x` with eq(`a`, `b`) = 1 + a + b. The steps use it to weigh a value by the half coordinates of two
points. -/
def sameHalf (x a b : Lc R) : M R (Lc R) := mul O x (eq1 O a b)

/-- The challenges of step R0: `eta_0` to `eta_8`, `chi`, `chi'`, `eta'`, then `u0` with its ladder `zeta` and `u1` with
its ladder `xi` of `lr` + 1 entries. It also makes the inverse rows that require each `eta_i` to be nonzero and `chi`
to differ from 1. -/
def draw : T R (Chal R) := do
  let eta ← chals O 9
  let chi ← chal O
  let chip ← chal O
  let etap ← chal O
  let z ← chal O
  let zeta ← lift (ladder O S.lclear z)
  let x ← chal O
  let xi ← lift (ladder O S.lr x)
  let _ ← lift (each O eta (inv O))
  let _ ← lift (inv O (add O chi (one O)))
  pure ⟨eta, chi, chip, etap, zeta, xi⟩

/-- The rows of step R1 after its reads, where `pt` is xi'^ and `v` holds LT, LL0, NL0, Rt and Rk. They form eL as the
product of 1 + xi'_i for 11 <= i < `lr`, then LL = eL LL0 + 1 + eL and NL = eL NL0 + 1 + eL. They require eq(xi^,
xi'^) (LT + LL + 1 + eq(xi', ONE)(eta_0 + 1) + Rt Rk NL) to equal `claim`, with the first eq on `lr` + 1 coordinates,
half included, and the second on `lr`. -/
def r1End (ch : Chal R) (claim : Lc R) (pt v : Pt R) : M R Unit := do
  let el ← prod O (notsOn O pt 11 S.lr)
  let ll ← mulAdd O el (v 1) (add O el (one O))
  let nn ← mulAdd O el (v 2) (add O el (one O))
  let e1 ← eqAt O (toList S.lr pt) S.one
  let onef ← mul O e1 (add O (ofList ch.eta 0) (one O))
  let rr ← mul O (v 3) (v 4)
  let rrn ← mul O rr nn
  let e ← eqEval O ch.xi (toList (S.lr + 1) pt)
  assertMul e (sum O [v 0, ll, one O, onef, rrn]) claim

/-- Step R1: `lr` + 1 rounds of degree 4 from the claim zero, then the five reads and the rows of `r1End`. It gives the
point xi' and the five values read. -/
def r1 (ch : Chal R) : T R (B2 R) := do
  let o ← rounds O (polyRound O 4) (List.range (S.lr + 1)) []
  let v ← readEs O 5
  lift (r1End O S ch o.1 o.2 (ofList v))
  pure ⟨toList (S.lr + 1) o.2, ofList v 0, ofList v 1, ofList v 2, ofList v 3, ofList v 4⟩

/-- The weight of one block `(row, l)` with first cell `cell` at the points `x` and `pc`. It is eq(x[l..lr], row >> l)
eq(pc[l..lc], cell >> l) eq(x[..l], pc[..l]). -/
def blk (x pc : Pt R) (row l cell : Nat) : M R (Lc R) := do
  let a ← eqAt O (toList (S.lr - l) (frm l x)) (row >>> l)
  let b ← eqAt O (toList (S.lc - l) (frm l pc)) (cell >>> l)
  let c ← eqEval O (toList l x) (toList l pc)
  let ab ← mul O a b
  mul O ab c

/-- The weight `W1` of step R2: the block of `WE` with length `n` + 2 and first cell `wec`, plus the block of `WK` with
length `n` and first cell `wkc` when `WK` lies outside `MC`. -/
def closedPart (x pc : Pt R) : M R (Lc R) := do
  let w ← blk O S x pc S.we (S.n + 2) S.wec
  if S.wkOut then do
    let t ← blk O S x pc S.wk S.n S.wkc
    pure (add O w t)
  else pure w

/-- The claim from which step R2's plain rounds start. It is LT + 1 + eq(x[lmc..lr], MC >> lmc)(LM + 1) + lb (value + 1),
where `leaf` is the value that the dense product tree gives and `lam` is the challenge `lb`. -/
def r2Start (x : Pt R) (lt lm leaf lam : Lc R) : M R (Lc R) := do
  let e ← eqAt O (toList (S.lr - S.lmc) (frm S.lmc x)) (S.mc >>> S.lmc)
  let a ← mulAdd O e (add O lm (one O)) (add O lt (one O))
  mulAdd O lam (add O leaf (one O)) a

/-- The rows of step R2 after its last reads, where `v` holds `wm` and `u`. They require (eq(x.h, pc.h) W1 + lb eq(half,
pc.h) wm) u to equal `claim`, where `half` is the half coordinate of the dense tree's row point. -/
def r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) : M R Unit := do
  let w ← closedPart O S x pc
  let w1 ← sameHalf O w (x S.lr) (pc S.lc)
  let wm ← sameHalf O (v 0) half (pc S.lc)
  let s ← mulAdd O lam wm w1
  assertMul s (v 1) claim

/-- A run of the dense product tree of height `h`, followed by the challenge drawn after it. -/
def denseChal (nr np h : Nat) (st : Lc R × Pt R) : T R ((Lc R × Pt R) × Lc R) := do
  let l ← dense O nr np h st
  let lam ← chal O
  pure (l, lam)

/-- Step R2 reads LM, runs the dense tree of height 5 on the row point x[..lmc] with the half of `x`, and draws lb. It
runs `lc` + 1 plain rounds from the claim of `r2Start`, reads wm and u, and makes the check of `r2End`. It gives the
point pc with its half, the value u, gamma's row point (the tree's point without its half coordinate) and gamma's
value wm. -/
def r2 (x : Pt R) (lt : Lc R) : T R (Pt R × Lc R × Pt R × Lc R) := do
  let lm ← readE O
  let l ← denseChal O (S.lmc + 1) 0 5 (lm, fun k => if k < S.lmc then x k else x S.lr)
  let claim ← lift (r2Start O S x lt lm l.1.1 l.2)
  let o ← rounds O (plainRound O) (List.range (S.lc + 1)) claim
  let v ← readEs O 2
  lift (r2End O S x (l.1.2 S.lmc) l.2 o.1 o.2 (ofList v))
  pure (o.2, ofList v 1, without S.lmc l.1.2, ofList v 0)

/-- The claim after one round of the form EqR_d: `claim` + q (m_1 + ... + m_d) + sum_i m_i r^i, where `m` lists m_1 to
m_d. -/
def eqClaim (claim q r : Lc R) (m : List (Lc R)) : M R (Lc R) := do
  let a ← mul O q (sum O m)
  let t ← turns (fun t x => mul O r (add O t x)) m.reverse []
  pure (add O (add O claim a) t)

/-- One round of the form EqR_d with `deg` = d and eq coordinate `q`. It reads `deg` elements, draws the challenge and
gives the new claim with the challenge. -/
def eqTurn (deg : Nat) (q claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O deg
  let r ← chal O
  let c ← lift (eqClaim O claim q r m)
  pure (c, r)

/-- One round of the form Plain. It reads c0 and c2, draws y and gives c0 + y (claim + c2 + y c2) with y. -/
def plainTurn (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let r ← chal O
  let a ← lift (mul O r (ofList m 1))
  let b ← lift (mul O r (add O (add O a (ofList m 1)) claim))
  pure (add O b (ofList m 0), r)

/-- The row that requires the product of the 2^`la` values `m` to equal `claim`, taken as the product of the first half
times that of the second. -/
def products (claim : Lc R) (la : Nat) (m : List (Lc R)) : M R Unit := do
  let l ← prod O (m.take (2 ^ la / 2))
  let r ← prod O (m.drop (2 ^ la / 2))
  assertMul l r claim

/-- The fold of consecutive pairs of `m` at `s`: each pair (a, b) gives a + s (a + b). -/
def lerps (m : List (Lc R)) (s : Lc R) : M R (List (Lc R)) :=
  seq (fun x => lerp O (ofList x 0) (ofList x 1) s) (chunks 2 m.length m)

/-- One layer of step R3's product tree, of arity 2^`la` (2 or 4). It runs EqR rounds over the `nr` + `np` coordinates
from the highest down, reads the 2^`la` values, requires their product to equal the claim, and folds them by `la`
challenges. It gives the folded value and the point with the new challenges appended after its `nr` + `np`
coordinates. -/
def cellLayer (nr np la : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) := do
  let o ← closed O (along O (eqTurn O (2 ^ la)) (List.range (nr + np)).reverse st)
  let m ← readEs O (2 ^ la)
  lift (products O o.1 la m)
  let s ← chals O la
  let m ← lift (turns (lerps O) s m)
  pure (ofList m 0, cat (nr + np) o.2 (ofList s))

/-- The Horner sum of `x` at `g`. With `frob` it is Hor_g(x_0, ..., x_k) = x_0 + g Hor_g(x_1, ..., x_k)^2, and without it
the plain sum of g^i x_i. -/
def horner (frob : Bool) (g : Lc R) (x : List (Lc R)) : M R (Lc R) :=
  eachFold O x.dropLast.reverse (x.getLastD []) fun a y => do
    let s ← if frob then sq O a else pure a
    let m ← mul O g s
    pure (add O m y)

/-- The row of step R3 that requires sum over k < 23 of eq(p[..5], k) b_k u_k to equal `claim`. -/
def leaves (claim : Lc R) (p : Pt R) (b u : List (Lc R)) : M R Unit := do
  let ek ← eqWires O (toList 5 p)
  let x ← each O (List.range 23) fun k => mul O (ofList ek k) (ofList b k)
  let s ← dot O x u
  assertEq O s claim

/-- The product over k of q_k + rho_k. -/
def twist (rho q : List (Lc R)) : M R (Lc R) := prod O (List.zipWith (add O) q rho)

/-- The rows of step R3's twist after the read of `v`. They set o = pt + 1, take 22 square roots of o by hints with the
products tw_0 to tw_22 against `rho`, and require Hor_g(tw_0, ..., tw_22) v^(2^22) to equal `claim`. They give the
point xp = o + 1 after the last root. -/
def twistEnd (g v claim : Lc R) (rho pt : List (Lc R)) : M R (List (Lc R)) := do
  let z ← eachFold O (List.range 22) v fun z _ => sq O z
  let t ← twist O rho (nots O pt)
  let w ← eachFold O (List.range 22) (nots O pt, [t]) fun x _ => do
    let q ← each O x.1 (sqrtHint O)
    let t ← twist O rho q
    pure (q, x.2 ++ [t])
  let om ← horner O true g w.2
  assertMul om z claim
  pure (nots O w.1)

/-- The last row of step R3. It requires eq(h, h') va sum over k < 23 of ml^k (d_k + p0 (d_k + d_(k+32))) to equal
`claim`. -/
def limbsEnd (ml va claim h h' p0 : Lc R) (d : List (Lc R)) : M R Unit := do
  let t ← each O (List.range 23) fun k => lerp O (ofList d k) (ofList d (k + 32)) p0
  let f ← horner O false ml t
  let f ← sameHalf O f h h'
  assertMul va f claim

/-- The five layers of step R3's product tree, of arities 2, 4, 4, 4 and 4, on `nr` row coordinates and 0, 1, 3, 5 and 7
position coordinates. -/
def cellTree (nr : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) := do
  let s ← cellLayer O nr 0 1 st
  let s ← cellLayer O nr 1 2 s
  let s ← cellLayer O nr 3 2 s
  let s ← cellLayer O nr 5 2 s
  cellLayer O nr 7 2 s

/-- Step R3 runs in its own scope from the claim `u` + 1 at the point `pc`: the product tree, then rounds EqR_2 for rs and
rr on the tree's claim plus 1, the reads of `b` and `us`, and the check of `leaves`. It draws `g`, runs the twist's
plain rounds from the Horner sum of `us` in reverse order, reads `v` and makes the rows of `twistEnd`. It then draws
`ml`, runs `l3` + 2 plain rounds, reads `va` and the 64 values `d`, makes the check of `limbsEnd` and gives a `Cells`. -/
def r3 (pc : Pt R) (u : Lc R) : T R (Cells R) := scopeT O do
  let nr := S.lc + 1
  let s ← cellTree O nr (add O u (one O), pc)
  let o ← closed O (along O (eqTurn O 2) (List.range (nr + 4)).reverse (add O s.1 (one O), s.2))
  let b ← readEs O 23
  let us ← readEs O 23
  lift (leaves O o.1 (frm (nr + 4) o.2) b us)
  let g ← chal O
  let c ← lift (horner O true g us.reverse)
  let r ← rounds O (plainTurn O) (List.range (nr + 4)).reverse c
  let v ← readE O
  let xp ← lift (twistEnd O g v r.1 (toList (nr + 4) o.2) (toList (nr + 4) r.2))
  let ml ← chal O
  let c ← lift (horner O false ml b)
  let l ← rounds O (plainTurn O) (List.range (S.l3 + 2)).reverse c
  let va ← readE O
  let d ← readEs O 64
  lift (limbsEnd O ml va l.1 (o.2 S.lc) (l.2 (S.l3 + 1)) (l.2 0) d)
  pure ⟨v, va, ofList xp, o.2, l.2, d⟩

/-- The weights eq(p[hc..le], h) for each h < 2^(`le` - `hc`). -/
def high (p : Pt R) : M R (List (Lc R)) :=
  seq (eqAt O (toList (S.le - S.hc) (frm S.hc p))) (List.range (2 ^ (S.le - S.hc)))

/-- The column weights of a claim on region `g` of the arithmetic table `O3`. Column `(g', w, h)` gets ww_w eq(p[hc..le],
h) if g' = g, and zero otherwise. -/
def weights (g : Nat) (p ww : Pt R) : M R (List (Lc R)) := do
  let hi ← high O S p
  seq (fun x => if x.1 = g then mul O (ww x.2.1) (ofList hi x.2.2) else pure []) S.cols

/-- The column weights of a claim on the arithmetic table `O3` at an address point `pt`. Column `(g, w, h)` gets
eq(pt[..3], w) eq(pt[3 + hc..3 + le], h) eq(pt[3 + le..5 + le], g). -/
def atPoint (pt : Pt R) : M R (List (Lc R)) := do
  let ww ← eqWires O (toList 3 pt)
  let hi ← high O S (frm 3 pt)
  let rg ← seq (eqAt O (toList 2 (frm (3 + S.le) pt))) (List.range 4)
  seq (fun x => do
    let a ← mul O (ofList ww x.2.1) (ofList hi x.2.2)
    mul O a (ofList rg x.1)) S.cols

/-- A claim on the arithmetic table `O3` with column weights `wcol`, bit weights `wbit` and value `value`. Its row point
is the half coordinate `y` followed by the first `hc` coordinates of `p`. -/
def onC3 (wcol wbit : List (Lc R)) (y : Lc R) (p : Pt R) (value : Lc R) : C3Claim R :=
  ⟨wcol, wbit, y :: toList S.hc p, value⟩

/-- The claim of step R4 on the arithmetic table `O3`. It has the bit weights eq(pb, .) and the value sum over l of eq(pb,
l) d_l. It sits at the address point lp[1..] with the half coordinate of `lp`. -/
def limbClaim (c : Cells R) (pb : List (Lc R)) : M R (C3Claim R) := do
  let wbit ← eqWires O pb
  let lv ← dot O wbit c.d
  let wcol ← scope O (atPoint O S (frm 1 c.lp))
  pure (onC3 S wcol wbit (c.lp (S.l3 + 1)) (frm 4 c.lp) lv)

/-- One step of a sum over powers of `lam`. It maps the sum s and the power p to s + p e and p lam. -/
def power (lam : Lc R) (x : Lc R × Lc R) (e : Lc R) : M R (Lc R × Lc R) := do
  let s ← mulAdd O x.2 e x.1
  let p ← mul O x.2 lam
  pure (s, p)

/-- The point N of `lv` + 1 coordinates for step R5. It takes the first `l` coordinates of `p`, then bits `l` to `lv` - 1
of `first`, then the half coordinate `p` l. -/
def extend (p : Pt R) (first l : Nat) : List (Lc R) :=
  toList (S.lv1 + 1) fun k => if k < l then p k else if k < S.lv1 then bitsOf O first k else p l

/-- The rows of step R5 after its reads, where `v` holds `wb` and `uv`. They require (eq(xp.h, px.h) wb + sum over i = 1
to 5 of lb^i eq(N_i, px)) uv to equal `claim`. The points N_i extend (xi', 0), (xi', 2^lr), (gp, WE), (kp, WK) and
(pk, CK), each with its half. -/
def basesEnd (x gp gk xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) : M R Unit := do
  let w ← sameHalf O (v 0) (xp S.lc) (px S.lv1)
  let w ← eachFold O [extend O S x 0 S.lr, extend O S x (2 ^ S.lr) S.lr, extend O S gp S.we (S.n + 2),
      extend O S gk S.wk S.n, extend O S pk S.ck S.lck] (w, lam) fun a p => do
    let e ← eqEval O p (toList (S.lv1 + 1) px)
    power O lam a e
  assertMul w.1 (v 1) claim

/-- Steps R4 and R5 draw `pb` and form R4's claim, draw `pk` and lb, and set the claim v + sum over i = 1 to 5 of lb^i
val_i with val = (Rt + 1, Rk + 1, Gv + 1, Kv + 1, 0). They run `lv1` + 1 plain rounds, read wb and uv, and make the
check of `basesEnd`. They give R4's claim, the point px with its half, the value uv and beta's value wb. -/
def r45 (b : B2 R) (g : GClaims R) (c : Cells R) : T R (C3Claim R × Pt R × Lc R × Lc R) := do
  let pb ← chals O 6
  let limb ← lift (limbClaim O S c pb)
  let pk ← chals O (S.lck + 1)
  let lam ← chal O
  let s ← lift (turns (power O lam) (nots O [b.rt, b.rk, g.g.2, g.gk.2] ++ [[]]) (c.v, lam))
  let o ← rounds O (plainRound O) (List.range (S.lv1 + 1)) s.1
  let v ← readEs O 2
  lift (basesEnd O S (ofList b.pt) (ofList g.g.1) (ofList g.gk.1) c.xp (ofList pk) lam o.1 o.2 (ofList v))
  pure (limb, o.2, ofList v 1, ofList v 0)

/-- Gives the ladder of squarings of eta_t^q_hf, for t = i mod 9 and half i div 9, from the ladders `e` of the eta_t. It
takes eta_t^q_hf as a hint and fixes it by the row that it times eta_t^(2^13), or eta_t^(2^17) in half 1, equals
eta_t^(2^23) eta_t. The ladder then has `S.kb` entries. -/
def primeLadder (e : List (List (Lc R))) (i : Nat) : M R (List (Lc R)) := do
  let l := ofList (e.getD (i % 9) [])
  let top ← mul O (l 23) (l 0)
  let q ← hintE O
  assertMul q (l (if i < 9 then 13 else 17)) top
  ladder O (S.kb - 1) q

/-- Gives nibble `i` of the ladder `l`: the product over b < 4 of 1 + rb_b x_b, plus `e0`. Here x_b is entry 4 i + b of
`l` if 4 i + b < `bits`, and 1 otherwise. For `e0` = prod_(b<4) (1 + rb_b), a nibble whose four entries are all 1
gives zero. -/
def nibble (rb : Pt R) (e0 : Lc R) (bits : Nat) (l : List (Lc R)) (i : Nat) : M R (Lc R) := do
  let f ← each O (List.range 4) fun b =>
    mulAdd O (rb b) (if 4 * i + b < bits then ofList l (4 * i + b) else one O) (one O)
  let p ← prod O f
  pure (add O p e0)

/-- Gives, for each ladder in `lads`, its `nibble` values for the ceil(bits / 4) nibbles that cover `bits` entries. -/
def nibbles (rb : Pt R) (e0 : Lc R) (lads : List (List (Lc R))) (bits : Nat) : M R (List (List (Lc R))) :=
  each O lads fun l => each O (List.range ((bits + 3) / 4)) (nibble O rb e0 bits l)

/-- Gives, for each of the seven low coordinates j, the pair of the weights eq(tp_j, x) eq(rt_j, x) at x = 0 and x = 1. It
also gives the table over the 128 nibbles of an entry, whose element p is eq(tp, p) eq(rt, p) on these coordinates. -/
def eq2 (tp rt : Pt R) : M R (List (Lc R × Lc R) × List (Lc R)) := do
  let pair ← each O (List.range 7) fun j => do
    let o ← mul O (tp j) (rt j)
    pure (sum O [one O, tp j, rt j, o], o)
  let en ← tensor O (pair.take 4)
  let ew ← tensor O (pair.drop 4)
  let e2 ← each O (List.range 128) fun p => mul O (ofList en (p % 16)) (ofList ew (p / 16))
  pure (pair, e2)

/-- Computes the parts of R6's table sum that lie within one entry. For v < 9 it sums, over the nine coordinates u, the
weighted nibbles of the ladder of zb(v, u), which gives the sum for Rt at v = 0 and for B_v above. It also gives one
sum for each half over the ladders of eta_i^q_hf, with the pairs of `eq2` and `e0`. -/
def laneSums (eta : List (Lc R)) (rb tp rt : Pt R) :
    M R (List (Lc R × Lc R) × Lc R × List (Lc R) × List (Lc R)) := do
  let e ← each O eta (ladder O 23)
  let q ← each O (List.range 18) (primeLadder O S e)
  let p ← eq2 O tp rt
  let e0 ← prod O (notsOn O rb 0 4)
  let ns ← nibbles O rb e0 (e ++ (e.take 8).map List.tail) 23
  let nk ← nibbles O rb e0 q S.kb
  let lane ← each O (List.range 81) fun i =>
    dot O (toList 6 (frm (8 * (i % 9)) (ofList p.2))) (ns.getD (i % 9 + i / 9) [])
  let kl ← each O (List.range 18) fun i =>
    dot O (toList ((S.kb + 3) / 4) (frm (10 * (i % 9)) (ofList p.2))) (nk.getD i [])
  pure (p.1, e0, (List.range 9).map fun v => sum O (toList 9 (frm (9 * v) (ofList lane))),
    [sum O (kl.take 9), sum O (kl.drop 9)])

/-- Completes R6's table sum over the group coordinates, which `tp` and `rt` start at. It weighs the whole table by `e0`,
the TAU groups by the sum for Rt, the KP groups by the sum of their half, and group 2^(hb+1) + v - 1 by the sum for
B_v. -/
def groupSums (tp rt : Pt R) (pair : List (Lc R × Lc R)) (e0 : Lc R) (sb sk : List (Lc R)) :
    M R (Lc R) := do
  let o ← seq (fun j => mul O (tp j) (rt j)) (List.range S.cut)
  let f : Pt R := fun j => sum O [one O, tp j, rt j]
  let z : Pt R := fun j => add O (f j) (ofList o j)
  let total ← prod O ((pair.map fun x => add O x.1 x.2) ++ toList S.cut f)
  let low ← prod O (toList S.hb f)
  let a ← prod O (low :: toList (S.cut - (S.hb + 1)) (frm (S.hb + 1) z))
  let w1 ← mul O a (z S.hb)
  let w2 ← mul O a (ofList o S.hb)
  let w ← seq (fun v => prod O (toList S.cut fun j =>
    if (2 ^ (S.hb + 1) + v).testBit j then ofList o j else z j)) (List.range 8)
  let first ← dot O (total :: w1 :: w2 :: w) (e0 :: ofList sb 0 :: ofList sk 0 :: sb.tail)
  let second ← mul O (tp S.cut) (rt S.cut)
  let x ← mul O w2 second
  dot O [eq1 O (tp S.cut) (rt S.cut), x] [first, add O (ofList sk 0) (ofList sk 1)]

/-- Computes the sum over x of eq(tp, x) eq(rt, x) prod_(b<4) (1 + rb_b lf(4 x + b)), the value of R6's table claim, from
`laneSums` and `groupSums`. -/
def tableValue (eta : List (Lc R)) (rb tp rt : Pt R) : M R (Lc R) := do
  let l ← laneSums O S eta rb tp rt
  groupSums O S (frm 7 tp) (frm 7 rt) l.1 l.2.1 l.2.2.1 l.2.2.2

/-- Computes `tableValue` at the bottom layer's output `o` in a scope of its own. It then requires this value to equal
`o.dv`. -/
def tableCheck (eta : List (Lc R)) (o : BotOut R) : M R Unit := do
  let tv ← scope O (tableValue O S eta o.rb o.tp o.rt)
  assertEq O tv o.dv

/-- Requires that `value` equals vt times prod (1 + pg_j) over hb <= j < `S.cut`, plus vp pg_hb prod (1 + pg_j) over hb <
j < `S.cut`, plus vm times the sum of eq(pg, 2^(hb+1) + v - 1) for v from 1 to 8. The values vt, vp, vm are `v 0`, `v
1`, `v 2`. -/
def splitCheck (pg v : Pt R) (value : Lc R) : M R Unit := do
  let rt ← prod O (notsOn O pg S.hb S.cut)
  let t ← prod O (notsOn O pg (S.hb + 1) S.cut)
  let rk ← mul O (pg S.hb) t
  let fb ← seq (fun i => eqAt O (toList S.cut pg) (2 ^ (S.hb + 1) + i)) (List.range 8)
  let a ← mul O rt (v 0)
  let b ← mulAdd O rk (v 1) a
  let s ← mulAdd O (sum O fb) (v 2) b
  assertEq O s value

/-- Gives R6's two claims on the arithmetic table, with bit weights eq(bit, .) and word weights eq(word[..3], .), in half
pg.h. The first states that Region(TAU, e1) + `mu` Region(KP, e1) equals vt + `mu` vp, with e1 = row || pg[..hb]. The
second states that Region(TAU, row || bits of mult >> lm) equals vm. -/
def fixedClaims (o : BotOut R) (v : Pt R) (mu : Lc R) : M R (C3Claim R × C3Claim R) := do
  let pg := frm 3 o.word
  let e1 : Pt R := fun k => if k < S.lm then o.row k else if k < S.lr then pg (k - S.lm) else []
  let e2 : Pt R := fun k => if k < S.lm then o.row k else
    if k < S.lr then bitsOf O (S.mult >>> S.lm) (k - S.lm) else []
  let bitw ← eqWires O (toList 6 o.bit)
  let ww ← eqWires O (toList 3 o.word)
  let wt ← weights O S 0 e1 (ofList ww)
  let wk ← weights O S 1 e1 (ofList ww)
  let wm ← weights O S 0 e2 (ofList ww)
  let wtk ← seq (fun x => mulAdd O mu x.2 x.1) (wt.zip wk)
  let tkv ← mulAdd O mu (v 1) (v 0)
  pure (onC3 S wtk bitw (pg S.cut) e1 tkv, onC3 S wm bitw (pg S.cut) e2 (v 2))

/-- Runs step R6 from the claim `uv` + 1 at the point `px`: the product trees and the bottom layer, then `tableCheck`. It
reads vt, vp, vm, draws `mu`, runs `splitCheck` and returns the two claims of `fixedClaims`. -/
def r6 (eta : List (Lc R)) (px : Pt R) (uv : Lc R) : T R (C3Claim R × C3Claim R) := do
  let o ← scopeT O (tree4 O S.lm (S.cut + 1) (S.cut + 4) (add O uv (one O), px))
  lift (tableCheck O S eta o)
  let v ← readEs O 3
  let mu ← chal O
  lift (splitCheck O S (frm 3 o.word) (ofList v) o.value)
  lift (scope O (fixedClaims O S o (ofList v) mu))

/-- Makes the rows before R7's rounds, and requires 2^n bits b_x in `bits`, n + 1 bits s_i in `sb`, and s_n s_i = 0 for i
< n. It runs p_(x+1) = p_x (1 + b_x (chi + 1)) from p_0 = chi^16, as in the ring digest, and requires the last p to
equal prod_(i<=n) (1 + s_i (chi^(2^i) + 1)). It returns the list of p_x + p_(x+1), for x rising. -/
def rankStart (chi : Lc R) (bits sb : List (Lc R)) : M R (List (Lc R)) := do
  need (bits.length == 2 ^ S.n && sb.length == S.n + 1)
  let _ ← seq (fun x => do
    let z ← mul O (ofList sb S.n) x
    assertZero z) (sb.take S.n)
  let p ← turns (fun x _ => sq O x) (List.range 4) chi
  let r ← eachFold O bits (p, []) fun x b => do
    let f ← mulAdd O b (add O chi (one O)) (one O)
    let q ← mul O x.1 f
    pure (q, add O x.1 q :: x.2)
  let c ← eachFold O sb (chi, one O) fun x s => do
    let f ← mulAdd O s (add O x.1 (one O)) (one O)
    let chs ← mul O x.2 f
    let pw ← sq O x.1
    pure (pw, chs)
  assertEq O r.1 c.2
  pure r.2.reverse

/-- Takes one coordinate x with the running power w, appends the pair (1 + x, x w), and squares w. -/
def powerPair (a : Lc R × List (Lc R × Lc R)) (x : Lc R) : M R (Lc R × List (Lc R × Lc R)) := do
  let y ← mul O x a.1
  let w ← sq O a.1
  pure (w, a.2 ++ [(compl O x, y)])

/-- Computes cL = (chi + 1)^-1 sum_x eq(pt, x) (p_x + p_(x+1)) + chi' sum_x eq(pt, x) chi'^x (1 + b_x), where `step` holds
the values p_x + p_(x+1). The first term is a hint `q`. A row fixes it by requiring q (chi + 1) to equal the first
sum. -/
def rankLeft (chi chip : Lc R) (step bits pt : List (Lc R)) : M R (Lc R) := do
  let t ← eqTabs O pt
  let set ← fold16 O step t
  let q ← hintE O
  assertMul q (add O chi (one O)) set
  let f ← turns (powerPair O) pt (chip, [])
  let t ← seq (tensor O) (chunks 4 f.2.length f.2)
  let unset ← fold16 O (nots O bits) t
  mulAdd O chip unset q

/-- Computes cR, the sum of eq(pt, x) chi^x over 16 <= x < s, where `sb` holds the bits of s and 16 <= s <= 2^n for n the length of `p`. It runs a prefix sum from
the top bit of s down and then removes the terms with x < 2^4. -/
def prefixSum (p : List (Lc R)) (chi : Lc R) (sb : List (Lc R)) : M R (Lc R) := do
  let f ← eachFold O p (chi, []) (powerPair O)
  let pre ← eachFold O f.2 [one O] fun pre x => do
    let t ← mul O (pre.getLastD []) (add O x.1 x.2)
    pure (pre ++ [t])
  let s ← eachFold O (List.range p.length).reverse ([], one O) fun a j => do
    let x := f.2.getD j ([], [])
    let t ← mul O a.2 x.1
    let t ← mul O t (ofList pre j)
    let acc ← mulAdd O (ofList sb j) t a.1
    let fs ← mulAdd O (ofList sb j) (add O x.1 x.2) x.1
    let hi ← mul O a.2 fs
    pure (acc, hi)
  let all ← mulAdd O (ofList sb p.length) (ofList pre p.length) s.1
  let above ← prod O ((f.2.map Prod.fst).drop 4)
  mulAdd O (ofList pre 4) above all

/-- Requires cL B + cR D = `claim`, with cL from `rankLeft`, cR from `prefixSum`, B = `v 0` and D = `v 1`. -/
def rankEnd (chi chip : Lc R) (step bits sb : List (Lc R)) (claim : Lc R) (pt : List (Lc R))
    (v : Pt R) : M R Unit := do
  let a ← rankLeft O chi chip step bits pt
  let b ← scope O (prefixSum O pt chi sb)
  let d ← mul O (one O) (v 1)
  let x ← mul O a (v 0)
  let y ← mulAdd O b d x
  assertEq O y claim

/-- The 64 constants 2^s for s < 64, which are the bit weights X^s. -/
def k64 : List (Lc R) := (List.range 64).map fun s => const O (2 ^ s)

/-- Gives R7's two claims on the arithmetic table, with word weights eta'^w for w < 5, half coordinate eta'^5 and bit
weights X^l. The first states that Region(EH, pt) equals B = `v 0`. The second states that Region(TAU, (0, 0) || pt ||
bits of WE >> (n + 2)) equals D = `v 1`. -/
def rankClaims (etap : Lc R) (pt v : Pt R) : M R (C3Claim R × C3Claim R) := do
  let e1 : Pt R := fun k => if k < S.n then pt k else []
  let e2 : Pt R := fun k => if k < 2 then [] else if k < S.n + 2 then pt (k - 2)
    else bitsOf O (S.we >>> (S.n + 2)) (k - (S.n + 2))
  let e ← turns (fun x _ => do
    let p ← mul O x.1 etap
    pure (p, x.2 ++ [x.1])) (List.range 5) (one O, [])
  let wc ← weights O S 2 e1 (ofList e.2)
  let wd ← weights O S 0 e2 (ofList e.2)
  pure (onC3 S wc (k64 O) e.1 e1 (v 0), onC3 S wd (k64 O) e.1 e2 (v 1))

/-- Gives one half's value of sum_j eq(zeta, j) CLEAR[j], when `lo` and `hi` are the eq tables of the low four and of the
remaining coordinates of `zeta`. CLEAR holds the clear words `x.1` from offset 0, cut or filled with zeros to the
table's length, and the constant words of the pairs `x.2` (the specification's Kw) at their offsets. It requires every
such offset to be at least the count of clear words rounded up to a multiple of 16, and below 16 times the length of
`hi`. -/
def copyHalf (zeta lo hi : List (Lc R)) (x : List (Lc R) × List (Nat × Nat)) : M R (Lc R) := do
  need (x.2.all fun k => decide (16 * ((x.1.length + 15) / 16) ≤ k.1 ∧ k.1 / 16 < hi.length))
  let kv := (List.range 16).map fun i =>
    sum O ((x.2.filter fun k => k.1 % 16 = i).map fun k => scale O (ofList hi (k.1 / 16)) (O.ck k.2))
  let sk ← dot O lo kv
  let y ← Paths.foldList O (x.1.take (2 ^ zeta.length) ++ List.replicate (2 ^ zeta.length - x.1.length) []) zeta
  pure (add O y sk)

/-- Gives R8's claim on the CLEAR region at zeta[3..], with word weights eq(zeta[..3], .) and bit weights X^l. Its value
joins the two halves' values of `copyHalf` at zeta.h. -/
def copyClaim (zeta : Pt R) (clear0 clear1 : List (Lc R)) : M R (C3Claim R) := do
  let z := toList S.lclear zeta
  let e : Pt R := fun k => if 3 + k < S.lclear then zeta (3 + k) else []
  let ez ← eqTabs O z
  let hi ← eqWires O (z.drop 4)
  let v ← each O [(clear0, S.kw0), (clear1, S.kw1)] (copyHalf O z (ez.getD 0 []) hi)
  let cv ← lerp O (ofList v 0) (ofList v 1) (zeta S.lclear)
  let ww ← eqWires O (toList 3 zeta)
  let wc ← weights O S 3 e (ofList ww)
  pure (onC3 S wc (k64 O) (zeta S.lclear) e cv)

/-- Runs step R7 up to its check: `rankStart`, then n rounds of degree 2, the reads of B and D, and `rankEnd`. It returns
the point of the rounds and the values B and D. -/
def r7 (chi chip : Lc R) (bits sb : List (Lc R)) : T R (Pt R × Pt R) := do
  let step ← lift (rankStart O S chi bits sb)
  let o ← rounds O (polyRound O 2) (List.range S.n) []
  let v ← readEs O 2
  lift (rankEnd O chi chip step bits sb o.1 (toList S.n o.2) (ofList v))
  pure (o.2, ofList v)

/-- Gives, in one scope, R7's two claims of `rankClaims` and R8's claim of `copyClaim`. -/
def lastClaims (ch : Chal R) (clear0 clear1 : List (Lc R)) (pt v : Pt R) :
    M R ((C3Claim R × C3Claim R) × C3Claim R) := scope O do
  let r ← rankClaims O S ch.etap pt v
  let c ← copyClaim O S (ofList ch.zeta) clear0 clear1
  pure (r, c)

/-- Runs steps R2 to R8 of the inner verifier. It returns the six claims on the arithmetic table in the order R6's two,
R4's, R8's and R7's two. It also returns the three wiring claims, with points taken without their half: gamma at row
|| pos and pc with value wm, beta at xp and px with value wb, and alpha at pa and lp with value va. -/
def rows (ch : Chal R) (b : B2 R) (g : GClaims R) (clear0 clear1 bits sb : List (Lc R)) :
    T R (RowsOut R) := do
  let x ← r2 O S (ofList b.pt) b.lt
  let c ← r3 O S x.1 x.2.1
  let f ← r45 O S b g c
  let t ← r6 O S ch.eta f.2.1 f.2.2.1
  let r ← r7 O S ch.chi ch.chip bits sb
  let l ← lift (lastClaims O S ch clear0 clear1 r.1 r.2)
  pure ⟨[t.1, t.2, f.1, l.2, l.1.1, l.1.2],
    [⟨toList (S.lmc + 5) x.2.2.1, toList S.lc x.1, x.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.xp), toList S.lv1 f.2.1, f.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.pa), toList (S.l3 + 1) c.lp, c.va⟩]⟩

end Aggregate.Iop.Fidelity.Rows
