import Aggregate.Inner.Statement.ProductTrees
import Aggregate.Inner.Statement.Rows
import Aggregate.Outer.Statement.Constraints
/-! # The arithmetic table rounds of the inner proof

This module defines rounds R0 to R8 of section 6 of specs/aggregate-inner-proof.md, with the 16 spare slots of the
ring digest in R7 and the link of section 7 as a parameter. Most points carry the half as one extra, last coordinate,
but pa and xp hold it at coordinate lc, and the row point of a claim on `O3` holds it first. The module also states
the conditions `Lines` that bound the errors charged to these rounds. It ends with one statement, `MachineStmt`, on
the soundness of the rounds. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees
open scoped Classical

namespace Aggregate.Iop.Inner

section Pieces
variable {E : Type} [Field E]

/-- The `eq` factor of two single coordinates in characteristic 2, namely 1 + x + y. -/
def eq1 (x y : E) : E := 1 + x + y

/-- The point `p` with its coordinate `l` removed. Coordinates below `l` keep their index, and those above move down by
one. -/
def skip (l : ℕ) (p : ℕ → E) : ℕ → E := fun k => if k < l then p k else p (k + 1)

/-- The Horner form Hor_g of section 6 of specs/aggregate-inner-proof.md. It maps x_0, ..., x_k to x_0 + g Hor_g(x_1,
..., x_k)^2, and the empty list to 0. -/
def hor (g : E) : List E → E
  | [] => 0
  | x :: xs => x + g * hor g xs ^ 2

variable [Fintype E]

/-- The power x^(|E| / 2). In a finite field of characteristic 2 this is the square root, which inverts squaring. -/
def root2 (x : E) : E := x ^ (Fintype.card E / 2)

/-- Runs one round form for each coordinate in `ks`, in the order listed, starting from `claim` and the zero point. Each
round's challenge is stored at its coordinate, and the output is the final claim and the point. -/
noncomputable def machRounds (round : E → Prot (E × E)) (ks : List ℕ) (claim : E) :
    Prot (E × (ℕ → E)) :=
  overCoords (fun _ c => round c) ks (claim, fun _ => 0)

/-- One layer of R3, of arity 2^la, on a point that holds pr at coordinates 0 to nr - 1 and the layer coordinates pl from
nr on, np of them. It runs EqR_a rounds over coordinates nr + np - 1 down to 0, so over pl and then over pr, reads
2^la values m, and requires their product to equal the claim. It then draws `la` challenges y, sets the claim to the
sum over j of eq(y, j) m_j, and appends y to the point after coordinate nr + np - 1. -/
noncomputable def cellLayer (nr np la : ℕ) (st : E × (ℕ → E)) : Prot (E × (ℕ → E)) :=
  (overCoords (eqRound (2 ^ la)) ((List.range (nr + np)).reverse) st).bind fun o =>
  send (Fin (2 ^ la) → E) fun m => check (∏ j, m j = o.1) <|
  draw (Fin la → E) fun y =>
  ret (∑ j : Fin (2 ^ la), eqv la (point y) j * m j,
    fun k => if k < nr + np then o.2 k else point y (k - (nr + np)))

end Pieces

/-- What R1 hands on. `pt` is the point xi', with the half as its last coordinate, and `lt`, `ll`, `nl`, `rt`, `rk` are
the read values LT, LL0, NL0, Rt and Rk. -/
structure B2 (E : Type) where
  pt : ℕ → E
  (lt ll nl rt rk : E)

/-- What R3 hands on. `v` is the value read after the twist and `va` the value of the claim on `alpha`; `xp`, `pa` and
`lp` are the points of the twist, of the cells and of the limbs; `d` holds the values d_0 to d_63. -/
structure CellOut (E : Type) where
  (v va : E)
  (xp pa lp : ℕ → E)
  d : Fin 64 → E

namespace Rm
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E]

/-- Turns a claim on `O3` into a claim of group 1 of the opening. Column 2^(kappa - 1) + i, for i below the length of
`kept`, gets the weight `wc` of entry i of that list of sent columns, and every other column gets weight 0. The row
point is the half coordinate `y` followed by `prow`, and the bit weights and value are unchanged. -/
def onC3 (wc : ℕ × ℕ × ℕ → E) (wbit : ℕ → E) (y : E) (prow : ℕ → E) (val : E) : Claim E :=
  ⟨fun c => if 2 ^ (M.kappa - 1) ≤ c ∧ c - 2 ^ (M.kappa - 1) < M.kept.length then
      wc (M.kept.getD (c - 2 ^ (M.kappa - 1)) 0) else 0,
    wbit, fun k => if k = 0 then y else prow (k - 1), val⟩

/-- The column weights of Region(g0, p, ww) in section 6 of specs/aggregate-inner-proof.md. Column (g, w, h) has weight
ww_w eq(p[hc..le], h) if g = g0, and 0 otherwise. -/
def region (g₀ : ℕ) (p ww : ℕ → E) (x : ℕ × ℕ × ℕ) : E :=
  if x.1 = g₀ then ww x.2.1 * eqv (M.le - M.hc) (drop M.hc p) x.2.2 else 0

/-- The bit weights X^l of section 6 of specs/aggregate-inner-proof.md. For l < 64 it is the image in `E` of basis
element l of `M.β`, and it is 0 from 64 on. -/
noncomputable def k64 [Algebra K E] (l : ℕ) : E :=
  if h : l < 64 then algebraMap K E (M.β ⟨l, h⟩) else 0

/-- The leaf table of Bottom in R6, at x = 64 (w' + 8 (g + ng hf)) + l. For a KP group g (2^hb to 2^(hb+1) - 1) it is
(eta_i^(q_hf))^(2^e) with (i, e) = divmod(64 w' + l, 40) if i < 9 and e < `KB`. For other groups it is zb(v, i)^(2^e)
with (i, e) = (2 w' + l div 32, l mod 32), v = 0 for TAU groups and v = g + 1 - 2^(hb+1) above, if v < 9, i < 9 and e
< 23; every other leaf is 1. -/
def leafH (η : ℕ → E) (x : ℕ) : E :=
  let g := x / 512 % 2 ^ M.cut
  let π : Fin 2 := if x / 512 < 2 ^ M.cut then 0 else 1
  if 2 ^ M.hb ≤ g ∧ g < 2 ^ (M.hb + 1) then
    let t := x % 512 / 40
    let e := x % 512 % 40
    if t < 9 ∧ e < M.KB then (η t ^ prime π) ^ 2 ^ e else 1
  else
    let v := g + 1 - 2 ^ (M.hb + 1)
    let t := x % 512 / 32
    let e := x % 32
    if v < 9 ∧ t < 9 ∧ e < 23 then (if t + v < 9 then η (t + v) else η (t + v - 9) ^ 2) ^ 2 ^ e
    else 1

variable [Fintype E]

/-- Round R1: lr + 1 Poly_4 rounds from claim 0, lowest coordinate first, give xi', and five values LT, LL0, NL0, Rt, Rk
are read. With eL the product of (1 + xi'_i) for 11 <= i < lr, LL = eL LL0 + 1 + eL and NL = eL NL0 + 1 + eL, it
requires the claim to equal eq(xi^, xi') (LT + LL + 1 + eq(xi', ONE) (eta_0 + 1) + Rt Rk NL). Here xi^ is (u1, u1^2,
u1^4, ...) on all lr + 1 coordinates, and eq(xi', ONE) omits the half. -/
noncomputable def r1 (η₀ u₁ : E) : Prot (B2 E) :=
  (machRounds (polyRound 4) (List.range (M.lr + 1)) 0).bind fun o =>
  send (Fin 5 → E) fun v =>
  let eL := ∏ i ∈ Ico 11 M.lr, (1 + o.2 i)
  check (o.1 = eqPt (M.lr + 1) (fun k => u₁ ^ 2 ^ k) o.2 *
    (v 0 + (eL * v 1 + 1 + eL) + 1 + eqv M.lr o.2 M.one * (η₀ + 1) +
      v 3 * v 4 * (eL * v 2 + 1 + eL))) <|
  ret ⟨o.2, v 0, v 1, v 2, v 3, v 4⟩

/-- Round R2: it reads LM and runs Dense of height 5 on the row point xi'[..len(MC)] and the half, whose last round draws
lambda. From LT + 1 + eq(xi'[len(MC)..lr], MC >> len(MC)) (LM + 1) + lambda (value + 1), lc + 1 Plain rounds give pc,
then wm and u are read. It requires (eq(xi'.h, pc.h) W1 + lambda eq(row.h, pc.h) wm) u to equal the claim, with W1 =
blk(WE, nu + 2, wec) + [WK outside MC] blk(WK, nu, wkc), and returns pc, u and the claim on `gamma` at Dense's point
without its half, pc and value wm. -/
noncomputable def r2 (x : ℕ → E) (lt : E) : Prot ((ℕ → E) × E × Leaving E) :=
  send E fun lm =>
  (denseWith E (M.lmc + 1) 0 5 (lm, fun k => if k < M.lmc then x k else x M.lr)).bind fun ol =>
  let o := ol.1
  let lam := ol.2
  (machRounds plainRound (List.range (M.lc + 1))
    (lt + 1 + eqv (M.lr - M.lmc) (drop M.lmc x) (M.mc >>> M.lmc) * (lm + 1) +
      lam * (o.1 + 1))).bind fun r =>
  send (E × E) fun v =>
  let pc := r.2
  let blk (f l c₀ : ℕ) : E := eqv (M.lr - l) (drop l x) (f >>> l) *
    eqv (M.lc - l) (drop l pc) (c₀ >>> l) * eqPt l x pc
  let W₁ := blk M.we (M.n + 2) M.wec + if M.WkOut then blk M.wk M.n M.wkc else 0
  check ((eq1 (x M.lr) (pc M.lc) * W₁ + lam * eq1 (o.2 M.lmc) (pc M.lc) * v.1) * v.2 = r.1) <|
  ret (pc, v.2, ⟨1, skip M.lmc o.2, pc, v.1⟩)

/-- Round R3 runs cell layers of arity 2, 4, 4, 4, 4 from claim u + 1 at pc, adds 1, runs EqR_2 over the first four layer
coordinates and then the lc + 1 coordinates of pr to get pa, reads b_k and u_k, and requires the sum over k < 23 of
eq(pl[4..9], k) b_k u_k to equal the claim. The twist draws g, runs lc + 5 Plain rounds highest first from Hor_g(u_22,
..., u_0) to get pt, reads v, requires Hor_g(tw_0, ..., tw_22) v^(2^22) to equal the claim with tw_i the product over
k < lc + 5 of (sqrt^i(pt_k + 1) + pa_k), and sets xp = sqrt^22(pt + 1) + 1, where sqrt^i is `root2` applied i times.
The limbs draw ml, run l3 + 2 Plain rounds highest first from the sum over k < 23 of ml^k b_k to get lp, read va and
d_0..d_63, and require va eq(pa_lc, lp_(l3+1)) times the sum over k < 23 of ml^k (d_k + lp_0 (d_k + d_(k+32))) to
equal the claim. -/
noncomputable def r3 (pc : ℕ → E) (u : E) : Prot (CellOut E) :=
  let nr := M.lc + 1
  (cellLayer nr 0 1 (u + 1, pc)).bind fun s₁ => (cellLayer nr 1 2 s₁).bind fun s₂ =>
  (cellLayer nr 3 2 s₂).bind fun s₃ => (cellLayer nr 5 2 s₃).bind fun s₄ =>
  (cellLayer nr 7 2 s₄).bind fun s₅ =>
  (overCoords (eqRound 2) ((List.range (nr + 4)).reverse) (s₅.1 + 1, s₅.2)).bind fun o =>
  let pa := o.2
  send ((ℕ → E) × (ℕ → E)) fun bu =>
  check (∑ k ∈ range 23, eqv 5 (drop (nr + 4) pa) k * bu.1 k * bu.2 k = o.1) <|
  draw E fun g =>
  (machRounds plainRound ((List.range (nr + 4)).reverse)
    (hor g ((List.range 23).map fun i => bu.2 (22 - i)))).bind fun r =>
  send E fun v =>
  let tw (i : ℕ) : E := ∏ k ∈ range (nr + 4), (root2^[i] (r.2 k + 1) + pa k)
  check (hor g ((List.range 23).map tw) * v ^ 2 ^ 22 = r.1) <|
  draw E fun ml =>
  (machRounds plainRound ((List.range (M.l3 + 2)).reverse) (∑ k ∈ range 23, ml ^ k * bu.1 k)).bind
    fun l =>
  send (E × (Fin 64 → E)) fun vd =>
  let d := point vd.2
  check (vd.1 * eq1 (pa M.lc) (l.2 (M.l3 + 1)) *
    ∑ k ∈ range 23, ml ^ k * (d k + l.2 0 * (d k + d (k + 32))) = l.1) <|
  ret ⟨v, vd.1, fun k => root2^[22] (r.2 k + 1) + 1, pa, l.2, vd.2⟩

/-- Rounds R4 and R5 draw pb (6 values), pk (lck + 1 values) and lambda in one round, and R4's claim on `O3` lies at the
address point lp[1..] with half lp.h, bit weights eq(pb, .) and value the sum of eq(pb, l) d_l. R5 runs lv1 + 1 Plain
rounds, lowest first, from v + lambda (Rt + 1) + lambda^2 (Rk + 1) + lambda^3 (Gv + 1) + lambda^4 (Kv + 1) to get px,
reads wb and uv, and requires (eq(xp.h, px.h) wb + the sum for i = 1 to 5 of lambda^i eq(y_i, px.h) eq(N_i, px)) uv to
equal the claim, with N and y as in section 6 of specs/aggregate-inner-proof.md. It returns R4's claim, px, uv and
the claim on `beta` at xp without its half and px, with value wb. -/
noncomputable def r45 (b : B2 E) (lo : LinkOut E) (c : CellOut E) :
    Prot (Claim E × (ℕ → E) × E × Leaving E) :=
  draw (Fin (6 + (M.lck + 1) + 1) → E) fun dr =>
  let pb := point dr
  let pk := drop 6 pb
  let lam := pk (M.lck + 1)
  let pt := drop 1 c.lp
  let limbs := M.onC3 (fun x => eqv 3 pt x.2.1 * eqv (M.le - M.hc) (drop (3 + M.hc) pt) x.2.2 *
      eqv 2 (drop (3 + M.le) pt) x.1) (eqv 6 pb) (c.lp (M.l3 + 1)) (drop 3 pt)
    (∑ l : Fin 64, eqv 6 pb l * c.d l)
  (machRounds plainRound (List.range (M.lv1 + 1))
    (c.v + lam * (b.rt + 1) + lam ^ 2 * (b.rk + 1) + lam ^ 3 * (lo.gVal + 1) +
      lam ^ 4 * (lo.gkVal + 1))).bind fun r =>
  send (E × E) fun v =>
  let px := r.2
  let A (p : ℕ → E) (l c₀ : ℕ) (y : E) : E :=
    eqPt l p px * eqv (M.lv1 - l) (drop l px) (c₀ >>> l) * eq1 y (px M.lv1)
  check ((eq1 (c.xp M.lc) (px M.lv1) * v.1 + lam * A b.pt M.lr 0 (b.pt M.lr) +
      lam ^ 2 * A b.pt M.lr (2 ^ M.lr) (b.pt M.lr) + lam ^ 3 * A lo.gPt (M.n + 2) M.we lo.half +
      lam ^ 4 * A lo.gkPt M.n M.wk lo.half + lam ^ 5 * A pk M.lck M.ck (pk M.lck)) * v.2 = r.1) <|
  ret (limbs, px, v.2, ⟨2, skip M.lc c.xp, px, v.1⟩)

/-- Round R6 runs Dense of height 7 and Bottom from claim uv + 1 at px, and requires Bottom's table claim on the leaf
table `leafH`. With pg the word coordinates from 3 on and its half at coordinate `cut`, it reads vt, vp, vm, draws y,
and requires vt prod_(hb <= j < cut) (1 + pg_j) + vp pg_hb prod_(hb < j < cut) (1 + pg_j) + vm times the sum for v = 1
to 8 of eq(pg[..cut], 2^(hb+1) + v - 1) to equal the bit claim's value. It returns two claims on `O3` with bit weights
eq(bit, .), word weights eq(word[..3], .) and half pg_cut: Region(TAU, e1) + y Region(KP, e1) = vt + y vp with e1 =
row || pg[..lr - lm], and Region(TAU, row || bits of mult >> lm) = vm. -/
noncomputable def r6 (η px : ℕ → E) (uv : E) : Prot (Claim E × Claim E) :=
  (tree4 M.lm (M.cut + 1) (M.cut + 4) (uv + 1, px)).bind fun o =>
  check (o.TableHolds (M.cut + 4) (M.leafH η)) <|
  send (E × E × E) fun v => draw E fun y =>
  let pg := drop 3 o.word
  let ww := eqv 3 o.word
  let e₁ : ℕ → E := fun k => if k < M.lm then o.row k else if k < M.lr then pg (k - M.lm) else 0
  let e₂ : ℕ → E := fun k =>
    if k < M.lm then o.row k else if k < M.lr then bitsOf (M.mult >>> M.lm) (k - M.lm) else 0
  check (v.1 * ∏ j ∈ Ico M.hb M.cut, (1 + pg j) +
    v.2.1 * (pg M.hb * ∏ j ∈ Ico (M.hb + 1) M.cut, (1 + pg j)) +
    v.2.2 * ∑ i ∈ Ico 1 9, eqv M.cut pg (2 ^ (M.hb + 1) + i - 1) = o.value) <|
  ret (M.onC3 (fun x => M.region 0 e₁ ww x + y * M.region 1 e₁ ww x) (eqv 6 o.bit) (pg M.cut) e₁
      (v.1 + y * v.2.1),
    M.onC3 (M.region 0 e₂ ww) (eqv 6 o.bit) (pg M.cut) e₂ v.2.2)

variable [Algebra K E]

/-- Round R7 takes 16 spare slots: for b the bits of `M.bm`, s_i the bits of `M.s` and p_x = chi^16 prod_(y<x) (1 + b_y
(chi + 1)), it requires s_n s_i = 0 for i < n and p_(2^n) = prod_(i <= n) (1 + s_i (chi^(2^i) + 1)). It runs n Poly_2
rounds from 0, lowest first, to get pt, reads B and D, and requires cL B + cR D to equal the claim, with cL as in
section 6 of specs/aggregate-inner-proof.md and cR = sum_(x < s) eq(pt, x) chi^x + prod_(i<4) (1 + pt_i (1 +
chi^(2^i))) prod_(4 <= i < n) (1 + pt_i). It returns the claims Region(EH, pt) = B and Region(TAU, (0, 0) || pt ||
bits of WE >> (n + 2)) = D on O3, with word weights eta'^w for w < 5, half eta'^5 and bit weights `k64`, the images of
`M.β` that stand for the specification's X^l. -/
noncomputable def r7 (χ χ' η' : E) : Prot (Claim E × Claim E) :=
  let b : ℕ → E := fun x => if x ∈ M.bm then 1 else 0
  let s : ℕ → E := bitsOf M.s
  let p : ℕ → E := fun x => χ ^ 16 * ∏ y ∈ range x, (1 + b y * (χ + 1))
  check ((∀ i < M.n, s M.n * s i = 0) ∧
    p (2 ^ M.n) = ∏ i ∈ range (M.n + 1), (1 + s i * (χ ^ 2 ^ i + 1))) <|
  (machRounds (polyRound 2) (List.range M.n) 0).bind fun r =>
  send (E × E) fun v =>
  let pt := r.2
  let cL := (χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * (p x + p (x + 1)) +
    χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * χ' ^ x * (1 + b x)
  let cR := ∑ x ∈ range M.s, eqv M.n pt x * χ ^ x +
    (∏ i ∈ range 4, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico 4 M.n, (1 + pt i)
  let ww : ℕ → E := fun w => if w < 5 then η' ^ w else 0
  let e₁ : ℕ → E := fun k => if k < M.n then pt k else 0
  let e₂ : ℕ → E := fun k => if k < 2 then 0 else if k < M.n + 2 then pt (k - 2)
    else bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))
  check (cL * v.1 + cR * v.2 = r.1) <|
  ret (M.onC3 (M.region 2 e₁ ww) M.k64 (η' ^ 5) e₁ v.1,
    M.onC3 (M.region 0 e₂ ww) M.k64 (η' ^ 5) e₂ v.2)

/-- Round R8, the claim that ties CLEAR to the transcript. With zeta = (u0, u0^2, u0^4, ...), it is Region(CLEAR,
zeta[3..lclear] filled with zeros, eq(zeta[..3], .)) on `O3` with bit weights X^l and half zeta_lclear. Its value is
the sum over halves hf of eq(zeta_lclear, hf) times the extension at zeta of that half's words, which `clearWord`
gives from the clear items and `Kw`. -/
noncomputable def r8 (t : Items K) (u₀ : E) : Claim E :=
  let ζ : ℕ → E := fun k => u₀ ^ 2 ^ k
  let e : ℕ → E := fun k => if 3 + k < M.lclear then ζ (3 + k) else 0
  M.onC3 (M.region 3 e (eqv 3 ζ)) M.k64 (ζ M.lclear) e
    (extHalves M.lclear ζ (ζ M.lclear) fun π j => algebraMap K E (M.clearWord t π j))

/-- Rounds R0 to R8 after the sample of `O3`, with the link `xlink` run after R1 on xi'[..11] with its half last, LL0 and
NL0. R0 grinds, draws eta_0..eta_8, chi, chi', eta', u0, u1, and requires each eta_i to be nonzero and chi != 1. The
output holds the link's claims on the plane block and on `O2`, the six claims on `O3` (R6's two, R4, R8, R7's two),
and the claims on the wirings `gamma`, `beta`, `alpha` and on the table `omega`. -/
noncomputable def machine (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (t : Items K) :
    Prot (Machine E) :=
  ground M.grind (Fin 14 → E) fun dr =>
  let ch := point dr
  check ((∀ i < 9, ch i ≠ 0) ∧ ch 9 ≠ 1) <|
  (M.r1 (ch 0) (ch 13)).bind fun b =>
  (xlink (fun k => if k < 11 then b.pt k else b.pt M.lr) b.ll b.nl).bind fun lo =>
  (M.r2 b.pt b.lt).bind fun g =>
  (M.r3 g.1 g.2.1).bind fun c =>
  (M.r45 b lo c).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun x =>
  (M.r7 (ch 9) (ch 10) (ch 11)).bind fun r =>
  ret ⟨lo.link0, lo.onC2, ![x.1, x.2, f.1, M.r8 t (ch 12), r.1, r.2],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc c.pa, c.lp, c.va⟩, lo.omega]⟩

/-- `Fits P xlink` says that the parts `P` of the inner proof use this machine with the link `xlink`. The parts share its
basis `β` of bit weights, its `n` and its `lr0`, their data are wired as `M.Wired` requires, their rows are `M.Rows`,
and their count holds exactly when `M.Count` does. Group 1 of the opening has `hc + 1` as its message bits and `kappa`
as its column bits, and the machine of `P` is `M.machine xlink`. -/
def Fits (P : Parts K E) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.β = M.β ∧ P.n = M.n ∧ P.lr0 = M.lr0 ∧ P.g₁.logMsg = M.hc + 1 ∧ P.g₁.kappa = M.kappa ∧
    M.Wired P.data ∧ P.machine = M.machine xlink ∧ P.Rows = M.Rows ∧ (P.Count ↔ M.Count)

omit [Algebra K E] in
/-- `Lines Q W κ` states the error bounds of the arithmetic table's rounds over a field of `Q` elements, where `W` bounds
the integer size of a row. It requires `W` to be at least 2^56, which covers rows with cells, and at least both sides
of a link row: 4 · 2^`n` (2^23 - 1)(2^23 + 31) and 2^23 - 1 + q (2^`KB` - 1) + 4 · 2^`n` (2^23 - 1) 2^13. It requires
the error of R0, (W + 2^23 + 2 · 2^`n` + 38 + 2^(`lclear` + 1) + 2^(`lr` + 1)) / Q times the chance of passing its
nonce, to be at most `κ`. It also requires the error 2^22 / Q of R3's twist to be at most `κ`, and `lck` + 12 to be at
most 127, so that the other rounds have degree at most 127. -/
def Lines (Q W : ℕ) (κ : ℚ) : Prop :=
  2 ^ 56 ≤ W ∧ 4 * 2 ^ M.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) ≤ W ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ M.KB - 1) + 4 * 2 ^ M.n * (2 ^ 23 - 1) * 2 ^ 13 ≤ W ∧
    ((W + 2 ^ 23 + 2 * 2 ^ M.n + 38 + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) : ℕ) : ℚ) / Q *
      pass M.grind ≤ κ ∧
    (2 ^ 22 : ℚ) / Q ≤ κ ∧ M.lck + 12 ≤ 127

end Rm

/-- The rounds R0 to R8 are sound, given a sound link. Take any field `E` of characteristic 2 over `K`, and parts `P` that
fit a well-formed machine `M` with the link `xlink`. Assume that the round errors of `M` satisfy `Lines` with width
`W` and bound `κ`, and that `xlink` is sound with error `κ`. Then each round keeps a false row false except with
chance at most `κ` (`P.MachineOk κ`), and the machine refuses a false count with the same bound (`P.CountOk κ`). -/
def MachineStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (W : ℕ) (κ : ℚ),
    M.Ok → M.Fits P xlink → M.Lines (Fintype.card E) W κ → P.XLinkOk κ xlink →
    P.MachineOk κ ∧ P.CountOk κ

end Aggregate.Iop.Inner
