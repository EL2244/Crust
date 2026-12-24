import Aggregate.Inner.Statement.Machine
import Aggregate.Unregistered.Statement.Inner.Rows
/-! # The arithmetic table's verifier for unregistered keys

This module lists steps R0 to R8 of section 6 of specs/aggregate-inner-proof.md, with the changes of section 5 of specs/unregistered-keys.md. The link block has
2^12 rows, the block WA joins steps R2 and R5, and step R7
does not run. The listing starts at the nonce of R0, after the sample of O3, and the link is a parameter `xlink`. The
module ends with two statements: the soundness of these steps given a sound link, and a control for true rows. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees
open scoped Classical

namespace Aggregate.Iop.Inner.Any

namespace Rm
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E]

/-- A claim on the oracle O3, written as a claim of group 1 of the opening. Column 2^(`kappa` - 1) + i takes the weight
`wc` of the i-th sent column (g, w, h) in `kept`, and every other column takes weight zero. The row point is the half
coordinate `y` followed by `prow`, the bit weights are `wbit`, and the value is `val`. -/
def onC3 (wc : ℕ × ℕ × ℕ → E) (wbit : ℕ → E) (y : E) (prow : ℕ → E) (val : E) : Claim E :=
  ⟨fun c => if 2 ^ (M.kappa - 1) ≤ c ∧ c - 2 ^ (M.kappa - 1) < M.kept.length then
      wc (M.kept.getD (c - 2 ^ (M.kappa - 1)) 0) else 0,
    wbit, fun k => if k = 0 then y else prow (k - 1), val⟩

/-- The column weights of Region(g0, p, ww) in section 6 of specs/aggregate-inner-proof.md. Column `x` = (g, w, h) takes
`ww` at w times eq(p[hc..le], h) if g = `g₀`, and zero otherwise. -/
def region (g₀ : ℕ) (p ww : ℕ → E) (x : ℕ × ℕ × ℕ) : E :=
  if x.1 = g₀ then ww x.2.1 * eqv (M.le - M.hc) (drop M.hc p) x.2.2 else 0

/-- The bit weights that read a word as a field element, written X^l in the specification. Bit `l` below 64 takes the
image in `E` of `M.β` at `l`, and every later bit takes zero. -/
noncomputable def k64 [Algebra K E] (l : ℕ) : E :=
  if h : l < 64 then algebraMap K E (M.β ⟨l, h⟩) else 0

/-- The table lf of step R6, at `x` = l + 64 (w' + 8 (g + 2^`cut` hf)) for bit l of word w' of group g in half hf. For
2^`hb` <= g < 2^(`hb` + 1) it is (eta_t^q_hf)^(2^e) with (t, e) = divmod(64 w' + l, 40) if t < 9 and e < `KB`, and 1
otherwise. For other groups, with v = 0 below 2^`hb` and v = g + 1 - 2^(`hb` + 1) above, it is zb(v, t)^(2^e) with (t,
e) = divmod(64 w' + l, 32) if v < 9, t < 9 and e < 23, and 1 otherwise. -/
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

/-- Step R1, the zerocheck of all row equations at the point (u1, u1^2, u1^4, ...) of `lr` + 1 coordinates. It runs `lr` +
1 rounds of degree 4 from the claim 0, reads LT, LL0, NL0, Rt and Rk, and makes the test of R1 with `eL` the product
over 12 <= i < `lr`. It returns the point xi' and the five values. -/
noncomputable def r1 (η₀ u₁ : E) : Prot (B2 E) :=
  (machRounds (polyRound 4) (List.range (M.lr + 1)) 0).bind fun o =>
  send (Fin 5 → E) fun v =>
  let eL := ∏ i ∈ Ico 12 M.lr, (1 + o.2 i)
  check (o.1 = eqPt (M.lr + 1) (fun k => u₁ ^ 2 ^ k) o.2 *
    (v 0 + (eL * v 1 + 1 + eL) + 1 + eqv M.lr o.2 M.one * (η₀ + 1) +
      v 3 * v 4 * (eL * v 2 + 1 + eL))) <|
  ret ⟨o.2, v 0, v 1, v 2, v 3, v 4⟩

/-- Step R2, from the point `x` = xi' and the value `lt` = LT. It reads LM, runs Dense of height 5 together with the draw
`lam`, runs `lc` + 1 plain rounds, reads wm and u, and makes the test of R2, where `W₁` sums the blocks WE and WA, and
WK if `WkOut` holds. It returns the point `pc`, the value u and the leaving claim on the wiring gamma. -/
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
  let W₁ := blk M.we (M.n + 2) M.wec + (if M.WkOut then blk M.wk M.n M.wkc else 0) + blk M.wa (M.n + 3) M.wac
  check ((eq1 (x M.lr) (pc M.lc) * W₁ + lam * eq1 (o.2 M.lmc) (pc M.lc) * v.1) * v.2 = r.1) <|
  ret (pc, v.2, ⟨1, skip M.lmc o.2, pc, v.1⟩)

/-- Step R3, from the claim `u` + 1 at the point `pc` of `lc` + 1 coordinates. It runs five product layers of arities 2,
4, 4, 4, 4 and the rounds that give `pa`, tests the 23 pairs (b_k, u_k), runs the twist on `lc` + 5 coordinates, and
runs `l3` + 2 rounds on the limbs. It returns v, va, the points xp, `pa` and lp, and the values d_0..d_63. -/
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

/-- Steps R4 and R5, with `pb`, `pk` and `lam` drawn in one round. R5 runs `lv1` + 1 plain rounds and batches v with six
values, where the fifth is zero and the sixth is Ua + 1 on the block WA with half coordinate 0. It returns the claim
of R4 on O3, the point `px`, the value uv and the leaving claim on the wiring beta. -/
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
      lam ^ 4 * (lo.gkVal + 1) + lam ^ 6 * (lo.gaVal + 1))).bind fun r =>
  send (E × E) fun v =>
  let px := r.2
  let A (p : ℕ → E) (l c₀ : ℕ) (y : E) : E :=
    eqPt l p px * eqv (M.lv1 - l) (drop l px) (c₀ >>> l) * eq1 y (px M.lv1)
  check ((eq1 (c.xp M.lc) (px M.lv1) * v.1 + lam * A b.pt M.lr 0 (b.pt M.lr) +
      lam ^ 2 * A b.pt M.lr (2 ^ M.lr) (b.pt M.lr) + lam ^ 3 * A lo.gPt (M.n + 2) M.we lo.half +
      lam ^ 4 * A lo.gkPt M.n M.wk lo.half + lam ^ 5 * A pk M.lck M.ck (pk M.lck) +
      lam ^ 6 * A lo.gaPt (M.n + 3) M.wa 0) * v.2 = r.1) <|
  ret (limbs, px, v.2, ⟨2, skip M.lc c.xp, px, v.1⟩)

/-- Step R6, from the claim `uv` + 1 at the point `px`. It runs the product tree, tests the table claim against `leafH`,
reads vt, vp and vm, draws `y` together with u and u' of links 1 and 3, and tests the three values against the bit
claim. It returns the two claims of R6 on O3, then u and u'. -/
noncomputable def r6 (η px : ℕ → E) (uv : E) : Prot (Claim E × Claim E × E × E) :=
  (tree4 M.lm (M.cut + 1) (M.cut + 4) (uv + 1, px)).bind fun o =>
  check (o.TableHolds (M.cut + 4) (M.leafH η)) <|
  send (E × E × E) fun v => draw (E × E × E) fun d =>
  let y := d.1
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
    M.onC3 (M.region 0 e₂ ww) (eqv 6 o.bit) (pg M.cut) e₂ v.2.2, d.2)

variable [Algebra K E]

/-- The claim of step R8, which ties the region CLEAR of O3 to the clear items `t`. The point is (u0, u0^2, u0^4, ...),
with `lclear` address coordinates and then one for the half, and the bit weights are `k64`. The value is the extension
at this point of the words `clearWord` over both halves. -/
noncomputable def r8 (t : Items K) (u₀ : E) : Claim E :=
  let ζ : ℕ → E := fun k => u₀ ^ 2 ^ k
  let e : ℕ → E := fun k => if 3 + k < M.lclear then ζ (3 + k) else 0
  M.onC3 (M.region 3 e (eqv 3 ζ)) M.k64 (ζ M.lclear) e
    (extHalves M.lclear ζ (ζ M.lclear) fun π j => algebraMap K E (M.clearWord t π j))

/-- Steps R0 to R8 on the clear items `t`, without R7 and without the sample of O3 that opens R0. After the nonce set by
`M.grind` it makes the 14 draws of R0, requires eta_i != 0 for i < 9 and chi != 1, and runs R1, the link `xlink` on
xi'[0..12] and the half coordinate, then R2 to R6. It returns links 0 and 2, the link's claim on O2, four claims on O3
(the two of R6, R4, R8), the leaving claims on gamma, beta, alpha and omega, and the draws u and u'. -/
noncomputable def machine (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (t : Items K) :
    Prot (Machine E) :=
  ground M.grind (Fin 14 → E) fun dr =>
  let ch := point dr
  check ((∀ i < 9, ch i ≠ 0) ∧ ch 9 ≠ 1) <|
  (M.r1 (ch 0) (ch 13)).bind fun b =>
  (xlink (fun k => if k < 12 then b.pt k else b.pt M.lr) b.ll b.nl).bind fun lo =>
  (M.r2 b.pt b.lt).bind fun g =>
  (M.r3 g.1 g.2.1).bind fun c =>
  (M.r45 b lo c).bind fun f =>
  (M.r6 ch f.2.1 f.2.2.1).bind fun x =>
  ret ⟨lo.link0, lo.link2, lo.onC2, ![x.1, x.2.1, f.1, M.r8 t (ch 12)],
    ![g.2.2, f.2.2.2, ⟨3, skip M.lc c.pa, c.lp, c.va⟩, lo.omega], x.2.2.1, x.2.2.2⟩

/-- The parts `P` of the inner verifier match the parameters `M`. They agree on `β`, `n` and `lr0`, group 1 has `hc` + 1
row bits and the same `kappa`, and `M.Wired` holds for the data of `P`. The steps of `P` on the arithmetic table are
`M.machine xlink`, and its row predicate is `M.Rows`. -/
def Fits (P : Parts K E) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) : Prop :=
  P.β = M.β ∧ P.n = M.n ∧ P.lr0 = M.lr0 ∧ P.g₁.logMsg = M.hc + 1 ∧ P.g₁.kappa = M.kappa ∧
    M.Wired P.data ∧ P.machine = M.machine xlink ∧ P.Rows = M.Rows

omit [Algebra K E] in
/-- The numeric conditions for a round error `κ`, where `Q` is the size of the challenge field and `W` bounds the integers
in a row. `W` is at least each of 2^56, 4 * 2^`n` * (2^23 - 1) * (2^23 + 31), 8 * 2^`n` * (2^23 - 1)^2 and 2^23 - 1 +
q * (2^`KB` - 1) + 4 * 2^`n` * (2^23 - 1) * 2^13, with q = `prime 0`. The error of R0, which is (`W` + 2^23 + 9 +
2^(`lclear` + 1) + 2^(`lr` + 1)) / `Q` times the chance `pass M.grind` of passing its nonce, and the error 2^22 / `Q`
of the twist of R3 are each at most `κ`, and `lck` + 13 <= 127. -/
def Lines (Q W : ℕ) (κ : ℚ) : Prop :=
  2 ^ 56 ≤ W ∧ 4 * 2 ^ M.n * (2 ^ 23 - 1) * (2 ^ 23 + 31) ≤ W ∧ 8 * 2 ^ M.n * (2 ^ 23 - 1) ^ 2 ≤ W ∧
    2 ^ 23 - 1 + prime 0 * (2 ^ M.KB - 1) + 4 * 2 ^ M.n * (2 ^ 23 - 1) * 2 ^ 13 ≤ W ∧
    ((W + 2 ^ 23 + 9 + 2 ^ (M.lclear + 1) + 2 ^ (M.lr + 1) : ℕ) : ℚ) / Q * pass M.grind ≤ κ ∧
    (2 ^ 22 : ℚ) / Q ≤ κ ∧ M.lck + 13 ≤ 127

end Rm

/-- Soundness of the steps on the arithmetic table, for every field `K` over GF(2) and every finite extension field `E` of
characteristic 2. The hypotheses are that `M` is well formed (`M.Ok`), that `P` fits `M` and `xlink`, that `M.Lines`
holds for the size of `E`, some `W` and `κ`, and that the link is sound at `κ` (`P.XLinkOk`). The first conclusion is
`P.MachineOk κ`: false rows lead to a false outgoing claim, up to the round error `κ`. The second conclusion is
`P.DrawsOk`: the draws u and u' come after all messages of these steps. -/
def MachineStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (W : ℕ) (κ : ℚ),
    M.Ok → M.Fits P xlink → M.Lines (Fintype.card E) W κ → P.XLinkOk κ xlink → P.MachineOk κ ∧ P.DrawsOk

/-- The control for `MachineStmt`. It assumes that `M` is well formed, that `P` fits `M` and `xlink`, that the link is
live at `δ` (`P.XLinkLive`), that `b` satisfies `On` for group 1 and the columns of O2 and O3, and that the rows hold
on `t`, `a` and `b`. It also assumes 0 <= `δ` < p (1 - 10 / |E|), where p is the chance of passing the nonce of R0 and
10 counts the tests on its draws. Then `P.machine t` is not `Doomed` at `δ` for the goal `P.MachineTrue`: some prover
passes each round with a chance above `δ` and hands on true claims. -/
def MachineLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (M : Rm K) (xlink : (ℕ → E) → E → E → Prot (LinkOut E)) (δ : ℚ)
    (t : Items K) (a b : Tab K),
    M.Ok → M.Fits P xlink → P.XLinkLive δ xlink → 0 ≤ δ →
    δ < pass M.grind * (1 - 10 / Fintype.card E) → On P.g₁ (P.ids₂ ∪ P.ids₃) b → M.Rows t a b →
    ¬ Doomed (ENNReal.ofReal δ) (fun m => P.MachineTrue m a b) (P.machine t)

end Aggregate.Iop.Inner.Any
