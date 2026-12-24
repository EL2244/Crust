import Aggregate.Inner.Statement.Link
import Aggregate.Unregistered.Statement.Inner.LinkDefs
/-! # The link with four sides, for unregistered keys

This module defines the link of the inner verifier for unregistered keys, as a protocol over a finite field `E`. It
follows section 7 of specs/aggregate-inner-proof.md, with the changes to steps 2 and 5 to 8 in section 5 of specs/unregistered-keys.md. The argument `n` is nu,
a point lists its lowest coordinate first, and p[i..j] is
coordinates i to j - 1. The module ends with two statements: the link keeps a false value false, and, as a control,
true values pass. -/

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Inner.Trees
open Aggregate.Iop.Inner.XLink (cat frm sqrt horner cs onC2)

variable {E : Type} [Field E] [Fintype E]

/-- The weight in the check of step 5 of the link: the sum over o < 25 of eq(o2, o) cs_o eq(sqrt^ex(o)(pr), pt). The
factor cs_o is `cs g h o`, for the challenges `g` and `h` of step 4. The last eq runs over all 14 coordinates of `pr`
and `pt`. -/
def wp (g h : E) (pr pt o2 : ℕ → E) : E :=
  ∑ o ∈ range 25, eqv 5 o2 o * cs g h o * ∏ k ∈ range 14, (1 + sqrt^[ex o] (pr k) + pt k)

/-- The function Mix of steps 7 and 8 of the link: (1 + s1) ((1 + s0) eq(low[n-4..n-3], 0) x + s0 eq(low[n-6..n-3], 0) y)
+ s1 (1 + hf) z. The point `low` has n - 3 coordinates, `s0` and `s1` are the two side coordinates, and `hf` is the
half coordinate. -/
def mix (n : ℕ) (low : ℕ → E) (s0 s1 hf x y z : E) : E :=
  (1 + s1) * ((1 + s0) * (∏ k ∈ Ico (n - 4) (n - 3), (1 + low k)) * x +
    s0 * (∏ k ∈ Ico (n - 6) (n - 3), (1 + low k)) * y) + s1 * (1 + hf) * z

/-- Step 8 of the link, on the table claim (`rb`, `tp`, `rt`, `dv`) with n + 8 coordinates: it refuses if some dn_k = 1 +
tp_k + rt_k is zero, puts tp'_k = tp_k rt_k / dn_k, divides `dv` by the product of the dn_k, and runs EqR_4 by rising
index on the n + 4 coordinates of tp' outside seg to reach p = (nib', low', s0', s1', half'). It reads x_0..x_3,
requires prod_b (1 + rb_b x_b) to equal the claim, draws nu_0 and nu_1, reads Gv, Kv and Ua, and requires sum_b
eq((nu_0, nu_1), b) x_b to equal `mix` of the three values at p. It returns the point (nu_0, nu_1) || p, the
coordinate half' and the three values. -/
noncomputable def bases (n : ℕ) (rb tp rt : ℕ → E) (dv : E) : Prot ((ℕ → E) × E × E × E × E) :=
  let dn : ℕ → E := fun k => 1 + tp k + rt k
  let tp' : ℕ → E := fun k => tp k * rt k * (dn k)⁻¹
  check (∏ k ∈ range (n + 8), dn k ≠ 0) <|
  (overCoords (eqRound 4) (List.range (n + 4))
    (dv * (∏ k ∈ range (n + 8), dn k)⁻¹, cat (n + 1) tp' (frm (n + 5) tp'))).bind fun s =>
  send (Fin 4 → E) fun x => check (∏ b : Fin 4, (1 + rb b * x b) = s.1) <|
  draw (Fin 2 → E) fun ν => send (E × E × E) fun v =>
  check (∑ b : Fin 4, eqv 2 (point ν) b * x b =
    mix n (frm 4 s.2) (s.2 (n + 1)) (s.2 (n + 2)) (s.2 (n + 3)) v.1 v.2.1 v.2.2) <|
  ret (cat 2 (point ν) s.2, s.2 (n + 3), v)

/-- Link 0, the claim on the plane block with value `v` and slot point bit[2..6] || low. Put wd = row[4..6] || bit[0..2]
|| row[8..14]. The weight on bit b of word w is eq(row[6..8] || row[0..4], b) times eq(wd[0..8] || (1, 1, 1, 1) ||
wd[8..10], w), on 6 and 14 coordinates. -/
def onBlockL (row bit low : ℕ → E) (v : E) : Link E :=
  let wd := cat 2 (frm 4 row) (cat 2 bit (frm 8 row))
  ⟨cat 4 (frm 2 bit) low,
    fun b w => eqv 6 (cat 2 (frm 6 row) row) b * eqv 14 (cat 8 wd (cat 4 (fun _ => 1) (frm 8 wd))) w, v⟩

/-- Link 2, the claim on lane 31 with value `v` and slot point bit[3..6] || low. Put pa = row[6..14] || s0. The weight on
bit b of word w is eq(row[0..6], b) times eq(pa[0..7] || bit[0..3] || pa[7..9], w), on 6 and 12 coordinates. -/
def onLane (row bit low : ℕ → E) (s0 v : E) : Link E :=
  let pa := cat 8 (frm 6 row) fun _ => s0
  ⟨cat 3 (frm 3 bit) low, fun b w => eqv 6 row b * eqv 12 (cat 7 pa (cat 3 bit (frm 7 pa))) w, v⟩

/-- Steps 6 to 8 of the link, from the claim `P` on the plane roots at the row point u[0..6] || pp[0..4] and the position
pp[4..10] || y, where `y` is the half coordinate. It runs Dense(n + 1) and Bottom(n + 4) with word coordinates (low,
seg, s0, s1, half), reads VL, VK and VA, requires the value of the bit claim to equal their `mix` at the claim's
point, and runs `bases`. It returns link 0, link 2 and the claim on O2, all at row* = row' || seg*, then the given
claim `omega`, the point of `bases` three times (for gp, kp and ap), its half coordinate and Gv, Kv, Ua. -/
noncomputable def roots (n : ℕ) (g : Group) (u pp : ℕ → E) (y P : E) (omega : Leaving E) : Prot (LinkOut E) :=
  (dense 10 7 (n + 1) (P, cat 6 u (cat 10 pp fun _ => y))).bind fun l =>
  (bot 10 (n + 4) l).bind fun o =>
  let row := cat 10 o.row fun k => if k < 4 then o.word (n - 3 + k) else 0
  send (E × E × E) fun v =>
  check (o.value = mix n o.word (o.word (n + 1)) (o.word (n + 2)) (o.word (n + 3)) v.1 v.2.1 v.2.2) <|
  (bases n o.rb o.tp o.rt o.dv).map fun t =>
  ⟨onBlockL row o.bit o.word v.1, onLane row o.bit o.word (o.word (n + 1)) v.2.2,
    onC2 n g row o.bit o.word (o.word (n + 3)) v.2.1, omega, t.1, t.1, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- The whole link, from the point xi'[0..12] with its half coordinate `xi 12`, the values LL0 (`ll`) and NL0 (`nl`), and
group 1 of the opening (`g`). Steps 1 to 5 draw w, run Dense(5) on LL0 + w (LL0 + NL0), read and check fv_0..fv_24,
draw g and h, run 29 Plain rounds, read P0 and Av, and require the claim to equal `wp` times Av (P0 + 1). It then runs
`roots` on P0 with half coordinate pt_13, and passes on the claim on omega with row point o2 || pt[6..], column point
pp and value Av. -/
noncomputable def xlink (n : ℕ) (g : Group) (xi : ℕ → E) (ll nl : E) : Prot (LinkOut E) :=
  draw E fun w =>
  (dense 6 8 5 (ll + w * (ll + nl), cat 10 xi (cat 1 (fun _ => w) (frm 10 xi)))).bind fun l =>
  let o1 := frm 6 l.2
  let pr := cat 6 l.2 (frm 11 l.2)
  send (Fin 25 → E) fun f => check (l.1 + 1 = ∑ o : Fin 25, eqv 5 o1 o * f o) <|
  draw (E × E) fun gh =>
  let fv := Function.update (point f) 5 (f 5 + gh.2 ^ 32 * f 24)
  (plainRounds 29 (horner gh.1 fv 23)).bind fun s =>
  let d := s.2
  let pt : ℕ → E := fun k => if k < 6 then d (5 - k) else d k
  let o2 : ℕ → E := fun k => d (18 - k)
  let pp : ℕ → E := fun k => if k < 4 then d (22 - k) else d (19 + k)
  send (E × E) fun pa => check (s.1 = wp gh.1 gh.2 pr pt o2 * pa.2 * (pa.1 + 1)) <|
  roots n g pt pp (pt 13) pa.1 ⟨4, cat 5 o2 (frm 6 pt), pp, pa.2⟩

/-- The conditions on sizes that the link needs: 6 <= n, and the row bits `g.logMsg` = hc + 1 of group 1 lie between n + 1
and n + 9. A column of O2 then holds nc = 2^(hc - n) of the 256 planes. The last condition, n + 9 - `g.logMsg` <=
`g.kappa` - 1, says that 256/nc column numbers fit in `g.kappa` - 1 bits. -/
def Sizes (n : ℕ) (g : Group) : Prop :=
  6 ≤ n ∧ n + 1 ≤ g.logMsg ∧ g.logMsg ≤ n + 9 ∧ n + 9 - g.logMsg ≤ g.kappa - 1

/-- The link keeps a false value false: `xlink P.n P.g₁` satisfies `P.XLinkOk κ`. The claim is for every field `K` over
GF(2), every finite field `E` of characteristic 2 and all `P : Parts K E` with `Sizes P.n P.g₁`. The error bound `κ`
is any rational of at least 2^23 / |E|. The number 2^23 is the degree of the link's twist in section 11 of specs/aggregate-inner-proof.md. -/
def XLinkStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (κ : ℚ), Sizes P.n P.g₁ → 2 ^ 23 / (Fintype.card E : ℚ) ≤ κ → P.XLinkOk κ (xlink P.n P.g₁)

/-- The control for `XLinkStmt`: `xlink P.n P.g₁` satisfies `P.XLinkLive δ`, which says that true values pass the link.
The claim is for every field `K` over GF(2), every finite field `E` of characteristic 2 and all `P : Parts K E` with
`Sizes P.n P.g₁`. The parameter `δ` is any rational with 0 <= δ < 1 - 1/|E|. Only the refusal at dn_k = 0 in step 8
can stop true values. -/
def XLinkLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] (P : Parts K E)
    (δ : ℚ), Sizes P.n P.g₁ → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
    P.XLinkLive δ (xlink P.n P.g₁)

end Aggregate.Iop.Inner.Any.XLink
