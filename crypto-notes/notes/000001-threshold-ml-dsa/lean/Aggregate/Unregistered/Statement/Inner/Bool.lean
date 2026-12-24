import Aggregate.Inner.Statement.BoolHalf
import Aggregate.Unregistered.Statement.Inner.Defs
import Aggregate.Unregistered.Statement.Key.WideDefs
/-! # The Boolean half of the inner proof for unregistered keys

This module defines the Boolean half and the closing rounds of the inner verifier for unregistered keys, as in section
5 of specs/unregistered-keys.md, which amends section 8 of specs/aggregate-inner-proof.md. A slot has 2^17 words and
two circuits fill it, `blockCirc` and `sigCirc` (section 4 of specs/unregistered-keys.md). The record `B
: Bool8` supplies the generator `x`, the constants of the Boolean half and the count `s` of used slots. Its fields `c`
and `msg` are not read, since neither circuit has a public constant. The module ends with a statement of soundness and
its control. -/

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap)
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc)
open scoped Classical

namespace Aggregate.Iop.Inner.Any

/-- Word `j` of slot `i` of the table `a`, read as a 64-bit word in the basis `β`. A slot has 2^17 words, so the value is
zero for `j` from 2^17 on. -/
noncomputable def words {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (n lr0 : ℕ) (a : Tab K) (i j : ℕ) : W :=
  if j < 2 ^ 17 then BitVec.ofNat 64 (wordNat β (slot n lr0 a i j)) else 0

/-- The table T of the circuit `c` (section 8 of specs/aggregate-inner-proof.md), at the row `ρ` = b' + 64 k + 128 idx,
with k a bit, and the column `col` = b + 64 j. It adds 1 for each term of the expression at (k, idx) that puts bit b
of word j on bit b'. In characteristic 2 the sum is the parity of the count of such terms. -/
noncomputable def tOf (E : Type) [Field E] (c : CCirc) (ρ col : ℕ) : E :=
  ((exprAt c (ρ / 64 % 2) (ρ / 128)).terms.map fun t =>
    if puts t (col / 64) (col % 64) (ρ % 64) then (1 : E) else 0).sum

/-- The table Kc of the circuit `c` at the row `ρ` = b' + 64 k + 128 idx, with k a bit. It is bit b' of the constant of
the expression at (k, idx), as 0 or 1 in `E`. -/
def kOf (E : Type) [Field E] (c : CCirc) (ρ : ℕ) : E :=
  if (exprAt c (ρ / 64 % 2) (ρ / 128)).konst.getLsbD (ρ % 64) then 1 else 0

/-- Tables 8 and 9 of the stack (section 5 of specs/unregistered-keys.md) as one table, with column bit 20 choosing between them. Columns below 2^19 hold T of `sigCirc`, and
columns from 2^19 to below 2^20 hold T of `blockCirc`. Columns 2^20 and 2^20 + 2^19 hold Kc of `sigCirc` and of
`blockCirc`, and all other columns are zero. -/
noncomputable def wideTable (E : Type) [Field E] (ρ col : ℕ) : E :=
  if col < 2 ^ 19 then tOf E sigCirc ρ col
  else if col < 2 ^ 20 then tOf E blockCirc ρ (col - 2 ^ 19)
  else if col = 2 ^ 20 then kOf E sigCirc ρ
  else if col = 2 ^ 20 + 2 ^ 19 then kOf E blockCirc ρ else 0

/-- The circuit of slot `j` when `s` slots are used. It is `fullCirc` with every constant of an expression and every round
constant kept if `j < s`, and set to zero otherwise. -/
def inSlot (s j : ℕ) : CCirc := remap fullCirc (fun _ k => if j < s then k else 0) fun r => if j < s then r else 0

section Forms
variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

/-- For each slot `j` below 2^`n`, the words of that slot in the table `a` meet the circuit `inSlot s j`. -/
def Circuit [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (n lr0 s : ℕ) (a : Tab K) : Prop :=
  ∀ j < 2 ^ n, (inSlot s j).check (words β n lr0 a j)

/-- The conditions on the constants of the Boolean half that soundness uses. The element `B.A` is a root of x^8 + x^4 +
x^3 + x + 1, and the 64 products of a power of `B.A` below 8 with each of `B.t₁`, `B.t₂`, `B.t₃` to the power 0 or 1
are linearly independent over GF(2). The elements 1 and `B.Y` are linearly independent over `K`, and `β z` is `B.x` to
the power z. -/
def Consts [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) : Prop :=
  B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0 ∧
  LinearIndependent (ZMod 2) (fun p : Fin 8 × Fin 2 × Fin 2 × Fin 2 =>
    B.A ^ (p.1 : ℕ) * B.t₁ ^ (p.2.1 : ℕ) * B.t₂ ^ (p.2.2.1 : ℕ) * B.t₃ ^ (p.2.2.2 : ℕ)) ∧
  LinearIndependent K ![(1 : E), B.Y] ∧ ∀ z, β z = B.x ^ (z : ℕ)

/-- The product of coordinates 8 to 11 of `r`. It is the specification's pi_x at the point r_x, and its F at the point pj. -/
def top (r : ℕ → E) : E := ∏ i ∈ Ico 8 12, r i

/-- The value eq(r[7..12], p[7..12]), which is the specification's eh_x when `r` is r_x and `p` begins with pj. -/
def eh (r p : ℕ → E) : E := ∏ i ∈ Ico 7 12, (1 + r i + p i)

/-- The specification's bs_x = eh_x + pi_x F eq(r_x[7], pj_7), with `r` for r_x and `p` beginning with pj. -/
def bs (r p : ℕ → E) : E := eh r p + top r * top p * (1 + r 7 + p 7)

/-- The values RR (`rr`) and Kr (`kr`) of the closing rounds, for five calls of the permutation at the steps 24 u, with
the step weights on the first 7 coordinates of `D.rt` and `D.zt`. In `rr` the point `p` lists pj[0..17] and then ps,
et reads pj[0..7], and `el` reads pj[12..17]. The side with a_4 takes the factor `eh D.rt p`, the other side takes `eh
D.zt p`, and `kr` takes no such factor. -/
def rr (p : ℕ → E) : E :=
  let ps := drop 17 p
  let el := eqv 5 (drop 12 p)
  let sh := fun q => ∑ u ∈ range 5, ∑ j ∈ Ico 1 24, eqv 7 q (24 * u + j) * eqv 7 p (24 * u + j - 1)
  eh D.rt p * (D.al 4 * (Bool8.pulled D B.wb0 ps el * sh D.rt + (∑ l ∈ range 25, el l * B.wo l) * Bool8.cr D ps 0 *
    ∑ u ∈ range 5, ∑ j ∈ range 24, eqv 7 D.rt (24 * u + j) * eqv 7 p (24 * u + j))) +
  eh D.zt p * (Bool8.pulled D (B.wb1 D) ps el * sh D.zt)

@[inherit_doc rr] def kr : E :=
  D.al 4 * B.wo 0 * ∑ u ∈ range 5, ∑ j ∈ range 24, eqv 7 D.rt (24 * u + j) *
    ∑ b ∈ range 64, if (Zerocheck.RC.getD j 0).getLsbD b then D.lag b else 0

/-- Side `x` of the weight wrow of section 8 of specs/aggregate-inner-proof.md, at the point `zc` = (b': 6, c, idx: 13).
The circuit has 2^`tl` steps and `U` calls of the permutation, with call u at step `t0 u`. Side 0 is the part with a_4
and reads `D.rt`, and side 1 is the rest and reads `D.zt`. -/
def wrow (tl U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) (zc : ℕ → E) : E :=
  let idx := drop 7 zc
  let sel := eqv 3 idx
  let yb := eqv 4 (drop 3 idx)
  let Q := fun q => ∑ t ∈ range 64, eqv 6 (drop 7 idx) t * eqv tl q t
  let Bk := fun q => ∑ u ∈ range U, eqv 8 (drop 5 idx) u * eqv tl q (t0 u)
  if x = 0 then
    (1 + zc 6) * (Bool8.cr D zc 0 *
      (D.al 4 * (sel 2 + B.g 1 * sel 5) * (∑ y ∈ range 16, yb y * B.zk (16 + y)) * Q D.rt)) +
    zc 6 * (D.al 4 * Bool8.pulled D B.wb0 zc (eqv 5 idx) * Bk D.rt)
  else
    (1 + zc 6) * (Bool8.cr D zc 0 * ((D.al 0 * sel 0 + D.al 1 * sel 1 + B.g 1 * D.al 2 * sel 3 + D.al 3 * sel 4) *
      (∑ y ∈ range 16, yb y * eqv 5 D.zy (16 + y)) * Q D.zt)) +
    zc 6 * (Bool8.pulled D (B.wb1 D) zc (eqv 5 idx) * Bk D.zt)

/-- The two sides of `wrow` for each of the two circuits. `wb` serves the block circuit, with 2^7 steps and five calls of
the permutation at the steps 24 u. `ws` serves the signature circuit, with 2^8 steps and call u < 10 at the step 128
floor(u / 5) + 24 (u mod 5). -/
def wb : Fin 2 → (ℕ → E) → E := wrow B D 7 5 fun u => 24 * u
@[inherit_doc wb] def ws : Fin 2 → (ℕ → E) → E := wrow B D 8 10 fun u => 128 * (u / 5) + 24 * (u % 5)

/-- The term of link `q` in the value known, without its coin lw_q. It is the extension of the weight `l.wt` at ps and at
the first `linkLen q` coordinates of pj, times eq(pj[len..17], base >> len) with len = `linkLen q` and base =
`linkBase q`. The point `p` lists pj[0..17] and then ps. -/
def linkWeight (q : Fin 4) (l : Link E) (p : ℕ → E) : E :=
  (∑ b ∈ range 64, ∑ j ∈ range (2 ^ linkLen q), eqv 6 (drop 17 p) b * eqv (linkLen q) p j * l.wt b j) *
    ∏ k ∈ Ico (linkLen q) 17, if (linkBase q).testBit k then p k else 1 + p k

/-- The term of the sample of O1 in the value known, without its coin a_5. It is eq(p1w, pj) on 17 coordinates times the
product over k < 6 of 1 + ps_k (1 + X^(2^k)), with `B.x` for X. -/
def sampleWeight (p1w p : ℕ → E) : E :=
  (∏ k ∈ range 6, (1 + p (17 + k) * (1 + algebraMap K E B.x ^ 2 ^ k))) * eqPt 17 p1w p

/-- The column point of one circuit, ps || pj[0..tl] || pj[12..17], on `tl` + 11 coordinates, from a point `p` that lists
pj[0..17] and then ps. It is the specification's qs at `tl` = 8 and qb at `tl` = 7. -/
def own (tl : ℕ) (p : ℕ → E) : ℕ → E := fun k =>
  if k < 6 then p (17 + k) else if k < 6 + tl then p (k - 6) else p (12 + (k - (6 + tl)))

end Forms

section Listing
variable {K E : Type} [Field K] [Field E] [Algebra K E] [Fintype E] (B : Bool8 K E)

/-- The linear check and the closing rounds: it draws a_0..a_5 and lw_0..lw_3, runs 23 Plain rounds, reads `v`, requires 1
≤ s ≤ 2^`n`, and runs 20 Plain rounds. It then reads Tb, Kb, Ts, Ks, tests the closing equation over both sides and
both circuits, and draws `lam`, the specification's lb. It returns the claim on O1 with value `v` and the first two
claims that leave, whose column parts are qs || 0 || lb and qb || 0 || 1 || lb. -/
noncomputable def closing (n lr0 : ℕ) (l : Fin 4 → Link E) (p1w : ℕ → E) (z : E) (rt zo zt zy : ℕ → E)
    (f : Fin 4 → E) (cb : E) (moved : Fin 5 → E) : Prot (PointClaim E × Leaving E × Leaving E) :=
  draw (Fin 10 → E) fun d =>
  let a := point d
  let D : Drawn E := ⟨B.lag z, a, rt, zt, zy⟩
  (boolRounds plainStep (List.range 23) (a 0 * f 0 + a 1 * f 1 + a 2 * f 2 + a 3 * f 3 + a 4 * cb +
    a 5 * moved 4 + ∑ q : Fin 4, a (6 + q) * moved q.castSucc, 0)).bind fun s =>
  send E fun v =>
  let p := s.2
  let known := ∑ q : Fin 4, a (6 + q) * linkWeight q (l q) p + a 5 * sampleWeight B p1w p
  let e := (∑ j ∈ range B.s, eqv n zo j) * eqv 23 p 0
  check (1 ≤ B.s ∧ B.s ≤ 2 ^ n) <|
  (boolRounds plainStep (List.range 20) (s.1 + (rr B D p + known) * v + e * kr B D, 0)).bind fun t =>
  send (E × E × E × E) fun ⟨tb, kb, ts, ks⟩ =>
  check (t.1 = ∑ x : Fin 2, let r := if x = 0 then rt else zt
    wb B D x t.2 * (v * bs r p * tb + e * (1 + top r) * kb) + ws B D x t.2 * top r * (v * top p * ts + e * ks)) <|
  draw E fun lam =>
  ret (⟨drop lr0 p, drop 17 p, fun k => if k < n then zo k else p (k - n), v⟩,
    ⟨0, t.2, fun k => if k < 19 then own 8 p k else if k = 19 then 0 else lam,
      (1 + lam) * ts + lam * eqv 19 (own 8 p) 0 * ks⟩,
    ⟨0, t.2, fun k => if k < 18 then own 7 p k else if k = 18 then 0 else if k = 19 then 1 else lam,
      (1 + lam) * tb + lam * eqv 18 (own 7 p) 0 * kb⟩)

/-- The Boolean half of the inner verifier: the zerocheck, then `closing`. It draws `n` + 11 coordinates, reads the 63
values gs, draws z with five coins ub, and runs `n` slot rounds, 12 step rounds and 5 lane rounds. The slot rounds
also carry five claims, the four links `l` and then the sample of O1 with value `v₁` at the point `p₁`, which lists
p1s and then p1w. -/
noncomputable def boolean (n lr0 : ℕ) (l : Fin 4 → Link E) (p₁ : ℕ → E) (v₁ : E) :
    Prot (PointClaim E × Leaving E × Leaving E) :=
  draw (Fin (n + 11) → E) fun r =>
  let ro := point r
  let rt := fun k => if k = 0 then B.r0 else ro (n + k - 1)
  send (Fin 63 → E) fun gs =>
  draw (E × (Fin 5 → E)) fun zu =>
  (boolRounds (fun k (c : E × E) (m : (E × E) × E × E) x => (eqStep ro k c.1 m.1 x, plainStep k c.2 m.2 x))
    (List.range n).reverse
    ((B.skip gs zu.1, ∑ q : Fin 4, zu.2 q.castSucc * (l q).val + zu.2 4 * v₁), ro)).bind fun s₁ =>
  send (E × (Fin 5 → E)) fun m =>
  check (s₁.1.2 = ∑ q : Fin 4, zu.2 q.castSucc * eqPt n (l q).pl s₁.2 * m.2 q.castSucc +
    zu.2 4 * eqPt n p₁ s₁.2 * m.2 4) <|
  (boolRounds (eqStep rt) (List.range 12).reverse (s₁.1.1 + m.1, rt)).bind fun s₂ =>
  (boolRounds laneStep (List.range 5).reverse (s₂.1, 0)).bind fun s₃ =>
  send (Fin 4 → E) fun f =>
  check ((∑ y ∈ range 32, eqv 5 s₃.2 y * B.zk y) * (f 0 * f 1 + f 2 * f 3) = s₃.1) <|
  closing B n lr0 l (drop n p₁) zu.1 rt s₁.2 s₂.2 s₃.2 f m.1 m.2

end Listing

/-- The parts `P` use the definitions of this module. Their Boolean half is `boolean`, and their circuit condition is
`Circuit` with the count `B.s`. Their table 0 is `wideTable`, with 20 row bits and 21 column bits. -/
def Fills {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]
    (B : Bool8 K E) (P : Parts K E) : Prop :=
  P.boolean = boolean B P.n P.lr0 ∧ P.Circuit = Circuit P.β P.n P.lr0 B.s ∧
    P.data.rb 0 = 20 ∧ P.data.cb 0 = 21 ∧ P.data.tab 0 = wideTable E

/-- The Boolean half is sound for one fixed table. Let `E` be a finite field of characteristic 2 over `K`, and let
`P.Layout`, `Consts B P.β` and `Fills B P` hold. Let `κ₀` be at least 127 / |E| and at least (`P.n` + 11) / |E|. The
first bound covers the round of z and ub, and the second covers the first round, which draws `P.n` + 11 coordinates.
Then `P.BooleanOk κ₀` holds. -/
def BoolStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (B : Bool8 K E) (κ₀ : ℚ),
    P.Layout → Consts B P.β → Fills B P → (127 : ℚ) / Fintype.card E ≤ κ₀ →
    ((P.n + 11 : ℕ) : ℚ) / Fintype.card E ≤ κ₀ → P.BooleanOk κ₀

/-- This control says that true claims pass on a table that meets the circuit. Let `E` be a finite field of characteristic
2 over `K`, and let `P.Layout`, `Consts B P.β` and `Fills B P` hold. Let 0 ≤ `δ` < 1 and 1 ≤ `B.s` ≤ 2^`P.n`. Let the
table `a` meet `P.Circuit`, and let the four links `l` and the sample (`p`, `v`) be true of `a`. Then the Boolean half
is not `Doomed` at error `δ` for the goal that all three returned claims hold, the first on `a` and the other two on
`P.data`. -/
def BoolLiveStmt : Prop :=
  ∀ (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E] [CharP E 2]
    (P : Parts K E) (B : Bool8 K E) (δ : ℚ) (a : Tab K),
    P.Layout → Consts B P.β → Fills B P → 0 ≤ δ → δ < 1 → 1 ≤ B.s → B.s ≤ 2 ^ P.n → P.Circuit a →
    ∀ l p v, (∀ q, LinkAt P.β P.n P.lr0 q (l q) a) → Sample1 P.n P.lr0 p v a →
      ¬ Doomed (ENNReal.ofReal δ)
        (fun o => o.1.Holds P.β P.g₀ a ∧ o.2.1.Holds P.data ∧ o.2.2.Holds P.data) (P.boolean l p v)

end Aggregate.Iop.Inner.Any
