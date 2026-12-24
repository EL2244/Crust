import Aggregate.Circuit.Statement.Fidelity.Rows
import Aggregate.Unregistered.Statement.Fidelity.InnerDefs
/-! # The arithmetic table's checks as circuit rows, for unregistered keys

This module defines the programs that record the rows and the transcript calls by which the outer circuit runs steps
R1 to R8 of the inner verifier for unregistered keys. The steps are those of section 6 of specs/aggregate-inner-proof.md, with the changes of section 5 of
specs/unregistered-keys.md. It defines R1, R2 and R5
anew, since the link block has 2^12 rows and the table has the further block WA. It takes R3, R6 and the claims of R4
and R8 from the form with registered keys, and R7 does not run. -/

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Fidelity.Top (Chal B2 C3Claim RowsOut)

/-- The shape of the arithmetic table for unregistered keys. It extends `Rows.Shape` by `wa`, the first row of the block
WA, and `wac`, the first cell of that block. The definitions below take WA to have 2^(n + 3) rows, where `n` is the
field that holds nu. -/
structure Shape extends Rows.Shape where
  (wa wac : Nat)

variable {R : Type} [Add R] [Mul R] (O : Ops R) (S : Shape)

/-- The closing rows of R1, at the point `pt` = xi' and the values `v` = (LT, LL0, NL0, Rt, Rk). They put eL = the product
of 1 + xi'_i over 12 <= i < `lr`, LL = eL LL0 + eL + 1 and NL = eL NL0 + eL + 1. They require `claim` to equal LT + LL
+ 1 + eq(xi', ONE) (eta_0 + 1) + Rt Rk NL, times eq of `ch.xi` and `pt` over `lr` + 1 coordinates, the half included. -/
def r1End (ch : Chal R) (claim : Lc R) (pt v : Pt R) : M R Unit := do
  let el ← prod O (notsOn O pt 12 S.lr)
  let ll ← mulAdd O el (v 1) (add O el (one O))
  let nn ← mulAdd O el (v 2) (add O el (one O))
  let e1 ← eqAt O (toList S.lr pt) S.one
  let onef ← mul O e1 (add O (ofList ch.eta 0) (one O))
  let rr ← mul O (v 3) (v 4)
  let rrn ← mul O rr nn
  let e ← eqEval O ch.xi (toList (S.lr + 1) pt)
  assertMul e (sum O [v 0, ll, one O, onef, rrn]) claim

/-- Step R1 up to the link. It runs `lr` + 1 rounds of degree 4 from the claim zero, lowest coordinate first, reads five
values and records `r1End`. It returns the point and the values LT, LL0, NL0, Rt and Rk. -/
def r1 (ch : Chal R) : T R (B2 R) := do
  let o ← rounds O (polyRound O 4) (List.range (S.lr + 1)) []
  let v ← readEs O 5
  lift (r1End O S ch o.1 o.2 (ofList v))
  pure ⟨toList (S.lr + 1) o.2, ofList v 0, ofList v 1, ofList v 2, ofList v 3, ofList v 4⟩

/-- The weight W1 of R2 at the row point `x` and the cell point `pc`. It adds blk(WA, wac) to the weight that
`Rows.closedPart` computes. -/
def closedPart (x pc : Pt R) : M R (Lc R) := do
  let w ← Rows.closedPart O S.toShape x pc
  let t ← blk O S.toShape x pc S.wa (S.n + 3) S.wac
  pure (add O w t)

/-- The closing rows of R2, where `v 0` is wm, `v 1` is u, `lam` is lb and `half` is the half coordinate of the row point
that Dense returns. They require (eq(xi'.h, pc.h) W1 + lb eq(`half`, pc.h) wm) u = `claim`. Here xi'.h is `x S.lr`,
pc.h is `pc S.lc` and W1 is `closedPart`. -/
def r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) : M R Unit := do
  let w ← closedPart O S x pc
  let w1 ← sameHalf O w (x S.lr) (pc S.lc)
  let wm ← sameHalf O (v 0) half (pc S.lc)
  let s ← mulAdd O lam wm w1
  assertMul s (v 1) claim

/-- Step R2 on the point `x` = xi' and the value `lt` = LT of R1. It reads LM, runs Dense of height 5 on the first `lmc`
coordinates of `x` and its half, draws lb, runs `lc` + 1 Plain rounds from the claim of `r2Start`, reads wm and u, and
records `r2End`. It returns the point pc, the value u, Dense's point without its half coordinate, and wm. -/
def r2 (x : Pt R) (lt : Lc R) : T R (Pt R × Lc R × Pt R × Lc R) := do
  let lm ← readE O
  let l ← denseChal O (S.lmc + 1) 0 5 (lm, fun k => if k < S.lmc then x k else x S.lr)
  let claim ← lift (r2Start O S.toShape x lt lm l.1.1 l.2)
  let o ← rounds O (plainRound O) (List.range (S.lc + 1)) claim
  let v ← readEs O 2
  lift (r2End O S x (l.1.2 S.lmc) l.2 o.1 o.2 (ofList v))
  pure (o.2, ofList v 1, without S.lmc l.1.2, ofList v 0)

/-- The closing rows of R5, where `v 0` is wb, `v 1` is uv and `lam` is lb. The points N_1 to N_6 are `x` extended at 0,
`x` at 2^`lr`, `gp` at WE, `gk` at WK, `pk` at CK and `ga` at WA. The rows require (eq(xp.h, px.h) wb + the sum of
lb^i eq(N_i, `px`)) uv = `claim`, where each eq in the sum runs over `lv1` + 1 coordinates, the half included. -/
def basesEnd (x gp gk ga xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) : M R Unit := do
  let w ← sameHalf O (v 0) (xp S.lc) (px S.lv1)
  let w ← eachFold O [extend O S.toShape x 0 S.lr, extend O S.toShape x (2 ^ S.lr) S.lr,
      extend O S.toShape gp S.we (S.n + 2), extend O S.toShape gk S.wk S.n, extend O S.toShape pk S.ck S.lck,
      extend O S.toShape ga S.wa (S.n + 3)] (w, lam) fun a p => do
    let e ← eqEval O p (toList (S.lv1 + 1) px)
    power O lam a e
  assertMul w.1 (v 1) claim

/-- Steps R4 and R5. R4 draws six challenges and forms its claim on O3, and R5 draws pk and lb, starts from v plus the sum
of lb^i val_i with val = (Rt + 1, Rk + 1, Gv + 1, Kv + 1, 0, Ua + 1), runs `lv1` + 1 Plain rounds, reads wb and uv,
and records `basesEnd`. It returns the claim of R4, the point px, uv and wb. -/
def r45 (b : B2 R) (g : Top.Any.GClaims R) (c : Cells R) : T R (C3Claim R × Pt R × Lc R × Lc R) := do
  let pb ← chals O 6
  let limb ← lift (limbClaim O S.toShape c pb)
  let pk ← chals O (S.lck + 1)
  let lam ← chal O
  let s ← lift (turns (power O lam) (nots O [b.rt, b.rk, g.g.2, g.gk.2] ++ [[], compl O g.ga.2]) (c.v, lam))
  let o ← rounds O (plainRound O) (List.range (S.lv1 + 1)) s.1
  let v ← readEs O 2
  lift (basesEnd O S (ofList b.pt) (ofList g.g.1) (ofList g.gk.1) (ofList g.ga.1) c.xp (ofList pk) lam o.1 o.2
    (ofList v))
  pure (limb, o.2, ofList v 1, ofList v 0)

/-- Steps R2 to R6 and then R8, on the challenges `ch` of R0, the output `b` of R1, the claims `g` of the link and the
words `clear0`, `clear1` of CLEAR in the two halves. Step R7 does not run. It returns four claims on O3, in the order
R6's two, R4's and R8's, and the claims on the wirings gamma, beta and alpha with the half coordinates dropped. -/
def rows (ch : Chal R) (b : B2 R) (g : Top.Any.GClaims R) (clear0 clear1 : List (Lc R)) : T R (RowsOut R) := do
  let x ← r2 O S (ofList b.pt) b.lt
  let c ← r3 O S.toShape x.1 x.2.1
  let f ← r45 O S b g c
  let t ← r6 O S.toShape ch.eta f.2.1 f.2.2.1
  let l ← lift (scope O (copyClaim O S.toShape (ofList ch.zeta) clear0 clear1))
  pure ⟨[t.1, t.2, f.1, l],
    [⟨toList (S.lmc + 5) x.2.2.1, toList S.lc x.1, x.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.xp), toList S.lv1 f.2.1, f.2.2.2⟩,
      ⟨toList (S.lc + 4) (without S.lc c.pa), toList (S.l3 + 1) c.lp, c.va⟩]⟩

end Aggregate.Iop.Fidelity.Rows.Any
