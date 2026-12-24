import Aggregate.Kernel.Proof.Fast.AnyBool
import Aggregate.Kernel.Proof.Fast.AnyLink
import Aggregate.Kernel.Proof.Fast.Whole
import Aggregate.Unregistered.Statement.Fidelity.AllDefs
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Rows.Any

export Aggregate.Iop.Fidelity.Rows.Any (Shape)

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Tree
open Aggregate.Iop.Fidelity.Top (Chal B2 C3Claim RowsOut)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (S : Shape)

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

def r1 (ch : Chal R) : T R (B2 R) := do
  let o ← rounds O (polyRound O 4) (List.range (S.lr + 1)) []
  let v ← readEs O 5
  lift (r1End O S ch o.1 o.2 (ofList v))
  pure ⟨toList (S.lr + 1) o.2, ofList v 0, ofList v 1, ofList v 2, ofList v 3, ofList v 4⟩

def closedPart (x pc : Pt R) : M R (Lc R) := do
  let w ← Rows.closedPart O S.toShape x pc
  let t ← blk O S.toShape x pc S.wa (S.n + 3) S.wac
  pure (add O w t)

def r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) : M R Unit := do
  let w ← closedPart O S x pc
  let w1 ← sameHalf O w (x S.lr) (pc S.lc)
  let wm ← sameHalf O (v 0) half (pc S.lc)
  let s ← mulAdd O lam wm w1
  assertMul s (v 1) claim

def r2 (x : Pt R) (lt : Lc R) : T R (Pt R × Lc R × Pt R × Lc R) := do
  let lm ← readE O
  let l ← denseChal O (S.lmc + 1) 0 5 (lm, fun k => if k < S.lmc then x k else x S.lr)
  let claim ← lift (r2Start O S.toShape x lt lm l.1.1 l.2)
  let o ← rounds O (plainRound O) (List.range (S.lc + 1)) claim
  let v ← readEs O 2
  lift (r2End O S x (l.1.2 S.lmc) l.2 o.1 o.2 (ofList v))
  pure (o.2, ofList v 1, without S.lmc l.1.2, ofList v 0)

def basesEnd (x gp gk ga xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) : M R Unit := do
  let w ← sameHalf O (v 0) (xp S.lc) (px S.lv1)
  let w ← eachFold O [extend O S.toShape x 0 S.lr, extend O S.toShape x (2 ^ S.lr) S.lr,
      extend O S.toShape gp S.we (S.n + 2), extend O S.toShape gk S.wk S.n, extend O S.toShape pk S.ck S.lck,
      extend O S.toShape ga S.wa (S.n + 3)] (w, lam) fun a p => do
    let e ← eqEval O p (toList (S.lv1 + 1) px)
    power O lam a e
  assertMul w.1 (v 1) claim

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

end Aggregate.Iop.Fidelity.Fast.Rows.Any

namespace Aggregate.Iop.Fidelity.Fast.Opening.Any

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Paths
open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def reduce1 (S : Sched) (cs : List (PcsClaim R)) : T R (Red R) := do
  lift (need (cs.length == 7 && cs.all fun c =>
    fitsW S.g1.kappa c.wCol && fitsW 6 c.wBit && c.pRow.length == S.g1.logMsg))
  let u ← chal O
  let h ← lift (batch O u (cs.map (·.value)))
  let pr ← plain O h S.g1.logMsg
  let pc ← plain O pr.1 S.g1.kappa
  let ps ← plain O pc.1 6
  let s ← readList O 64
  lift (alignment O u ps.1 pr.2 pc.2 ps.2 s cs)
  switch O S S.g1.kappa (pr.2 ++ pc.2) s

variable (salt : Nat → Lc R)

def verify (S : Sched) (c1 : List (Lc R)) (c : PcsClaim R) (c2 c3 : List (Lc R))
    (cs : List (PcsClaim R)) : T R (Out R) := do
  let w := fun (g : Grp) => 7 * 2 ^ capBits g.queries (g.logMsg + g.rate)
  lift (do
    need (S.ok && (pointOf c.wCol).isSome && (pointOf c.wBit).isSome)
    need (c1.length == w S.g0 && c2.length == w S.g1 && c3.length == w S.g1)
    flush O)
  let g0 ← reduce0 O S ((pointOf c.wCol).getD []) ((pointOf c.wBit).getD []) c.pRow c.value
  lift (flush O)
  let g1 ← reduce1 O S cs
  let t ← tape O S
  lift (closing O salt S c1 [c2, c3] g0 g1 t)

end Aggregate.Iop.Fidelity.Fast.Opening.Any

namespace Aggregate.Iop.Fidelity.Fast.All.Any

export Aggregate.Iop.Fidelity.All.Any (Circuit circuits bytes circuitOf)

open Aggregate.Iop.Fidelity.Pins.Any

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R)

def sched (c : Cls) : Opening.Sched := { c.sched with basis := fcantor, unfrob := funfrob }

def parts (own : Nat → Lc R) (c : Cls) : Top.Any.Parts R (Link.Any.Links R) (Opening.Out R) where
  draw := Rows.draw O c.rows.toShape
  r1 := Rows.Any.r1 O c.rows
  link := Link.Any.verify O c.n
  rows := Rows.Any.rows O c.rows
  pushLinks := Link.Any.pushLinks O c.n
  linkEval := Link.Any.linkEval O
  boolean := BoolHalf.Any.boolean O lb (BoolHalf.words O) c.n 10
  opening := Opening.Any.verify O own (sched c)

def verify (ts : List Nat) (x : Circuit) (_ : Nat) (own digest com : List (Lc R)) (cnt : Lc R) :=
  Top.Any.verify O (own.getD · []) (Any.tableSalt O ts) (x.c.top x.S) (parts O lb (own.getD · []) x.c) digest com cnt

def whole (ts : List Nat) (x : Circuit) := Any.outerRows O ts x.dims (verify O lb ts x) (Fold.fold O x.S x.cz)

end Aggregate.Iop.Fidelity.Fast.All.Any

/-- The salt of the pair table, as the build fixes it. -/
def Aggregate.Iop.Fidelity.Kernel.builtSalt : List Nat := [7048132957655204542, 17474300588860352656, 13633248509176334265,
  14498002123531039607, 12002783651135655682, 14763913741280315808, 18269248724196326650]
