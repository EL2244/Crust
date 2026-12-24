import Aggregate.Circuit.Statement.Fidelity.RowMeaning
import Aggregate.Unregistered.Statement.Fidelity.Link
import Aggregate.Unregistered.Statement.Fidelity.RowsDefs
/-! # The arithmetic table for unregistered keys inside the circuit: steps and fidelity

This module covers steps R0 to R8 of section 6 of specs/aggregate-inner-proof.md and the link of its section 7, as
section 5 of specs/unregistered-keys.md changes them. It lists the reads and draws of these steps in
transcript order, from the nonce of R0 on. It states the conditions that tie the circuit's parameters and constant
words to those of the protocol. `RowsStmt` claims that the rows which the outer circuit records for these steps force
a run of the protocol, and that the protocol takes exactly the listed steps. -/
open Aggregate.Iop.Inner.Any

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top (Tied)
open Aggregate.Iop.Inner.Any (Rm)

section Steps
variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]

/-- The shape that the circuit's row generator reads, with each number copied from the protocol's parameters `M`. The
lists `kw0` and `kw1` hold the pairs (offset, word) of Kw for halves 0 and 1. The fields `M.wa` and `M.wac` give the
block WA and its first cell, which the form for unregistered keys adds. -/
def shapeOf (M : Rm K) (kw0 kw1 : List (ℕ × ℕ)) : Shape :=
  ⟨⟨M.n, M.hc, M.KB, M.lr, M.le, M.lc, M.we, M.wk, M.ck, M.lck, M.mc, M.lmc, M.mult, M.lm, M.one,
    M.wec, M.wkc, M.cut, M.lclear, kw0, kw1⟩, M.wa, M.wac⟩

variable (X : Model K R) (φ : R →ₐ[K] E) (M : Rm K)

/-- The constants of `M` are the images under `X.wd` of the circuit's words: the weight `M.β l` of bit l is the image of
2^l. The lists `kw0` and `kw1` have the offsets of `M.kw` in the same order, and their words map to the values of
`M.kw` for halves 0 and 1. Also `M.KB` is at least 1 and `M.lclear` is at least 4. -/
def Words (kw0 kw1 : List (ℕ × ℕ)) : Prop :=
  (∀ l : Fin 64, M.β l = X.wd (2 ^ (l : ℕ))) ∧
  kw0.map (fun x => (x.1, X.wd x.2)) = M.kw.map (fun x => (x.1, x.2 0)) ∧
  kw1.map (fun x => (x.1, X.wd x.2)) = M.kw.map (fun x => (x.1, x.2 1)) ∧ 1 ≤ M.KB ∧ 4 ≤ M.lclear

/-- The steps of R1 before the link: `M.lr + 1` rounds of degree 4, then one message of five elements (LT, LL0, NL0, Rt,
Rk). -/
def r1Steps : List (Step K) := times (M.lr + 1) (polyS X φ 4) ++ [msgE X φ 5 false (vec 5)]

/-- The steps of R2. The verifier reads LM and runs Dense of height 5 on `M.lmc + 1` row coordinates and no position
coordinate. The challenge lb takes four more words of the last round of Dense, and `plainSteps` on `M.lc + 1` rounds
follows. -/
def r2Steps : List (Step K) :=
  msgE X φ 1 false first ::
    (denseWithS X φ [4] (fun ws => first (elems X φ ws)) (M.lmc + 1) 0 5 ++
      .more 4 :: plainSteps X φ (M.lc + 1))

/-- The steps of R3 start with five product layers of arity 2, 4, 4, 4, 4, which run over `M.lc + 1` row coordinates and
over 0, 1, 3, 5 and 7 position coordinates in turn. Then come `M.lc + 5` rounds of degree 2 and a message of 46
elements, read as b_0..b_22 and u_0..u_22 with zeros from index 23 on. The rest is the draw of g, `M.lc + 5` Plain
rounds, the value v, the draw of ml, `M.l3 + 2` Plain rounds, and the 65 elements va, d_0..d_63. -/
def r3Steps : List (Step K) :=
  let nr := M.lc + 1
  cellSteps X φ nr 0 1 ++ cellSteps X φ nr 1 2 ++ cellSteps X φ nr 3 2 ++ cellSteps X φ nr 5 2 ++
    cellSteps X φ nr 7 2 ++ times (nr + 4) (roundS X φ 2 (vec 2)) ++
    [msgE X φ 46 false fun v => ((fun k => if k < 23 then v k else 0), fun k => if k < 23 then v (23 + k) else 0),
      drawE X φ 1 first] ++ times (nr + 4) (roundS X φ 2 pair) ++ [msgE X φ 1 false first, drawE X φ 1 first] ++
    times (M.l3 + 2) (roundS X φ 2 pair) ++ [msgE X φ 65 false fun v => (v 0, vec 64 fun k => v (k + 1))]

/-- The steps of R4 and R5. One round draws pb (6 elements), pk (`M.lck + 1` elements) and lb (one element). Then
`plainSteps` on `M.lv1 + 1` rounds follows. -/
def r45Steps : List (Step K) :=
  drawE X φ (6 + (M.lck + 1) + 1) (vec (6 + (M.lck + 1) + 1)) :: plainSteps X φ (M.lv1 + 1)

/-- The steps of R6: the product tree `tree4S` on the parameters `M.lm`, `M.cut + 1` and `M.cut + 4`, then the three
values vt, vp, vm, then the draw of y. The round of y also covers the next two draws of four words each, which are the
challenges u and u' of links 1 and 3. -/
def r6Steps : List (Step K) :=
  tree4S X φ M.lm (M.cut + 1) (M.cut + 4) ++
    [msgE X φ 3 false Link.Any.three, drawL X φ 1 first [4, 4] fun ws => pair (elems X φ ws)]

/-- All steps from the nonce of R0 on, in order: the nonce with grinding parameter `M.grind` and the 14 draws of four
words each, then R1, the link, R2, R3, R4 with R5, and R6. R7 does not run for unregistered keys, and R8 reads and
draws nothing. -/
noncomputable def machineSteps : List (Step K) :=
  groundSteps X M.grind (List.replicate 14 4) (fun ws => vec 14 (elems X φ ws)) ++ (r1Steps X φ M ++
    (Link.Any.xlinkS X φ M.n ++ (r2Steps X φ M ++ (r3Steps X φ M ++ (r45Steps X φ M ++ r6Steps X φ M)))))

end Steps

open Aggregate.Iop.Fields (K E4)

/-- The circuit's parameters `p` agree with the inner proof's data `Z`. Field `nums` says that `p.gR0` is `Z.M.grind`,
`p.lr` is `Z.M.lr`, `p.half + 1` is `Z.M.kappa`, and `p.piRows` is `Z.pins.g₁.logMsg - 1 - Z.pins.n` in natural
numbers. Field `kept` says that each entry of `p.kept` is a valid position in the column list `cols` of the shape, and
that the columns at these positions form the list `Z.M.kept`. -/
structure Agree (p : Top.Pins) (Z : Digested) : Prop where
  nums : p.gR0 = Z.M.grind ∧ p.lr = Z.M.lr ∧ p.half + 1 = Z.M.kappa ∧
    p.piRows = Z.pins.g₁.logMsg - 1 - Z.pins.n
  kept : p.kept.map ((shapeOf Z.M [] []).cols.getD · 0) = Z.M.kept ∧
    ∀ j ∈ p.kept, j < (shapeOf Z.M [] []).cols.length

/-- Fidelity of the circuit for the arithmetic table and the link, for unregistered keys. Take any field `R` over `K`,
model `X`, map `φ` into `E4`, limb function `lb` and data `Z` with `Tied X φ lb` and `Z.Fits`. The first claim assumes
`Agree p Z`, `Words X Z.M kw0 kw1`, and that the parts `draw`, `r1`, `link` and `rows` of `Y` are the row generators
on `shapeOf Z.M kw0 kw1` (on `Z.M.n` for the link). It concludes `Top.Any.MachineOk` for each assignment `σ`: the
recorded rows force a run of the protocol along `machineSteps`, and the linear forms that leave hold the claims of
that run. The second claim says that for each `t` the protocol `Z.parts.machine t` follows `machineSteps` on each
path, with the distribution of each draw. -/
def RowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (Z : Digested), Tied X φ lb → Z.Fits →
    (∀ (σ : ℕ → K) (P G : Type) (p : Top.Pins) (Y : Top.Any.Parts R P G) (kw0 kw1 : List (ℕ × ℕ)),
      Agree p Z → Words X Z.M kw0 kw1 →
      Y.draw = draw X.O (shapeOf Z.M kw0 kw1).toShape → Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1) →
      Y.link = Link.Any.verify X.O Z.M.n → Y.rows = rows X.O (shapeOf Z.M kw0 kw1) →
      Top.Any.MachineOk X φ σ p Y Z (machineSteps X φ Z.M)) ∧
    ∀ t, Follows (Z.parts.machine t) (machineSteps X φ Z.M)

end Aggregate.Iop.Fidelity.Rows.Any
