import Aggregate.Circuit.Statement.Fidelity.Joint
import Aggregate.Circuit.Statement.Fidelity.LinkMeaning
import Aggregate.Circuit.Statement.Fidelity.Rows
/-! # The arithmetic-table rounds of the inner verifier inside the outer circuit

This module lists, in transcript order, the reads and draws of the inner verifier in section 6 of specs/aggregate-inner-proof.md, from the nonce of round R0
(after the sample of O3) to round R7. The link of section 7 comes after R1,
R8 reads nothing, and `machineSteps` joins the rounds into one list. The module also defines `shapeOf`, which collects
the layout numbers of the arithmetic table, the condition `Words` on the constant words, and the structure `Agree`,
which ties the circuit's fixed numbers to those of a size class. Under `Tied`, `Z.Fits`, `Agree` and `Words`, and for
circuit parts equal to `draw`, `r1`, `Link.verify` and `rows`, `RowsStmt` claims that the circuit's rows for these
steps force a run of the verifier's listing, and that the circuit's outputs carry the claims which that run leaves.
Under `Tied` and `Z.Fits` alone, it also claims that the listing follows `machineSteps` on each path. -/

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

section Steps
variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]

/-- Collects the sizes and block positions of the listing `M` into a `Shape`. These include `n`, `hc`, `KB`, `lr`, `le`,
`lc`, the blocks `we`, `wk`, `ck`, `mc`, `mult` and `one`, the cells `wec` and `wkc`, and `cut` and `lclear`. The
lists `kw0` and `kw1` give the constant words of half 0 and half 1, each at its offset. -/
def shapeOf (M : Rm K) (kw0 kw1 : List (ℕ × ℕ)) : Shape :=
  ⟨M.n, M.hc, M.KB, M.lr, M.le, M.lc, M.we, M.wk, M.ck, M.lck, M.mc, M.lmc, M.mult, M.lm, M.one,
    M.wec, M.wkc, M.cut, M.lclear, kw0, kw1⟩

variable (X : Model K R) (φ : R →ₐ[K] E) (M : Rm K)

/-- States that the model `X` holds the words behind the listing's constants. For each l < 64, `M.β l` is the image under
`X.wd` of the word 2^l. Under `X.wd`, the words of `kw0` and `kw1` are the half 0 and half 1 constants of `M.kw`, at
the same offsets. It also requires `M.KB` to be at least 1, so that each exponent field k has a bit, and `M.lclear` to
be at least 4. -/
def Words (kw0 kw1 : List (ℕ × ℕ)) : Prop :=
  (∀ l : Fin 64, M.β l = X.wd (2 ^ (l : ℕ))) ∧
  kw0.map (fun x => (x.1, X.wd x.2)) = M.kw.map (fun x => (x.1, x.2 0)) ∧
  kw1.map (fun x => (x.1, X.wd x.2)) = M.kw.map (fun x => (x.1, x.2 1)) ∧ 1 ≤ M.KB ∧ 4 ≤ M.lclear

/-- The steps of `n` Plain rounds, each reading two elements. A final read of two elements closes them. -/
def plainSteps (n : ℕ) : List (Step K) := times n (roundS X φ 2 pair) ++ [msgE X φ 2 false pair]

/-- The steps of round R1 of the arithmetic table. It makes `M.lr` + 1 rounds of degree 4, then reads the five elements
LT, LL0, NL0, Rt and Rk. -/
def r1Steps : List (Step K) := times (M.lr + 1) (polyS X φ 4) ++ [msgE X φ 5 false (vec 5)]

/-- The steps of round R2. It reads LM, then runs the product tree of height 5 on `M.lmc` + 1 row coordinates, with the
draw of lb joined to its last round. A squeeze of four words follows, and then `M.lc` + 1 Plain rounds closed by wm
and u. -/
def r2Steps : List (Step K) :=
  msgE X φ 1 false first ::
    (denseWithS X φ [4] (fun ws => first (elems X φ ws)) (M.lmc + 1) 0 5 ++
      .more 4 :: plainSteps X φ (M.lc + 1))

/-- The steps of one layer of round R3 at arity 2^`la`. It makes `nr` + `np` rounds, each reading 2^`la` elements, over pl
and then over pr. It then reads the 2^`la` values m and draws `la` elements. -/
def cellSteps (nr np la : ℕ) : List (Step K) :=
  times (nr + np) (roundS X φ (2 ^ la) (vec (2 ^ la))) ++
    [msgE X φ (2 ^ la) false (vec (2 ^ la)), drawE X φ la (vec la)]

/-- The steps of round R3 start with five layers of arities 2, 4, 4, 4, 4, then `M.lc` + 5 rounds of degree 2 and a read
of 46 elements, split into b_0..b_22 and u_0..u_22. The draw of g, `M.lc` + 5 Plain rounds, the read of v and the draw
of ml follow. Last come `M.l3` + 2 Plain rounds and the read of va and d_0..d_63. -/
def r3Steps : List (Step K) :=
  let nr := M.lc + 1
  cellSteps X φ nr 0 1 ++ cellSteps X φ nr 1 2 ++ cellSteps X φ nr 3 2 ++ cellSteps X φ nr 5 2 ++
    cellSteps X φ nr 7 2 ++ times (nr + 4) (roundS X φ 2 (vec 2)) ++
    [msgE X φ 46 false fun v => ((fun k => if k < 23 then v k else 0), fun k => if k < 23 then v (23 + k) else 0),
      drawE X φ 1 first] ++ times (nr + 4) (roundS X φ 2 pair) ++ [msgE X φ 1 false first, drawE X φ 1 first] ++
    times (M.l3 + 2) (roundS X φ 2 pair) ++ [msgE X φ 65 false fun v => (v 0, vec 64 fun k => v (k + 1))]

/-- The steps of rounds R4 and R5. One draw yields pb (6 elements), pk (`M.lck` + 1 elements) and lb. Then `M.lv1` + 1
Plain rounds follow, closed by wb and uv. -/
def r45Steps : List (Step K) :=
  drawE X φ (6 + (M.lck + 1) + 1) (vec (6 + (M.lck + 1) + 1)) :: plainSteps X φ (M.lv1 + 1)

/-- The steps of round R6. They are the product tree and its bottom rounds, built by `tree4S` from `M.lm`, `M.cut` + 1 and
`M.cut` + 4. A read of vt, vp, vm and the draw of y follow. -/
def r6Steps : List (Step K) :=
  tree4S X φ M.lm (M.cut + 1) (M.cut + 4) ++
    [msgE X φ 3 false fun v => (v 0, v 1, v 2), drawE X φ 1 first]

/-- The steps of round R7. It makes `M.n` rounds of degree 2, then reads the two elements B and D. -/
def r7Steps : List (Step K) := times M.n (polyS X φ 2) ++ [msgE X φ 2 false pair]

/-- This list holds the steps of the arithmetic-table check in transcript order, from the nonce of round R0 on, so without
the sample of O3 that opens R0. It starts with the nonce at `M.grind` and fourteen draws of four words, one element
each. Then come R1, the link of section 7, and R2 to R7, with no step for R8, which reads and draws nothing. -/
noncomputable def machineSteps : List (Step K) :=
  groundSteps X M.grind (List.replicate 14 4) (fun ws => vec 14 (elems X φ ws)) ++ (r1Steps X φ M ++
    (Link.xlinkS X φ M.n ++ (r2Steps X φ M ++ (r3Steps X φ M ++ (r45Steps X φ M ++
      (r6Steps X φ M ++ r7Steps X φ M))))))

end Steps

open Aggregate.Iop.Fields (K E4)

/-- States that the numbers the outer circuit reads for the inner verifier, in `p`, match those of the size class of `Z`.
The field `nums` matches the grinding value of R0, `lr`, the half coordinate (`half + 1 = kappa`) and the count
`piRows` of row coordinates of `pi`. The field `kept` says that the indices in `p.kept` lie within the shape's column
list and pick out the class's sent columns `Z.M.kept`. -/
structure Agree (p : Top.Pins) (Z : Statement) : Prop where
  nums : p.gR0 = Z.M.grind ∧ p.lr = Z.M.lr ∧ p.half + 1 = Z.M.kappa ∧
    p.piRows = Z.pins.g₁.logMsg - 1 - Z.pins.n
  kept : p.kept.map ((shapeOf Z.M [] []).cols.getD · 0) = Z.M.kept ∧
    ∀ j ∈ p.kept, j < (shapeOf Z.M [] []).cols.length

/-- Claims that the outer circuit's rows for rounds R0 to R7 of section 6 of specs/aggregate-inner-proof.md force a run
of the listing `machineSteps X φ Z.M`, and that the claims these rounds leave hold. The hypotheses are that `lb` ties
the model `X` to the embedding `φ` into E_4 and that `Z` fits its size class. For any pins `p` that agree with `Z`,
constant words fixed by `Words`, and parts `Y` whose draws, R1 rows, link and other rows are computed from the shape
of `Z.M`, it concludes `MachineOk`. It also claims that each path `t` in `Z.parts.machine` follows `machineSteps`, and
so takes each draw with its distribution. -/
def RowsStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R)
    (Z : Statement), Tied X φ lb → Z.Fits →
    (∀ (σ : ℕ → K) (P G : Type) (p : Top.Pins) (Y : Top.Parts R P G) (kw0 kw1 : List (ℕ × ℕ)),
      Agree p Z → Words X Z.M kw0 kw1 →
      Y.draw = draw X.O (shapeOf Z.M kw0 kw1) → Y.r1 = r1 X.O (shapeOf Z.M kw0 kw1) →
      Y.link = Link.verify X.O Z.M.n → Y.rows = rows X.O (shapeOf Z.M kw0 kw1) →
      MachineOk X φ σ p Y Z (machineSteps X φ Z.M)) ∧
    ∀ t, Follows (Z.parts.machine t) (machineSteps X φ Z.M)

end Aggregate.Iop.Fidelity.Rows
