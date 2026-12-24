import Aggregate.Circuit.Statement.Fidelity.LinkMeaning
import Aggregate.Unregistered.Statement.Fidelity.Joint
import Aggregate.Unregistered.Statement.Fidelity.LinkDefs
/-! # The link and the four links on O1 inside the outer circuit, for unregistered keys

This module states what the rows of the outer circuit force when it runs the link of the inner verifier for
unregistered keys. It lists the transcript steps of the link, steps 1 to 8, and says how the circuit's forms hold the
claims that leave it. One statement compares the circuit's link `verify` with the native link `xlink`. A second
statement covers the four links on the slot oracle O1. The reference is section 5 of specs/unregistered-keys.md, which amends section 7 of specs/aggregate-inner-proof.md. -/
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fields Aggregate.Iop.Inner.XLink

open Finset Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.Link.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Inner (Group)
open Aggregate.Iop.Inner.Any (LinkOut)
open Aggregate.Iop.Inner.XLink (cat frm)
open Aggregate.Iop.Inner.Any.XLink (xlink)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- The first three elements of the sequence `v`, as a triple. -/
def three (v : ℕ → E) : E × E × E := (v 0, v 1, v 2)

/-- The transcript steps of step 8 of the link, with `n` for nu. First come `n` + 4 rounds of degree 4, one for each
coordinate of the point p. Then the verifier reads x_0..x_3, draws nu_0 and nu_1, and reads Gv, Kv and Ua. -/
def basesS (n : ℕ) : List (Step K) :=
  times (n + 4) (roundS X φ 4 (vec 4)) ++
    [msgE X φ 4 false (vec 4), drawE X φ 2 (vec 2), msgE X φ 3 false three]

/-- The transcript steps of steps 6 to 8 of the link, with `n` for nu. Step 6 is Dense of height `n` + 1 on 10 row and 7
position coordinates, then Bottom on 10 row and `n` + 4 word coordinates. Step 7 reads VL, VK and VA and runs
Boundary, and `basesS` follows. -/
def rootsS (n : ℕ) : List (Step K) :=
  denseS X φ 10 7 (n + 1) ++ (botS X φ 10 (n + 4) ++ msgE X φ 3 true three :: basesS X φ n)

/-- The transcript steps of the whole link, steps 1 to 8, with `n` for nu. Steps 1 to 4 draw w, run Dense of height 5 on 6
row and 8 position coordinates, read fv_0..fv_24, and draw g and h. Step 5 runs 29 Plain rounds, reads P0 and Av and
runs Boundary, and `rootsS` follows. -/
def xlinkS (n : ℕ) : List (Step K) :=
  drawE X φ 1 first :: (denseS X φ 6 8 5 ++ msgE X φ 25 false (vec 25) :: drawE X φ 2 pair ::
    (times 29 (roundS X φ 2 pair) ++ msgE X φ 2 true pair :: rootsS X φ n))

variable (σ : ℕ → K)

/-- The circuit's output forms `o`, evaluated under the assignment `σ` and mapped by `φ`, give the output `s` of the
native link. The fields `onL` and `onLane` match the slot point (`n` coordinates), the weight and the value of links 0
and 2, and require bit points of 6 coordinates and word points of 10 and 12, with four ones put after coordinate 7 of
link 0's word point; `onC2` requires `n`, 6 and 8 coordinates for the key, l and pi, and matches the value of the
claim on O2, its bit weights (eq on the first 6 key coordinates), its column weights (eq on pi from coordinate
`g.logMsg` - 1 - `n` on) and `n` + 9 coordinates of its row point (the half, the other key coordinates, l, then all of
pi). The field `omega` fixes the claim's type to 4 and matches its 12 row coordinates, 10 column coordinates and
value; `bases` matches the values Gv, Kv, Ua and the points gp, kp, ap that go to R5, where gp and kp end with the
half coordinate and ap ends with 0. -/
structure Leaves (n : ℕ) (g : Inner.Group) (o : Top.Any.LinkOut R) (s : LinkOut E) : Prop where
  onL : Agree φ σ n s.link0.pl o.l.row ∧ o.l.bit.length = 6 ∧ o.l.word.length = 10 ∧
    (∀ b w, s.link0.wt b w = eqv 6 (at' φ σ o.l.bit) b *
      eqv 14 (Inner.XLink.cat 8 (at' φ σ o.l.word) (Inner.XLink.cat 4 (fun _ => 1) (Inner.XLink.frm 8 (at' φ σ o.l.word)))) w) ∧
    s.link0.val = Walk.val φ σ o.l.value
  onLane : Agree φ σ n s.link2.pl o.a.row ∧ o.a.bit.length = 6 ∧ o.a.word.length = 12 ∧
    (∀ b w, s.link2.wt b w = eqv 6 (at' φ σ o.a.bit) b * eqv 12 (at' φ σ o.a.word) w) ∧
    s.link2.val = Walk.val φ σ o.a.value
  onC2 : let kp := g.logMsg - 1 - n
    o.kKey.length = n ∧ o.kU.length = 6 ∧ o.kPi.length = 8 ∧
    s.onC2.wcol = eqv g.kappa (at' φ σ (o.kPi.drop kp)) ∧ s.onC2.wbit = eqv 6 (at' φ σ o.kKey) ∧
    Agree φ σ (n + 9) s.onC2.prow (o.kHalf :: (o.kKey.drop 6 ++ o.kU ++ o.kPi)) ∧
    s.onC2.val = Walk.val φ σ o.kValue
  omega : s.omega.ty = 4 ∧ Agree φ σ 12 s.omega.pr o.omega.row ∧ Agree φ σ 10 s.omega.pc o.omega.col ∧
    s.omega.val = Walk.val φ σ o.omega.value
  bases : Agree φ σ (n + 3) (Inner.XLink.cat (n + 2) s.gPt fun _ => s.half) o.gPt ∧
    Agree φ σ (n + 1) (Inner.XLink.cat n s.gkPt fun _ => s.half) o.gkPt ∧
    Agree φ σ (n + 4) (Inner.XLink.cat (n + 3) s.gaPt fun _ => 0) o.gaPt ∧
    s.gVal = Walk.val φ σ o.gValue ∧ s.gkVal = Walk.val φ σ o.gkValue ∧ s.gaVal = Walk.val φ σ o.gaValue

/-- The statement holds for any fields `K`, `R` and `E` with `R` and `E` algebras over `K` and `E` finite, any algebra map
`φ` from `R` to `E`, and any model `X` with `Laws X lb`. The first claim takes `n` at least 6, any assignment `σ`, and
native inputs that match the circuit's: a point that agrees with `xi` on 13 coordinates, and the values of `ll` and
`nl`. It says that the rows of `verify` force the native link `xlink` along the steps `xlinkS`, in the sense of
`Leads`, with outputs related by `Leaves`. The second claim assumes that `K` is finite and `φ` is bijective. It says
that `xlink` takes the steps `xlinkS` on all inputs and for every `n`, in the sense of `Follows`, which includes the
distributions of its draws. -/
def XLinkStmt : Prop :=
  ∀ (K R E : Type) [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E] [Fintype E]
    (X : Model K R) (φ : R →ₐ[K] E) (lb : R → ℕ → R), Laws X lb →
    (∀ σ n g xi ll nl, 6 ≤ n → Leads X σ (verify X.O n xi ll nl)
      (fun i : (ℕ → E) × E × E => Ag φ σ 13 i.1 (ofList xi) ∧ i.2 = (Walk.val φ σ ll, Walk.val φ σ nl))
      (fun i => Inner.Any.XLink.xlink n g i.1 i.2.1 i.2.2) (xlinkS X φ n) (Leaves φ σ n g)) ∧
    ∀ [Fintype K] [Nonempty K], Function.Bijective φ →
      ∀ n g (xi : ℕ → E) ll nl, Follows (Inner.Any.XLink.xlink n g xi ll nl) (xlinkS X φ n)

/-- The statement takes a model `X` over `Fields.K`, a map `φ` into `Fields.E4` with `Top.Tied X φ lb`, any assignment
`σ`, and data `Z` with `Z.pins.n` at least 4. It assumes that the parts `Y` of the circuit's inner verifier use
`pushLinks` at `Z.pins.n` and `linkEval` for the four links on O1. Then `Top.Any.LinksOk` holds, the condition that
the top level of the inner verifier asks of these two parts. Also `Y.linkEval` meets `Spec` with the trivial
postcondition on all arguments, so it only adds rows. -/
def LinksStmt : Prop :=
  ∀ (R G : Type) [Field R] [Algebra Fields.K R] (X : Model Fields.K R) (φ : R →ₐ[Fields.K] E4) (lb : R → ℕ → R)
    (σ : ℕ → Fields.K) (Y : Top.Any.Parts R (Links R) G) (Z : Inner.Any.Digested), Top.Tied X φ lb → 4 ≤ Z.pins.n →
    Y.pushLinks = pushLinks X.O Z.pins.n → Y.linkEval = linkEval X.O →
    Top.Any.LinksOk X φ σ Y Z ∧ ∀ l q ps pj, Spec X σ (Y.linkEval l q ps pj) fun _ => True

end Aggregate.Iop.Fidelity.Link.Any
