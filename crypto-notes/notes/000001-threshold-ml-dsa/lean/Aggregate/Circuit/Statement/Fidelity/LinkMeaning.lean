import Aggregate.Circuit.Statement.Fidelity.Link
import Aggregate.Circuit.Statement.Fidelity.TreeMeaning
import Aggregate.Inner.Statement.Link
import Aggregate.Inner.Statement.RingCheckBase
/-! # The links inside the outer circuit: their steps and what the forms hold

This module lists the transcript steps of the link of section 7 of specs/aggregate-inner-proof.md as the outer
circuit runs them: `basesS` for step 8, `rootsS` for steps 6 to 8 and `xlinkS` for steps 1 to 8. `Leaves` states that
the circuit's forms hold the claims that leave this link. `PointAt` and `Shows` state how the forms hold the point and
the digest words of link 1 in the form with the ring digest (section 1 of specs/two-layer-variants.md: 16 spare slots,
4 slot coordinates, blocks 7 to 14 and 20 to 24). `extension` is the sum of a link's weights over 64 bits and
2^`logLen` words against eq at a bit point and a word point, which
the closing rounds
of section 8
read. -/
open Aggregate.Iop.Fidelity.Walk

open Finset Aggregate.Circuit.Rounds

namespace Aggregate.Iop.Fidelity.Link

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (X : Model K R) (φ : R →ₐ[K] E)

/-- The steps of step 8 of the link, for `n` slot bits. There are `n + 2` rounds of degree 4 that each read four elements
and draw one challenge. Then come the reads of `x_0..x_3`, the draws of `nu_0, nu_1` and the reads of `Gv, Kv`. -/
def basesS (n : ℕ) : List (Step K) :=
  times (n + 2) (roundS X φ 4 (vec 4)) ++
    [msgE X φ 4 false (vec 4), drawE X φ 2 (vec 2), msgE X φ 2 false pair]

/-- The steps of steps 6 to 8 of the link, for `n` slot bits. They are the product-tree rounds of step 6, then the bottom
rounds over `n + 2` word coordinates. Next come the reads of `VL, VK` with a boundary, and then the steps of `basesS`. -/
def rootsS (n : ℕ) : List (Step K) :=
  denseS X φ 10 6 n ++ (botS X φ 10 (n + 2) ++ msgE X φ 2 true pair :: basesS X φ n)

/-- The steps of the whole link, steps 1 to 8, for `n` slot bits. It draws `w`, runs the product-tree rounds of step 2,
reads the 25 values `fv`, and draws `g, h`. Then come 27 rounds of degree 2 and the reads of `P0, Av` with a boundary,
followed by the steps of `rootsS`. -/
def xlinkS (n : ℕ) : List (Step K) :=
  drawE X φ 1 first :: (denseS X φ 6 7 5 ++ msgE X φ 25 false (vec 25) :: drawE X φ 2 pair ::
    (times 27 (roundS X φ 2 pair) ++ msgE X φ 2 true pair :: rootsS X φ n))

variable (σ : ℕ → K)

/-- The point that the list of forms `l` holds under the assignment `σ`, read in `E` through `φ`. Coordinate `k` is the
value of the `k`-th form of `l`. -/
def at' (l : List (Lc R)) : ℕ → E := pv φ σ (ofList l)

/-- The list `l` has exactly `n` forms, and under `σ` they hold the first `n` coordinates of the point `p`. -/
def Agree (n : ℕ) (p : ℕ → E) (l : List (Lc R)) : Prop := l.length = n ∧ ∀ k < n, p k = at' φ σ l k

/-- The circuit's forms in `o` hold the claims that leave the link, as the listing gives them in `s`, for a key point
`kKey` of `n` coordinates. The field `onL` holds link 0: its slot point of `n` coordinates, a bit point of 6 and a
word point of 10 coordinates whose eq tables multiply to its weights, and its value. The field `onC2` holds the claim
on `O2`: bit weights eq on the first 6 coordinates of `kKey`, a row point whose first n + 9 coordinates are the half,
the other coordinates of `kKey`, the 6 coordinates `kU` of `l` and all 8 coordinates `kPi` of `pi`, column weights eq
in `g.kappa` variables on `kPi` from index `g.logMsg - 1 - n` on, and its value. The field `omega` holds the claim on
`omega`, of type 4, with a row point of 11 and a column point of 9 coordinates and its value, and `bases` holds the
point `gp` of n + 2 and the point `kp` of `n` coordinates, each followed by the half, with the values `Gv` and `Kv`
that go on to round R5. -/
structure Leaves (n : ℕ) (g : Inner.Group) (o : Top.LinkOut R) (s : LinkOut E) : Prop where
  onL : Agree φ σ n s.link0.pl o.l.row ∧ o.l.bit.length = 6 ∧ o.l.word.length = 10 ∧
    (∀ b w, s.link0.wt b w = eqv 6 (at' φ σ o.l.bit) b * eqv 10 (at' φ σ o.l.word) w) ∧
    s.link0.val = Walk.val φ σ o.l.value
  onC2 : let kp := g.logMsg - 1 - n
    o.kKey.length = n ∧ o.kU.length = 6 ∧ o.kPi.length = 8 ∧
    s.onC2.wcol = eqv g.kappa (at' φ σ (o.kPi.drop kp)) ∧ s.onC2.wbit = eqv 6 (at' φ σ o.kKey) ∧
    Agree φ σ (n + 9) s.onC2.prow (o.kHalf :: (o.kKey.drop 6 ++ o.kU ++ o.kPi)) ∧
    s.onC2.val = Walk.val φ σ o.kValue
  omega : s.omega.ty = 4 ∧ Agree φ σ 11 s.omega.pr o.omega.row ∧ Agree φ σ 9 s.omega.pc o.omega.col ∧
    s.omega.val = Walk.val φ σ o.omega.value
  bases : Agree φ σ (n + 3) (XLink.cat (n + 2) s.gPt fun _ => s.half) o.gPt ∧
    Agree φ σ (n + 1) (XLink.cat n s.gkPt fun _ => s.half) o.gkPt ∧
    s.gVal = Walk.val φ σ o.gValue ∧ s.gkVal = Walk.val φ σ o.gkValue

/-- The forms of `p` hold the point of link 1 drawn from `u`. The slot point `p.pl` has `n` coordinates, the first four
being u^(2^(9 + k)) and the rest zero, and `p.cw` holds the nine coordinates u^(2^k). `p.lo` holds the 16 values of eq
over the words of a block at (u, u^2, u^4, u^8), and `p.blk` holds the first 25 values of eq over blocks at the five
coordinates u^(2^(4 + k)). -/
def PointAt (n : ℕ) (u : E) (p : Point R) : Prop :=
  Agree φ σ n (fun k => if k < 4 then u ^ 2 ^ (9 + k) else 0) p.pl ∧
    Agree φ σ 9 (fun k => u ^ 2 ^ k) p.cw ∧ Agree φ σ 16 (eqv 4 fun k => u ^ 2 ^ k) p.lo ∧
    Agree φ σ 25 (eqv 5 fun k => u ^ 2 ^ (4 + k)) p.blk

variable [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

/-- The forms `words` hold the digest words of the inner proof `l`, in runs of 16. For each of the 16 spare slots come its
blocks 7 to 14, then blocks 20 to 24 of the first 11 spare slots. The other five spare slots have zero in blocks 20 to
24, and each word is read in the field through `wordOf β`. -/
def Shows (l : Decode.InnerStmt) (words : List (Lc R)) : Prop :=
  ∀ k < 16, ∀ x < 512, IsClear x → algebraMap K E (wordOf β (l.clear k x).toNat) =
    if x / 16 < 20 then at' φ σ words (16 * (8 * k + (x / 16 - 7)) + x % 16)
    else if k < 11 then at' φ σ words (16 * (128 + 5 * k + (x / 16 - 20)) + x % 16) else 0

/-- The multilinear extension of a link's weight table `wt` at the point (`ps`, `pj`): the sum over bits b < 64 and words
j < 2^`logLen` of eq(`ps`, b) eq(`pj`, j) `wt` b j. The closing rounds of the Boolean half of the inner proof read
this value as part of the term `known`. -/
def extension (logLen : ℕ) (wt : ℕ → ℕ → E) (ps pj : ℕ → E) : E :=
  ∑ b ∈ range 64, ∑ j ∈ range (2 ^ logLen), eqv 6 ps b * eqv logLen pj j * wt b j

end Aggregate.Iop.Fidelity.Link
