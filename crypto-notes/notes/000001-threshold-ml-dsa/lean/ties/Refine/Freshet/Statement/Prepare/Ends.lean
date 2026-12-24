import Refine.Freshet.Statement.Prepare.Honest
import Refine.Freshet.Statement.Game
import RangeKeys.Statement.Progress
/-!
# How an honest preparation ends

With p of N parties the supply of nonces covers at least the share p/N of the views, rounded down. So with N - f parties up to a third of
the views and one more have no nonce, and the last keys may serve no view. A view has one nonce, so a view that is not quiet has no second try on this table.
No claim bounds the rate at which a view is quiet, which depends on the number of shifts and on the score. The design's table of rows
gives computed rates of failure for 8,192 shifts, from 2^-26 at N = 4 to 2^-19 at N = 128, and Lean does not check them. With a count
of 0 shifts nothing is steered: the entry takes shift 0 and reads no score. No claim here links the run to the bounds on forgeries,
which the module Whole carries from Hello on.
-/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical _root_.Freshet
open Refine.RangeKeys.Spec (cut seedBytes)
open Refine.Nilas (byteList)
variable (O : Oracles) (g : Group) (u : Inputs)

namespace Ended
variable (e : Ended)
/-- The short vector of lot a of dealer i. -/
def lot (i a : ℕ) : Pair := let s := (e.drawn i).joined.session
  (form O g s.shape s.sid i a (seedBytes (cut (e.drawn i).dealing.low[0]! (17 * a) 17))).x
/-- The sum of the kept lots for key κ of the dealers that the plan names as makers. -/
def key (κ : ℕ) : Pair := let p := e.tabling.planned; (p.plan.makers.map fun i => e.lot O g i p.counted.sorted[i - 1]!.keys[κ]!).sum
/-- The lots of nonce v with their rotations, their sum, and the commitment that their rounded images give. -/
def spun (v : ℕ) : List (ZMod 512 × Pair) := let p := e.tabling.planned
  (List.range (g.s.f + 1)).map fun j => let a := place g p.counted.sorted p.plan.passing v j; (spin O p.digest v j, e.lot O g a.1 a.2)
def nonce (v : ℕ) : Pair := ((e.spun O g v).map fun y => ShortLived.rotP y.1 y.2).sum
def rounded (v : ℕ) : Vec 6 Fq := ShortLived.dec ((e.spun O g v).map fun y => rot y.1 (ShortLived.enc g.s.bits (image g.a.2 y.2))).sum
/-- The number of views that have a nonce. -/
abbrev supply : ℕ := (shapeOf u.sh).nonces g u.S.length
/-- The run passes. -/
structure Passed : Prop where
  /-- Each dealing passes at each party and in the test on spares, and nobody is named. -/
  verdicts : ∀ l ∈ u.S, e.verdicts l = g.s.parties.map fun i => if i ∈ u.S then 0 else 1
  examined : e.examined.map (·.dealer) = u.S ∧ ∀ x ∈ e.examined, x.passes = true ∧ x.caught = false ∧ x.misfits = []
  passing : e.tabling.planned.plan.passing.Perm u.S ∧ e.tabling.planned.counted.dealt.named = []
  /-- All parties hold one table, whose keys are those of the summed lots of f + 1 dealers. -/
  table : (∀ l ∈ u.S, (e.done l).table = e.table) ∧ e.table.base = u.S.take g.s.t
  makers : e.tabling.planned.plan.makers.Sublist u.S ∧ e.tabling.planned.plan.makers.length = g.s.f + 1
  terms : e.table.terms = (shapeOf u.sh).terms
    ((List.range (shapeOf u.sh).keys).flatMap fun κ => (PK.of g.a (image g.a.2 (e.key O g κ))).encode)
  /-- Each view within the supply has its nonce, under the steered commitment. -/
  entries : ∀ v < (shapeOf u.sh).views, if v < supply g u then e.table.entry v = steer O g.a.2 v (e.rounded O g v) u.shifts.val
    else (e.table.entry v).nonce = noNonce
  /-- The supply is not empty. With p of N parties it covers the share p/N of the views, rounded down, and with all N parties all views. -/
  enough : 0 < supply g u ∧ (shapeOf u.sh).views * u.S.length / g.s.n ≤ supply g u ∧
    (u.S = g.s.parties → supply g u = (shapeOf u.sh).views)
  card : checkCard O g.s g.m u.count.val e.card = .ok ⟨e.table.tab, e.table.terms⟩
/-- If a party were asked to show the spares of some dealers D, each showing would stand. Nobody is asked in this run, since no sender
is a misfit. A misfit's showing that stands fails the dealer, and names it if 2f senders fit. The file Blame covers that case. -/
def Shows : Prop := ∀ l ∈ u.S, ∀ D : List ℕ, D.Sublist u.S → ∃ y, (e.spared l).show O g (byteList D) = .ok y ∧
  let n := (shapeOf u.sh).showingLen g
  y.length = n * D.length ∧ ∀ k < D.length, e.judging.Stands O g (u.S.idxOf D[k]!) l (cut y (n * k) n)
/-- The holdings have the byte form that Code.dealt writes, with no offsets, from a state m of the model that is ready and whose keys
and nonces are the summed lots. So each view with a nonce meets the premises of HonestView. It is not claimed that the game of the
views reaches m or that keys, nonces and locks have the game's law: the game draws one lot and leaves the others to the offsets. The
set C of f parties, the signer Z with the span as its cap, the frame and the identity keys are free. -/
def Dealt [Lock] : Prop := ∀ (C : Finset (Fin g.s.n)) (Z : ShortLived.Signer) frame K, let sh := shapeOf u.sh
  C.card = g.s.f → Z.cap = sh.span → ∃ seed, let Y : Code.Setting := ⟨g.s, C, Z, sh.note, sh.first, sh.views, frame, seed, K⟩
  ∃ m : Views.State Y.St, Y.Ok ∧ readTable O g.s e.table.bytes = .ok e.table ∧
    Code.Ready (Y := Y) (fun κ => (m.keys κ).isSome) (fun κ => (m.nonces κ 0).isSome) (fun p => (m.locks p).isSome) ∧
    e.table.terms = Y.terms (Code.keyBytes Y g.a fun κ => (m.keys κ).map (·.t)) ∧
    (∀ i : Code.Party Y, i.val + 1 ∈ u.S → (e.done (i + 1)).holding = Code.dealt m i ⟨0, 0, 0⟩ e.table) ∧
    (∀ κ < sh.keys, ∃ c, m.keys κ = some ⟨e.key O g κ, 0, image g.a.2 (e.key O g κ), c⟩) ∧ ∀ v < sh.views,
      (∃ ψ : Fin 4 → _, m.locks v = some fun j => Views.poly2 (St := Y.St) (ψ j)) ∧
      (v < supply g u → ∃ c, m.nonces (v / sh.span) (v % sh.span) = some ⟨e.nonce O g v, 0, c⟩)
/-- The response to a challenge, with the shift of its entry. -/
def response (ch : Challenge) : Vec 5 Fq :=
  modq ((e.nonce O g ch.place).1 + scale ch.c (e.key O g (ch.place / e.table.terms.span)).1) + shiftOf ch.entry.shift
/-- The noise is under γ₂, the response is short, at most 55 hints are needed, and 256 bytes of H fill the challenge. -/
def Quiet (ch : Challenge) : Prop :=
  let A := g.a.2; let s := e.key O g (ch.place / e.table.terms.span); let z := e.response O g ch
  size (centred (_root_.RangeKeys.Progress.noise A ch.c s (e.nonce O g ch.place) (e.rounded O g ch.place))) < 261888 ∧
    size (centred z) < 524288 - 196 ∧ weight (Nilas.hintsFor (A.app z - scale ch.c (scaleUp (high (image A s)))) ch.entry.w1) ≤ 55 ∧
    Refine.Nilas.FullBall (ch.ct.take 48)
end Ended
/-- H is SHAKE256, and ExpandA ends on the seed within the bound of the crate mldsa and gives the matrix. -/
def Real : Prop := Refine.Nilas.RealH O.toRange.toOracles ∧
  ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn g.a.1), g.a.2 = Fips204.toMat A
/-- The run passes, showings stand and the holdings have the form of the dealing. With the standard's H and matrix, each quiet challenge on the table
has a signature on its response. -/
def Ended.Good [Lock] (e : Ended) : Prop := e.Passed O g u ∧ e.Shows O g u ∧ e.Dealt O g u ∧ (Real O g → ∀ (o : Spec.Opened) ch,
  o.challenge O e.table = .ok ch → e.Quiet O g ch → (signed (e.table.terms.keyFor ch.place) ch (e.response O g ch)).isSome)
/-- **An honest run passes.** For lawful calls, each group on whose seed ExpandA ends within the bound of the crate mldsa and all fair inputs, on all seeds and for all
hashes, no step refuses under the conditions of the run, and the end is good. -/
def HonestRun : Prop := ∀ [Lock] O g u, Lawful O g → Fair g u → Ran O g u (· → ·) (·.Good O g u)

end Refine.Freshet.Prepare.Honest
