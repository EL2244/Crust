import Gyre.Async.Statement.Plan.Use
import Gyre.Async.Statement.Sumcheck.Boxes
/-! # Box P on the plan of the specification

This module fills in the instance of box P from `Gyre.Async.Statement.Sumcheck.Boxes` with the masks of the plan and
with the round counts of bytes A7. A proof takes c_K rounds in the first run and c_M rounds in the second.

With these counts each claim gets an index (`boxP_fits`). With this, `good_params` in
Gyre.Async.Proof.Keys.GoodAll shows that the parameters of the game meet `Good`.

A dealer's count of rounds stays that of `B`. The reason is that the game counts a dealer's claims by values of `A`,
while bytes A7 count them by coordinates. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Plan

open Gyre.Async.Whole

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

/-- Replaces the rounds and masks of box P `B` with those of bytes A7 for rules K6 and M2. All other calls stay those of
`B`.

In the first run (`run = 1`), a proof takes c_K = lg(L) rounds, where L is `z.len` at the statement's index. In the
second run, it takes c_M = c_C + lg(f + 1) rounds, where c_C is lg of `z.cols` at that index.

The masks come from `maskWire`. -/
def boxP (z : Sizes P A) (B : BoxP A P) : BoxP A P :=
  { B with
    rounds := fun s ys st run =>
      if run = 1 then lg (z.len s (z.tau s (.first ys)) (preNo st))
      else lg (z.cols s (z.tau s (.first ys)) (preNo st)) + lg (s.f + 1)
    mask := fun s ys st run j n => maskWire z s ys (preNo st) run j n }

variable {c : Ctx K A P} {z : Sizes P A} {W : Ways K A} {base : Circ K A P} {B : BoxP A P}

theorem boxP_fits (h : Fits c z W base) (hd : ∀ s i prev, (dealClaims c s i prev).length ≤ 2 ^ B.dealRounds s prev)
    (hm : ∀ s prev, s.proves prev = true → 2 * B.dealRounds s prev + 4 ≤ c.nmask s prev) : (boxP z B).Fits c where
  deal := hd
  masks := hm
  chk s η vals k hk := by
    rw [h.circ] at hk ⊢
    exact (h.len s η vals k hk).trans (le_two_pow_lg _)
  mul s ys vals k hk := by
    rw [h.circ] at hk ⊢
    exact (h.len s _ vals k hk).trans (z.len_le_cM s _ k)

end Gyre.Async.Plan
