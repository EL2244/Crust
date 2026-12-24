import Refine.Freshet.Statement.Prepare.Safety
/-! # The reduction to the model forges only on a forgery -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical _root_.Freshet

/-- The card names a table for which an honest party vouched, the finalization passes the judge of the game under the terms of this card, and fewer than
N - 2f honest parties sent a finalize vote on the message under the key of its view. This is the last case of Forged without the test of the vouches on the card. -/
def Unvoiced [Lock] {Y : Setting} (T : Y.Table) (a : Rho × Mat) (o : Code.Output) (s : State Y) : Prop :=
  ∃ c ∈ (readCard Y.s (bytes o.card.val)).toOption, let M := bytes o.M.val
    c.1.tab ++ c.1.terms.bytes ∈ s.vouched ∧ c.1.Takes (Accepts T a) M (bytes o.fin.val) ∧
    (Finset.univ.filter fun i => i ∉ Y.C ∧ (i, c.1.terms.keyFor (Y.view M), M) ∈ s.finals).card < Y.s.n - 2 * Y.s.f
/-- **True votes give the reduction nothing.** The first term of Carried is at most the chance that a link fails or that the output is such a forgery. So the
reduction does not forge by means of its own, and a run on sound links whose output has N - 2f true finalize votes adds nothing to this term. -/
def Tight : Prop := ∀ [Lock] (Y : Setting) E (A : Adversary Y), Y.Ok →
  .ofReal (Dealing.chance (toModel E A) Dealing.Ending.Forged) ≤ odds A fun T a o s => ¬ s.sound ∨ Unvoiced T a o s

end Refine.Freshet.Whole
