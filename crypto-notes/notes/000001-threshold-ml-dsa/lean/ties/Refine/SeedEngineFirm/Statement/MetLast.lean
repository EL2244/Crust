import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Statement.SearchEnds
import Refine.SeedEngineFirm.Statement.SearchOwner
/-! # The premises on a batch with given wires and own claims can be met

The batches have no link, so the premises on ties are met with no tie. -/
noncomputable section
namespace Refine.SeedEngineFirm.Met
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)
open Honest Dispute

/-- P is the plan of a built batch. A place reads a wire that callers give, and holder j owns a claim that multiplies and repeats no place. -/
def Mixed (P : program.Plan) (j : ℕ) : Prop := Finished P ∧
  (∃ w ∈ givens P, w < P.own_wires.val ∧ ∃ s ∈ P.steps.val, ∃ f ∈ s.form, w ∈ Batch.reads f) ∧
  ∃ i ∈ under P 0, (i, j) ∈ owned P ∧ IsClaim (line P i) ∧ Slots.Multiplies (line P i) ∧ ∀ s ∈ P.steps.val, ¬ Honest.Repeats (line P i) s
/-- The signing layer reads a given wire from a lane and from a carried value. -/
def ReadsBoth (b : Seen) : Prop := ∃ w ∈ givens b.P, w < b.P.own_wires.val ∧ ∃ u k n x y, (b.reads w 0).1 = [(.lane u k, x), (.carried n, y)]

/-- **The premises of BatchPasses.** All preparers of such a batch go from Join to the reveal. -/
def PassesMet : Prop := Words64 → ∃ aes P j k T x D m, Lawful aes ∧ Mixed P j ∧ Goes aes k T P x D (some m) ∧ Sited P ∧
  (∀ j ∈ members (preparers P), (x j).done + 1 = rounds P) ∧ Valued T P ∧ GivenOn T P ∧ ClaimsTrue T P ∧ TiesTrue P T.mem
/-- **The premises of SearchEnds,** in K. A path asks three questions and then names a holder. View, messages and answers are set by hand. -/
def EndsMet : Prop := ∃ (v : View K) (j len : ℕ) (log : ℕ → ℕ → Bytes) (board : Board) (setup : Bytes) (A U : ℕ) (W : Walk K),
  let C := deadK (deg v.P)
  Mixed v.P j ∧ ReadsBoth v.toSeen ∧ Rules v.toSeen len ∧ Dispute.Shown v.toSeen ∧ Tested C v ∧ Ordered v.P ∧ ReadsEnd v.toSeen ∧ Logged v.P log ∧
  Replied v.P v.x log ∧ failed v.P log = some v.test ∧ A &&& preparers v.P = A ∧ v.P.terms.f.val < (members A).card ∧
  Path C v A log board setup 3 (.named U, W)
/-- **The premises of Unnamed,** in K. Three of four preparers, with the owner of the claim among them, stand beside the coordinator up to a
failed tally. They answer the first question truly, and the step names somebody. An empty answer of the fourth meets this. -/
def UnnamedMet : Prop := Words64 → ∃ aes b A d E T H, ∃ (carried : ℕ → ℕ → Option K) (board : Board) (setup : Bytes) (answers : List _) (V : ℕ),
  let C := deadK (deg b.P); let v := viewIn C b 0; let x (j : ℕ) := (d j).x.mem; let o (j : ℕ) := ownIn C aes (d j) (carried j) 0
  let log (r j : ℕ) := (E.log.getD r []).getD j []; let W := (begin C v).2; let U := preparers b.P
  Lawful aes ∧ (∃ j ∈ members A, Mixed b.P j) ∧ ReadsBoth b ∧ (members A).card = 3 ∧ (members U).card = 4 ∧ ringsOf b.P 0 = [.K] ∧
  Stand aes b A d E T H ∧ GivenFit T b.P A ∧ (∀ j ∈ members A, (d j).x.setup = setup ∧ ReadsHold C (v.of x j) (o j) ∧ OwnTies C v A x T.mem j ∧
    ∀ k, (k, j) ∈ owned b.P → IsClaim (line b.P k) → ∀ n < (line b.P k).count.val, RowTrue C v A x k n) ∧
  Walks C v A x o log board setup W ∧ W.Ok C v ∧ Truly C v A x o board W U answers ∧ (take C v W log board setup U answers).1 = .named V ∧ V ≠ 0

end Refine.SeedEngineFirm.Met
