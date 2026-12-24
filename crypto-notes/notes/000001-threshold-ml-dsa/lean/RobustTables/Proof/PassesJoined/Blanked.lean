import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.PassesJoined.BlankedFlat
import RobustTables.Proof.Joined.Game.Counts
import RobustTables.Proof.Luck.Flat

/-! # The runs may stand on a nonce and a key of zero -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
open Blanking
open MoulinCores.Blur (lazy_ro)

theorem blanked_holds : Blanked := by
  intro p X J _ _ _ C U Q ε ν key α A test h h' m fine ok calls
  have c := (Knitting.counts p X J C U Q h h' m α A calls).1
  let F (r : α × X.State × Tab (Course.Oracle.Val (X := X))) : ℝ≥0∞ :=
    mean (lawWith (ro (cells J C ν)) (test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2) r.2.2) fun y => ind y.1
  have a := hop (U := U) (N := Q) (key := key) (g := ro (cells J C ν)) (Shown.parted fine.ok) ⟨⟨ε, fine⟩, ok.course, ok.least⟩ (fun _ => none)
    (aside Extra.law (Knitting.core U A)) (Knitting.unsworn_eq U A ▸ c) F fun _ => mean_ind_le_one _ _
  have pos : 0 ≤ J.R.price C (h' + m) ((J.Y.most + 2) * m) := by unfold Course.price; positivity
  rw [← ENNReal.ofReal_add pos pos, ← two_mul, ← Knitting.unsworn_eq] at a
  rw [lazy_closed (J := J) (C := C), ← mean_ind_true, lazy_ro, mean_map, ranTest, mean_lawWith_seq]
  refine le_trans (mean_mono _ fun r _ => ?_) (a.trans (add_le_add (le_of_eq ?_) le_rfl))
  · split_ifs with b
    · exact mean_ind_le_one _ _
    · rw [mean_lawWith_map]
      exact mean_mono _ fun y _ => ind_mono fun k => k.resolve_right b
  · rw [mean_bind]
    refine mean_congr _ fun w₁ _ => ?_
    rw [mean_bind]
    refine mean_congr _ fun w₂ _ => ?_
    have e := congrArg (mean · ind) (Blanking.flat U (w₁, w₂) Q key ν A test)
    simp only [Knitting.drawn] at e ⊢
    rw [Luck.lazy_map, mean_map] at e
    rw [e, lazy_ro, mean_map, mean_lawWith_seq]

end RobustTables.Passes.Onward
