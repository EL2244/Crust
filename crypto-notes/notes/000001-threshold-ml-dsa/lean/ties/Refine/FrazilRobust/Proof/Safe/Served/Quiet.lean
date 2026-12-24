import Refine.FrazilRobust.Proof.Safe.Served.Live
import Refine.FrazilRobust.Proof.Safe.Served.Dense
/-! # Steps that need nothing of the engine -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
variable {g : Group} {t : Terms} {B : SeedEngineFirm.Board} {O : Office}

/-- A job that holds no state of the engine. -/
def Quiet : Work → Prop
  | .batch _ | .trial .. => False
  | _ => True
theorem Quiet.live [Ext] {w} (h : Quiet w) : LiveWork g w := by cases w <;> first | exact h.elim | trivial
theorem quiet_of {w} (h : w = .none) : Quiet w := h ▸ trivial
theorem fold_work {α β : Type} {f : β → α → β} (v : β → Work) (h : ∀ b a, v (f b a) = v b) (l : List α) (b : β) : v (l.foldl f b) = v b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (h b a)
theorem spend_work (kind x) : (O.spend kind x).work = O.work := by
  unfold Office.spend
  cases (O.place x).bind _ with
  | none => rfl
  | some b => dsimp only [Option.elim]; split <;> rfl
theorem sift_work (kind) : (O.sift g kind).work = O.work := by
  refine fold_work Office.work (fun N x => ?_) ..
  split; exacts [rfl, spend_work ..]
theorem settle_work (b) : (O.settle g b).work = O.work := by
  unfold Office.settle
  dsimp only
  split
  · rfl
  · exact (sift_work _).trans ((sift_work _).trans (sift_work _))
theorem finish_work (c keep) : (O.finish c keep).work = O.work := by
  refine (spend_work ..).trans (fold_work Office.work (fun N x => ?_) ..)
  dsimp only; split <;> split <;> simp only [spend_work]
theorem rest_work : (O.rest g).1.work = O.work := by
  unfold Office.rest
  split
  · rfl
  · refine fold_work (fun x : Office × _ => x.1.work) (fun _ _ => ?_) ..; rfl
theorem stop_work : O.stop.1.work = O.work := by
  unfold Office.stop
  cases O.beside
  exacts [rfl, finish_work ..]
theorem next_quiet : Quiet (O.next g).1.work := by
  unfold Office.next
  dsimp only
  split
  · trivial
  split
  · unfold Office.list
    cases List.findSome? .. <;> trivial
  · rw [rest_work]; trivial
theorem signed_work (σ) : (O.signed g σ).1.work = O.work := rest_work
theorem lanes_quiet (c) : Quiet (O.lanes g c).1.work := by
  unfold Office.lanes
  dsimp only
  split <;> trivial
variable (h : O.work = .none)
include h
theorem passed_quiet (c) : Quiet (O.passed g c).1.work := by
  unfold Office.passed
  dsimp only
  split
  · rw [signed_work, finish_work]
    refine quiet_of (.trans (fold_work Office.work (fun _ _ => ?_) ..) h); rfl
  · exact lanes_quiet _
theorem decoded_quiet (c U y b) : Quiet (O.decoded g t c U y b).1.work := by
  unfold Office.decoded
  dsimp only
  split
  · exact next_quiet
  · rw [signed_work, settle_work]; exact h ▸ trivial
theorem placed_quiet (c b got) : Quiet (O.placed g t c b got).1.work := by
  unfold Office.placed
  dsimp only
  split
  exacts [decoded_quiet h .., trivial]
omit h in
theorem signedBy_quiet (c x j l ring u v got) : Quiet (O.signedBy g B c x j l ring u v got).1.work := by
  unfold Office.signedBy
  dsimp only
  split
  exacts [trivial, next_quiet]
variable (S : ∀ κ d i, (shiftOf κ d i).isSome)
include S
omit h in
theorem goOn_quiet (c) : ∃ y ∈ O.goOn g c, Quiet y.1.work := by
  unfold Office.goOn
  extract_lets named first sums reply shown count
  split
  · exact ⟨_, rfl, next_quiet⟩
  obtain ⟨picks, e⟩ := Option.isSome_iff_exists.1 (all_some (l := List.range' named count) (f := fun i => (O.kept c.positions[i]!.1).elim (some none)
    fun k => (shiftOf shown c.tale.first i).map (chosen (matrix g) c.mu fun a => (nats k.w.val)[a.val]!)) fun i _ => by
      cases O.kept _
      exacts [rfl, map_some _ (S ..)])
  rw [e]
  refine ⟨_, rfl, ?_⟩
  cases picks.mapM id <;> trivial
theorem step_ends (c got) : Ends (rich (O.step g c got)) fun y => Quiet y.1.work := by
  refine .rich ?_
  unfold Office.step
  split
  · exact ⟨_, rfl, next_quiet⟩
  dsimp only
  split
  exacts [⟨_, rfl, passed_quiet (by exact h) _⟩, ⟨_, rfl, trivial⟩, goOn_quiet S _]
variable (D : Joined.Dense)
include D
theorem tested_ends (c z U) : Ends (O.tested g t c z U) fun y => Quiet y.1.work := by
  refine (Ends.some (chi_some D ..)).bind fun χ _ => ?_
  dsimp only
  split
  · exact step_ends (by exact h) S ..
  refine .pure ?_
  split
  · exact decoded_quiet (stop_work.trans h) ..
  · exact iteInduction (motive := fun y : Office × Said => Quiet y.1.work) (fun _ => next_quiet) fun _ => trivial
theorem judged_ends (e b cleared) : Ends (O.judged g t e b cleared) fun y => Quiet y.1.work := by
  cases e
  exacts [.pure next_quiet, tested_ends h S D .., .pure next_quiet]
omit h S
theorem paired_ends (c x ring claims request got) : Ends (O.paired g t c x ring claims request got) fun y => Quiet y.1.work := by
  unfold Office.paired
  dsimp only
  split
  exacts [.pure next_quiet, (Ends.some (sketch_some D ..)).bind fun _ _ => .pure next_quiet]
theorem sealed_ends (x got) : Ends (O.sealed g t B x got) fun y => Quiet y.1.work :=
  (Ends.tried (named_some D ..)).unless'.bind fun _ _ => .pure next_quiet

end Refine.FrazilRobust.Proof.Served
