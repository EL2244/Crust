import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.Watch

/-! # The simulated run without its record, and its counts -/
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
open RobustTables.Sworn (foldl_masks law_foldlM law_byFun gives_fixed)
open RobustTables.Blame.Watching (fixed_of_gives)
set_option linter.unusedSectionVars false
namespace Watching
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}

/-- What the simulator holds of the wires, under fixed functions. -/
theorem holding_gives (B : J.Board) (src runs side) : Gives (byFun g) (holdingOf B src runs side) (falseOf C (low g) (keysIn g) B src runs side) := fun u => by
  rw [holdingOf, (Knitting.true_extra (.inr ())).seq, lawWith_map,
    law_foldlM (F := fun W d => { W with masks := update W.masks d fun e => if Meets C e then latesOf (low g) (.inr d) e else 0 }), foldl_masks, PMF.pure_map]
  · rfl
  · exact fun W d => (gives_fixed (v := low g (.inl (.inr (.inr d)))) rfl).map _ u
theorem fixed_stating (F : X.Front) (j) (c : J.Matter) : fixed g (stating F j c) = .pure (claimOf (low g) F j c) := by
  rcases c with ((_ | _) | (_ | _)) | _ <;> rfl
variable (U g) in
/-- The values for the name that a call may hash. -/
def valueFor (u : Sim J C) : Bytes ⊕ J.Deed C → Val J C
  | .inr (.ask (.name j c)) => trueVal U g u (j, c) | .inr (.prove j c) => trueVal U g u (j, c) | _ => (fun _ => ⟨[], [], 0, [], []⟩, 0)
theorem fixed_valuing (u : Sim J C) (x) : fixed g (valuing U u.up x) = .pure (valueFor U g u x) := by
  have e (j c) : fixed g (stating u.front j c >>= fun S =>
      valOf U (streams u.oath).2 j S <$> holdingOf u.board (sourcesOf c).1 (sourcesOf c).2 (streams u.oath).1) = .pure (trueVal U g u (j, c)) := by
    rw [fixed_bind, fixed_stating, PMF.pure_bind, fixed_map, fixed_of_gives (holding_gives _ _ _ _), PMF.pure_map]; rfl
  rcases x with z | x
  · rfl
  cases x with
  | ask z => cases z <;> first | exact e .. | rfl
  | prove j c => exact e j c
  | _ => rfl
/-- The record after a call. -/
def after (g : Fns J C) (v : Val J C) : J.Oracle C → Chains J C → Chains J C
  | .inr (.inl (.name j c)), T => (update T.1 (.name (j, c)) (T.1 (.name (j, c)) <|> full g (.name (j, c))), update T.2 (j, c) (T.2 (j, c) <|> some v))
  | .inr (.inl (.step r d e)), T => (update T.1 (.step r d e) (T.1 (.step r d e) <|> full g (.step r d e)), T.2)
  | _, T => T
theorem fixed_recording (v : Val J C) (z T) : fixed g (recording v z T) = .pure (g z, after g v z T) := by
  rcases z with z | z | z
  · rfl
  · cases z <;> rfl
  · rfl
theorem fixed_recorded {α : Type} (v : Val J C) (c : J.Code C α) (T) : (fixed g (c.serve (recording v) T)).map Prod.fst = fixed g c := by
  induction c generalizing T with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => exact (PMF.map_bind ..).trans (congrArg l.bind (funext fun b => ih b T))
  | ask z k ih =>
    show (fixed g (recording v z T >>= fun r => (k r.1).serve (recording v) r.2)).map _ = _
    rw [fixed_bind, fixed_recording, PMF.pure_bind]
    exact ih _ _
/-- One call of the simulated run, written out. -/
theorem onDeed_eq (x) (u : Sim J C) : onDeed U w Q key g x u =
    (fixed g ((Onward.whole U w Q key x u.up).serve (recording (valueFor U g u x)) u.chains)).map fun r =>
      (r.1.1, ⟨u.count + deedFee x, r.2, u.failed ∨ Fails u.up.2.2.1 r.1.2.2.2.1 x r.1.1, r.1.2⟩) := by
  rw [onDeed, watch, fixed_bind, fixed_valuing, PMF.pure_bind, bind_pure_comp, fixed_map]
theorem fixed_whole (x) (u : Upper J C) : fixed g (Onward.whole U w Q key x u) =
    (right U w Q key g x (u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1) :=
  ext_mean fun φ => by
    rw [After.mean_fixed, Onward.whole, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, Knitting.lowered, mean_lawWith_serve, mean_lawWith_serve, mean_map, Onward.right,
      under, mean_map]
    rfl
theorem onDeed_up (x) (u : Sim J C) : (onDeed U w Q key g x u).map (fun r => (r.1, r.2.up)) = fixed g (Onward.whole U w Q key x u.up) := by
  rw [onDeed_eq, PMF.map_comp]
  exact fixed_recorded (valueFor U g u x) _ u.chains
/-- A call notes whether its signature has failed. -/
theorem step_failed {x u r u'} (h : Step U w Q key g x u r u') : u'.failed = (u.failed ∨ Fails u.book u'.book x r) := by
  rw [Step, onDeed_eq] at h
  obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff ..).1 h
  cases e
  rfl

/-! ## Whole runs -/
theorem fixed_watch {α : Type} (A : J.Player C α) (u : Sim J C) : fixed g (A.serve (watch U w Q key) u) = lawWith (onDeed U w Q key g) A u := by
  induction A generalizing u with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b u)
  | ask x k ih =>
    show fixed g (watch U w Q key x u >>= fun r => (k r.1).serve (watch U w Q key) r.2) = _
    rw [fixed_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The state of the simulator. -/
def levelled (u : Sim J C) : Right J C := (u.up.1, u.log, u.book, u.note, u.low, ())
theorem onDeed_flat (x) (u : Sim J C) : (onDeed U w Q key g x u).map (fun r => (r.1, levelled r.2)) = Onward.right U w Q key g x (levelled u) := by
  have := congrArg (PMF.map fun r : _ × Upper J C => (r.1, ((r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2, ()) : Right J C)))
    ((onDeed_up (U := U) (w := w) (Q := Q) (key := key) (g := g) x u).trans (fixed_whole x u.up))
  rw [PMF.map_comp, PMF.map_comp] at this
  exact this.trans (PMF.map_id _)
theorem step_count {x u r} (h : r ∈ (onDeed U w Q key g x u).support) : r.2.count = u.count + deedFee x := by
  rw [onDeed_eq] at h
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rfl
/-- One of the three counts. -/
theorem count_le {α : Type} {A : J.Player C α} {o : Bytes ⊕ J.Deed C → Bool} (π : Count → ℕ) (add : ∀ a b, π (a + b) = π a + π b)
    (ho : ∀ x, π (deedFee x) = (o x).toNat) {n : ℕ} (hA : Law.Calls o A n) (u : Sim J C) :
    ∀ r ∈ (lawWith (onDeed U w Q key g) A u).support, π r.2.count ≤ π u.count + n := fun r hr => by
  obtain ⟨m, e⟩ := lawWith_inv_calls (h := onDeed U w Q key g) (Inv := fun m t => π t.count + m ≤ π u.count + n) (fun x t m l i y hy => by
    rw [step_count hy, add, ho]; omega) hA le_rfl r hr
  omega
end Watching
open Watching

theorem marginal : Marginal := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x u => (onDeed_up x u).trans (fixed_whole x u.up)

theorem forget : Forget := fun p X J _ _ _ C U w Q ε key g _ _ α A test => ext_mean fun φ => by
  rw [mean_map, watched, fixed_bind, fixed_sample, mean_bind, After.mean_fixed g (Onward.simRun U w Q key A test), Onward.simRun, mean_lawWith_seq, mean_lawWith_serve,
    mean_lawWith_serve, Knitting.core, mean_lawWith_sample_seq]
  refine mean_congr _ fun b _ => ?_
  simp only [mean_lawWith_seq, Knitting.lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map]
  rw [watchedFrom, fixed_bind, mean_bind, fixed_watch]
  simp only [fixed_map, mean_map]
  have := lawWith_abs levelled (onDeed_flat (U := U) (w := w) (Q := Q) (key := key) (g := g)) A (.start b)
  exact (mean_map _ (fun r : α × Sim J C => (r.1, levelled r.2)) fun r : α × Right J C => mean (fixed g (lift (lift
    (test r.1 r.2.2.2.2.2.1.1.1.1.1 r.2.2.2.2.2.1.1.1.1.2.1.toCore r.2.2.2.2.2.1.1.1.1.2.2)))) fun a => φ (a, r.2.2.2.2.1, r.2.2.2.2.2.1.2)).symm.trans (by rw [this]; rfl)

theorem counted : Counted := fun p X J _ _ _ C U w Q ε key g _ _ α A test h h' m b hA r hr => by
  rw [watchedFrom, mem_fixed_bind, fixed_watch] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨t, -, rfl⟩ := mem_fixed_map.1 hr
  refine ⟨(count_le (·.1) (fun _ _ => rfl) (fun x => ?_) hA.1 _ y hy).trans_eq (zero_add _),
    (count_le (·.2.1) (fun _ _ => rfl) (fun x => ?_) hA.2.1 _ y hy).trans_eq (zero_add _),
    (count_le (·.2.2) (fun _ _ => rfl) (fun x => ?_) hA.2.2 _ y hy).trans_eq (zero_add _)⟩ <;> rcases x with z | x <;>
    first | rfl | (simp only [deedFee]; cases x.Tries <;> rfl)

end RobustTables.Passes.Onward
