import RobustTables.Proof.Blame.Watch

/-! # The whole simulated run: without its record, and its counts -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Watching
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C}

theorem fixed_watch {α : Type} (A : Y.Player C α) (u : Sim Y C) : fixed g (A.serve (watch C' Q key) u) = lawWith (onDeed C' Q key g) A u := by
  induction A generalizing u with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b u)
  | ask x k ih =>
    show fixed g (watch C' Q key x u >>= fun r => (k r.1).serve (watch C' Q key) r.2) = _
    rw [fixed_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The state of the simulator. -/
def flat (u : Sim Y C) : Right Y C := (u.up.1, u.log, u.book, u.note, u.state, ())
theorem onDeed_flat (x) (u : Sim Y C) : (onDeed C' Q key g x u).map (fun r => (r.1, flat r.2)) = Sworn.right C' Q key g x (flat u) := by
  have := congrArg (PMF.map fun r : _ × Upper Y C => (r.1, ((r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2, ()) : Right Y C)))
    ((onDeed_up (C' := C') (Q := Q) (key := key) (g := g) x u).trans (fixed_whole x u.up))
  rw [PMF.map_comp, PMF.map_comp] at this
  exact this.trans (PMF.map_id _)
theorem step_count {x u r} (h : r ∈ (onDeed C' Q key g x u).support) : r.2.count = u.count + deedFee x := by
  rw [onDeed_eq] at h
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rfl
/-- One of the three counts. -/
theorem count_le {α : Type} {A : Y.Player C α} {o : Bytes ⊕ Y.Deed C → Bool} (π : Count → ℕ) (add : ∀ a b, π (a + b) = π a + π b)
    (ho : ∀ x, π (deedFee x) = (o x).toNat) {n : ℕ} (hA : Law.Calls o A n) (u : Sim Y C) :
    ∀ r ∈ (lawWith (onDeed C' Q key g) A u).support, π r.2.count ≤ π u.count + n := fun r hr => by
  obtain ⟨m, e⟩ := lawWith_inv_calls (h := onDeed C' Q key g) (Inv := fun m t => π t.count + m ≤ π u.count + n) (fun x t m l i y hy => by
    rw [step_count hy, add, ho]; omega) hA le_rfl r hr
  omega
end Watching
open Watching

theorem forget : Forget := fun p X Y C C' Q ε key g _ _ α A test => ext_mean fun φ => by
  rw [mean_map, watched, fixed_bind, fixed_sample, mean_bind, After.mean_fixed g (Sworn.simRun C' Q key A test), Sworn.simRun, mean_lawWith_seq, mean_lawWith_serve,
    mean_lawWith_serve, core, mean_lawWith_sample_seq]
  refine mean_congr _ fun b _ => ?_
  simp only [mean_lawWith_seq, lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map]
  rw [watchedFrom, fixed_bind, mean_bind, fixed_watch]
  simp only [fixed_map, mean_map]
  have := lawWith_abs flat (onDeed_flat (C' := C') (Q := Q) (key := key) (g := g)) A (.start b)
  exact (mean_map _ (fun r : α × Sim Y C => (r.1, flat r.2)) fun r : α × Right Y C => mean (fixed g (lift (test r.1 r.2.2.2.2.2.1.1 r.2.2.2.2.2.1.2.1.toCore r.2.2.2.2.2.1.2.2)))
    fun a => φ (a, r.2.2.2.2.1)).symm.trans (by rw [this]; rfl)

theorem counted : Counted := fun p X Y C C' Q ε key g _ _ α A test h h' m b hA r hr => by
  rw [watchedFrom, mem_fixed_bind, fixed_watch] at hr
  obtain ⟨y, hy, hr⟩ := hr
  obtain ⟨t, -, rfl⟩ := mem_fixed_map.1 hr
  refine ⟨(count_le (·.1) (fun _ _ => rfl) (fun x => ?_) hA.1 _ y hy).trans_eq (zero_add _),
    (count_le (·.2.1) (fun _ _ => rfl) (fun x => ?_) hA.2.1 _ y hy).trans_eq (zero_add _),
    (count_le (·.2.2) (fun _ _ => rfl) (fun x => ?_) hA.2.2 _ y hy).trans_eq (zero_add _)⟩ <;> rcases x with z | x <;>
    first | rfl | (simp only [deedFee]; cases x.Tries <;> rfl)

end RobustTables.Blame
