import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Locks.Forms

/-! # The boards with tests on keys are callers of the operations on the tables -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open scoped ENNReal
namespace Forms
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {α : Type} {g : Board X.R → Probe X → Prop}
  {h : Host X.R} {k : (x : Post X.R) → Board X.R → Ops X.R (x.Reply × Board X.R)}

theorem owned_lift {c : Ops X.R α} (o : Only (Owned C') c) : Only (Owned' C') (lift c : Ops' X α) := by
  induction c with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (o b hb)
  | ask x f ih => exact ⟨o.1, fun r => ih r (o.2 r)⟩
theorem owned_probing (o : ∀ x B, Only (Owned C') (k x B)) (x : Post' X) (B : Board X.R) : Only (Owned' C') (probingO g k x B) := by
  cases x with
  | inl x => exact owned_lift (o x B)
  | inr y => exact all_map _ (all_call trivial)
theorem quiet_probing (q : ∀ x B, Quiet (h x B)) (x : Post' X) (B : Board X.R) : Quiet (probing C' g h x B) := by
  cases x with
  | inl x => exact q x B
  | inr y => exact all_map _ (all_map _ (quiet_secrets _))
theorem form_probing (e : ∀ x B T, lawWith tab (h x B) T = lawWith first (k x B) T) (x : Post' X) (B : Board X.R) (T : Tbl X.R) :
    lawWith tab (probing C' g h x B) T = lawWith (first' C') (probingO g k x B) T := by
  cases x with
  | inl x => exact (e x B T).trans (first_lift C' _ T).symm
  | inr y =>
    simp only [probing, probingO, lawWith_map]
    exact congrArg (PMF.map _) (lawWith_call (first' C') (.inr y) T).symm
theorem pr_run' {h : Host' X} {k : (x : Post' X) → Board X.R → Ops' X (x.Reply × Board X.R)} (q : ∀ x B, Quiet (h x B))
    (e : ∀ x B T, lawWith tab (h x B) T = lawWith (first' C') (k x B) T) (D : Caller' X Prop) :
    Pr (run' h D) = (win₁' C' (around' k (absorb' D))).toReal := by
  rw [Common.Pr, law_eq_lazy, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
  refine congrArg ENNReal.toReal ?_
  unfold run' aside win₁' around' absorb'
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map,
    mean_lawWith_serve]
  refine mean_abs (fun s : Board X.R × Tbl X.R × (Bytes → Option Out) => (s.2.2, s.1, s.2.1)) D
    ({}, fun _ => none, fun _ => none) fun x s => ?_
  · cases x with
    | inl z =>
      simp only [under, lawWith_map, lawWith_sample, PMF.map_comp]
      erw [lawWith_call]
      simp only [under, keeps, lawWith_map, PMF.map_comp]
      erw [lawWith_call]; rfl
    | inr x =>
      have := quiet_run (q x s.1) s.2.1 s.2.2
      simp only [under, lawWith_map, PMF.map_comp] at this ⊢
      erw [this, lawWith_call]
      simp only [under, PMF.map_comp, e]; rfl
theorem absorb_calls' {D : Caller' X Prop} {n : ℕ} (c : D.Calls n) : Law.Calls counted' (absorb' D) n := by
  suffices ∀ (D : Caller' X Prop) n H, Law.Calls tries D n → Law.Calls counted' (Prod.fst <$> D.serve (σ := Bytes → Option Out)
      (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) H) n from this D n _ c
  intro D
  induction D with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n H h b hb => ih b n H (h b hb)
  | ask x k ih =>
    intro n H h
    cases x with
    | inl z => exact fun r _ => ih r.1 n r.2 (h.2 _)
    | inr x =>
      have e : counted' x = tries (.inr x) := by rcases x with (_ | _ | _) | _ <;> rfl
      exact ⟨e ▸ h.1, fun r => e ▸ ih r _ H (h.2 r)⟩

end Forms
open Forms in
theorem forms' : Forms' := fun _ _ _ _ _ D =>
  ⟨pr_run' (quiet_probing quiet_pad) (form_probing pad_form) D, pr_run' (quiet_probing quiet_lock) (form_probing lock_form) D,
    fun D => ⟨all_map _ (all_serve (owned_probing (owned_board owned_pad)) D _), all_map _ (all_serve (owned_probing (owned_board owned_lock)) D _)⟩,
    fun _ => absorb_calls'⟩

end RobustTables.Boards
