import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Locks.Forms

/-! # Boards do not call `H`, so a caller may answer it itself -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open scoped ENNReal
namespace Hashes
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {σ α : Type} (a : (z : Bytes) → σ → PMF (Out × σ))

theorem quiet_any {c : Code' X.R α} (h : Quiet c) (T : Tbl X.R) (s : σ) :
    lawWith (under (R' := fun _ => Out) a (keeps Table.law)) c (T, s) = (lawWith tab c T).map fun r => (r.1, r.2, s) := by
  induction c generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih =>
    simp only [lawWith, PMF.map_bind]; exact Locks.bind_congr_support fun b hb => ih b (h b hb) T
  | ask x k ih =>
    cases x with
    | inl z => exact absurd h.1 (by simp)
    | inr z =>
      have e : under (R' := fun _ => Out) a (keeps Table.law) (.inr z) (T, s) = (ro Table.law z T).map fun r => (r.1, r.2, s) := by
        simp only [under, keeps]
        rcases e : T z with _ | y
        · simp only [ro_none _ e, lawWith_map, PMF.map_comp]; erw [lawWith_sample, PMF.map_comp]; rfl
        · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
      simp only [lawWith, PMF.map_bind]
      erw [e, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
/-- The caller with the host `a` for `H`, from the state `s`. -/
def answered (D : Caller' X Prop) (s : σ) : Env' X := Prod.fst <$> D.serve (σ := σ)
  (fun | .inl z, t => sample (a z t) | .inr x, t => (·, t) <$> call x) s
/-- A caller that makes no call of `H`. -/
def embed (D : Env' X) : Caller' X Prop := D.via fun x => call (R := Two (fun _ => Out) Post'.Reply) (.inr x)
theorem answered_embed (D : Env' X) (s : σ) : answered a (embed D) s = D := by
  induction D with
  | ret b => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem run_any {h : Host' X} (q : ∀ x B, Quiet (h x B)) (D : Caller' X Prop) (s : σ) :
    mean (lawWith (R := fun _ => Out) a (run' h D) s) (fun r => ind r.1) =
      mean (lawWith (under tab h) (answered a D s) ({}, fun _ => none)) fun r => ind r.1 := by
  unfold run' aside answered
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  refine mean_abs (fun u : Board X.R × Tbl X.R × σ => (u.2.2, u.1, u.2.1)) D ({}, fun _ => none, s) fun x u => ?_
  cases x with
  | inl z =>
    simp only [under, lawWith_map, lawWith_sample, PMF.map_comp]
    erw [lawWith_call]
    simp only [under, keeps, lawWith_map, PMF.map_comp]
    erw [lawWith_call]; rfl
  | inr x =>
    have := quiet_any a (q x u.1) u.2.1 u.2.2
    simp only [under, lawWith_map, PMF.map_comp] at this ⊢
    erw [this, lawWith_call]
    simp only [under, PMF.map_comp]; rfl
theorem pr_env {h : Host' X} (q : ∀ x B, Quiet (h x B)) (E : Common.Env Bytes fun _ => Out) (D : Caller' X Prop) :
    E.Pr (run' h D) = Pr (run' h (embed (sample E.start >>= answered E.answer D))) := by
  rw [Env.pr_eq_mean, Common.Pr, law_eq_lazy, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
  refine congrArg ENNReal.toReal ?_
  rw [run_any hashes q, answered_embed, mean_lawWith_sample_seq]
  exact congrArg _ (funext fun s => run_any E.answer q D s)
theorem calls_answered {D : Caller' X Prop} {n : ℕ} (h : D.Calls n) (s : σ) : (embed (answered a D s)).Calls n := by
  induction D generalizing n s with
  | ret b => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) s
  | ask x k ih =>
    cases x with
    | inl z => exact fun r _ => ih r.1 (h.2 _) r.2
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r) s⟩
theorem quiet_real (x : Post X.R) (B : Board X.R) : Quiet (realBoard C C' x B) := by
  refine quiet_board (fun _ l _ _ => all_map _ ?_) x B
  refine all_bind (quiet_secrets l) fun _ => all_bind (quiet_look _) fun _ => all_bind (quiet_locked ..) fun _ => ?_
  exact all_bind (quiet_streams ..) fun _ => all_pure _
theorem quiet_probing (g) {h : Host X.R} (q : ∀ x B, Quiet (h x B)) (x : Post' X) (B : Board X.R) : Quiet (probing C' g h x B) := by
  cases x with
  | inl x => exact q x B
  | inr y => exact all_map _ (all_map _ (quiet_secrets _))
end Hashes

theorem stepShutEnv_of (h : StepShut) : StepShutEnv := fun p X C C' ε E D n ok rings sub card hD => by
  rw [truthful, strict, Hashes.pr_env (Hashes.quiet_probing _ Hashes.quiet_real), Hashes.pr_env (Hashes.quiet_probing _ Hashes.quiet_real)]
  refine (h p X C C' ε (Hashes.embed (sample E.start >>= Hashes.answered E.answer D)) n ok rings sub card ?_).1
  exact fun s _ => Hashes.calls_answered E.answer hD s

end RobustTables.Boards
