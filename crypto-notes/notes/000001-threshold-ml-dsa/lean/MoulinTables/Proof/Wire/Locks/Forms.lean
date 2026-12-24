import MoulinTables.Proof.Wire.Locks.Sends

/-! # Both boards are callers of the operations on the tables -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (calls_or)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type}
attribute [local irreducible] each List.finRange

/-! ## Programs all of whose calls meet a test -/
section All
variable {Q : Type} {A : Q → Type} {P : Q → Prop}
theorem all_bind {c : Prog Q A α} {f : α → Prog Q A β} (h : Only P c) (h' : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem all_pure (a : α) : Only P (pure a : Prog Q A α) := trivial
theorem all_map (f : α → β) {c : Prog Q A α} (h : Only P c) : Only P (f <$> c) := all_bind h fun _ => trivial
theorem all_sample (μ : PMF α) : Only P (sample μ : Prog Q A α) := fun _ _ => trivial
theorem all_call {x : Q} (h : P x) : Only P (call x : Prog Q A (A x)) := ⟨h, fun _ => trivial⟩
theorem all_each {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => unfold each; trivial
  | succ n ih => rw [each_succ]; exact all_bind (h 0) fun _ => all_bind (ih fun i => h i.succ) fun _ => trivial
theorem all_foldlM {f : α → β → Prog Q A α} {l : List β} (h : ∀ a, ∀ b ∈ l, Only P (f a b)) (a : α) : Only P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => rw [List.foldlM_cons]; exact all_bind (h a b (by simp)) fun a => ih (fun a b hb => h a b (by simp [hb])) a
theorem all_serve {Q' σ : Type} {A' : Q' → Type} {h : (x : Q') → σ → Prog Q A (A' x × σ)} (e : ∀ x s, Only P (h x s)) (D : Prog Q' A' α) (s : σ) :
    Only P (D.serve h s) := by
  induction D generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b s
  | ask x k ih => exact all_bind (e x s) fun r => ih r.1 r.2
theorem all_ite {c : Prop} [Decidable c] {a b : Prog Q A α} (h : c → Only P a) (h' : ¬ c → Only P b) : Only P (if c then a else b) := by
  split_ifs with e; exacts [h e, h' e]
end All

/-! ## Own points are asked for parties outside `C⁺` alone -/
theorem owned_secrets (l : Label p) : Only (Owned C') (secretsO (R := R) l) := by cases l <;> first | trivial | exact all_call trivial
theorem owned_locked (σ : Setting R) (o s j) (l : Label p) : Only (Owned C') (lockedO C' σ o s j l) := by
  cases l with
  | step v => exact all_each fun i => all_ite (fun _ => all_map _ (all_ite (fun _ => all_call trivial) fun h => all_call h)) fun _ => trivial
  | _ => trivial
theorem owned_streams (σ : Setting R) (s j) (l : Label p) : Only (Owned C') (streamsO C' σ s j l) := by
  cases l with
  | step v => exact all_map _ (all_each fun i => all_ite (fun _ => all_ite (fun _ => all_call trivial) fun h => all_call h) fun _ => trivial)
  | _ => trivial
theorem owned_opening (J : Job R) (M) (l : Label p) : Only (Owned C') (opening C J M l) := by
  cases l with
  | step v => exact all_ite (fun _ => all_call trivial) fun _ => trivial
  | _ => trivial
theorem owned_pad (j l) (J : Job R) (M) : Only (Owned C') (padSend C C' j l J M) :=
  all_bind (owned_secrets l) fun _ => all_bind (all_sample _) fun _ => all_bind (owned_locked ..) fun _ => all_bind (owned_streams ..) fun _ =>
    all_bind (owned_opening ..) fun _ => trivial
theorem owned_fake (σ : Setting R) (M j) (l : Label p) : Only (Owned C') (fakeO C C' σ M j l) := by
  refine all_bind (owned_secrets l) fun _ => all_bind (all_sample _) fun _ => all_bind (all_sample _) fun _ => ?_
  cases l with
  | step v =>
    refine all_ite (fun _ => all_bind (owned_locked ..) fun _ => all_bind (owned_streams ..) fun _ => all_pure _) fun _ => ?_
    exact all_bind (all_pure _) fun _ => all_bind (owned_streams ..) fun _ => all_pure _
  | _ => trivial
theorem owned_unlock (σ : Setting R) (v i z M) : Only (Owned C') (unlockO C C' σ v i z M) := by
  refine all_bind (owned_secrets _) fun _ => all_bind (all_foldlM (fun _ g hg => ?_) _) fun _ => all_pure _
  have : g ∉ C' := (mem_sdiff.1 (mem_filter.1 (mem_toList.1 hg)).2.1).2
  exact all_bind (all_call this) fun _ => all_pure _
theorem owned_lock (j l) (J : Job R) (M) : Only (Owned C') (lockSend C C' j l J M) := by
  refine all_bind (owned_fake ..) fun a => ?_
  cases l with
  | step v =>
    refine all_bind (all_foldlM (fun _ _ _ => ?_) _) fun _ => all_bind (owned_opening ..) fun _ => all_pure _
    exact all_ite (fun _ => owned_unlock ..) fun _ => all_pure _
  | _ => trivial
theorem owned_board {f g} (h : ∀ j l J M, Only (Owned C') (f j l J M)) (x : Post R) (B : Board R) : Only (Owned C') (boardO C C' f g x B) := by
  refine all_ite (fun _ => ?_) fun _ => trivial
  cases x with
  | hash z => refine all_map _ ?_; cases B.set z <;> [exact all_call trivial; trivial]
  | send j l J => exact all_map _ (h ..)
  | «show» j v i k => exact all_ite (fun _ => all_map _ (all_call trivial)) fun _ => all_map _ (all_call trivial)

/-! ## The boards make no call of `H` -/
abbrev Quiet (c : Code' R α) : Prop := Only (fun x => x.isLeft = false) c
theorem quiet_look (z : Table R) : Quiet (look z) := all_call rfl
theorem quiet_secrets (l : Label p) : Quiet (secretsOf (R := R) l) := by
  cases l with
  | step v => exact all_bind (quiet_look _) fun _ => all_bind (all_each fun _ => quiet_look _) fun _ => trivial
  | _ => trivial
theorem quiet_locked (σ : Setting R) (o s j) (l : Label p) : Quiet (locked C' σ o s j l) := by
  cases l with
  | step v => exact all_each fun i => all_ite (fun _ => all_map _ (quiet_look _)) fun _ => trivial
  | _ => trivial
theorem quiet_streams (σ : Setting R) (s j) (l : Label p) : Quiet (streams C' σ s j l) := by
  cases l with
  | step v => exact all_map _ (all_each fun i => all_ite (fun _ => quiet_look _) fun _ => trivial)
  | _ => trivial
theorem quiet_board {f g} (h : ∀ j l J M, Quiet (f j l J M)) (x : Post R) (B : Board R) : Quiet (board C C' f g x B) := by
  refine all_ite (fun _ => ?_) fun _ => trivial
  cases x with
  | hash z => refine all_map _ ?_; cases B.set z <;> [exact quiet_look _; trivial]
  | send j l J => exact all_map _ (h ..)
  | «show» j v i k => exact all_map _ (quiet_look _)
theorem quiet_pad (x : Post R) (B : Board R) : Quiet (padBoard C C' x B) := by
  refine quiet_board (fun _ l _ _ => ?_) x B
  refine all_bind (quiet_secrets l) fun _ => all_bind (all_sample _) fun _ => all_bind (quiet_locked ..) fun _ => ?_
  exact all_bind (quiet_streams ..) fun _ => all_pure _
theorem quiet_fake (σ : Setting R) (M j) (l : Label p) : Quiet (fake C C' σ M j l) := by
  refine all_bind (quiet_secrets l) fun _ => all_bind (all_sample _) fun _ => all_bind (all_sample _) fun _ => ?_
  cases l with
  | step v =>
    refine all_ite (fun _ => all_bind (quiet_locked ..) fun _ => all_bind (quiet_streams ..) fun _ => all_pure _) fun _ => ?_
    exact all_bind (all_pure _) fun _ => all_bind (quiet_streams ..) fun _ => all_pure _
  | _ => trivial
theorem quiet_unlock (σ : Setting R) (v i z M) : Quiet (unlock C C' σ v i z M) := by
  refine all_bind (quiet_secrets _) fun _ => all_bind (all_foldlM (fun _ _ _ => ?_) _) fun _ => all_pure _
  exact all_bind (quiet_look _) fun _ => all_pure _
theorem quiet_lock (x : Post R) (B : Board R) : Quiet (lockBoard C C' x B) := by
  refine quiet_board (fun j l J M => all_bind (quiet_fake ..) fun a => ?_) x B
  cases l with
  | step v =>
    refine all_bind (all_foldlM (fun _ _ _ => ?_) _) fun _ => all_pure _
    exact all_ite (fun _ => quiet_unlock ..) fun _ => all_pure _
  | _ => trivial

abbrev hashes := ro (V := fun _ : Bytes => Out) fun _ => unif Out
theorem quiet_run {c : Code' R α} (h : Quiet c) (T : Tbl R) (H : Bytes → Option Out) :
    lawWith (under hashes (keeps Table.law)) c (T, H) = (lawWith tab c T).map fun r => (r.1, r.2, H) := by
  induction c generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih =>
    simp only [lawWith, PMF.map_bind]; exact bind_congr_support fun b hb => ih b (h b hb) T
  | ask x k ih =>
    cases x with
    | inl z => exact absurd h.1 (by simp)
    | inr z =>
      have e : under hashes (keeps Table.law) (.inr z) (T, H) = (ro Table.law z T).map fun r => (r.1, r.2, H) := by
        simp only [under, keeps]
        rcases e : T z with _ | y
        · simp only [ro_none _ e, lawWith_map, PMF.map_comp]; erw [lawWith_sample, PMF.map_comp]; rfl
        · simp only [ro_some _ e, lawWith_pure, PMF.pure_map]
      simp only [lawWith, PMF.map_bind]
      erw [e, PMF.bind_map]
      exact congrArg _ (funext fun r => ih r.1 (h.2 _) r.2)
theorem mean_abs {Q σ τ : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} (abs : σ → τ)
    (D : Prog Q A Prop) (s : σ) (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) :
    mean (lawWith h D s) (fun r => ind r.1) = mean (lawWith h' D (abs s)) fun r => ind r.1 := by
  rw [← lawWith_abs abs e, mean_map]
theorem pr_run {h : Host R} {g : (x : Post R) → Board R → Ops R (x.Reply × Board R)} (q : ∀ x B, Quiet (h x B))
    (e : ∀ x B T, lawWith tab (h x B) T = lawWith first (g x B) T) (D : Caller R Prop) :
    Pr (run h D) = (win₁ (around g (absorb D))).toReal := by
  rw [Common.Pr, law_eq_lazy, MoulinCores.Blur.lazy_ro, ← mean_ind_true, mean_map]
  refine congrArg ENNReal.toReal ?_
  unfold run aside win₁ around absorb
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map,
    mean_lawWith_serve]
  refine mean_abs (fun s : Board R × Tbl R × (Bytes → Option Out) => (s.2.2, s.1, s.2.1)) D
    ({}, fun _ => none, fun _ => none) fun x s => ?_
  · cases x with
    | inl z =>
      simp only [under, keeps, lawWith_map, lawWith_sample, PMF.map_comp]
      erw [lawWith_call]
      simp only [under, keeps, lawWith_map, PMF.map_comp]
      erw [lawWith_call]; rfl
    | inr x =>
      have := quiet_run (q x s.1) s.2.1 s.2.2
      simp only [under, lawWith_map, PMF.map_comp] at this ⊢
      erw [this, lawWith_call]
      simp only [under, PMF.map_comp, e]; rfl
theorem absorb_calls {D : Caller R Prop} {n : ℕ} {o : Post R → Bool} (h : Law.Calls (Sum.elim (fun _ => false) o) D n) :
    Law.Calls o (absorb D) n := by
  suffices ∀ (D : Caller R Prop) n H, Law.Calls (Sum.elim (fun _ => false) o) D n → Law.Calls o (Prod.fst <$> D.serve (σ := Bytes → Option Out)
      (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) H) n from this D n _ h
  intro D
  induction D with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n H h b hb => ih b n H (h b hb)
  | ask x k ih =>
    intro n H h
    cases x with
    | inl z => exact fun r _ => ih r.1 n r.2 (h.2 _)
    | inr x => exact ⟨h.1, fun r => ih r _ H (h.2 r)⟩

theorem forms : Forms := fun p R C C' D =>
  ⟨pr_run quiet_pad pad_form D, pr_run quiet_lock lock_form D,
    fun D => ⟨all_map _ (all_serve (owned_board owned_pad) D _), all_map _ (all_serve (owned_board owned_lock) D _)⟩,
    fun h' m hD => absorb_calls (by
      convert calls_or hD.1 hD.2 using 1
      funext x; rcases x with _ | _ | _ | _ <;> rfl)⟩

end MoulinTables.Wire.Locks
