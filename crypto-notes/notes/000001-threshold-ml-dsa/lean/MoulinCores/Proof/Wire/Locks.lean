import MoulinCores.Proof.Wire.Locks.Until
import MoulinCores.Proof.Wire.Locks.Inner
import MoulinCores.Proof.Wire.Locks.Joined
import MoulinCores.Proof.Wire.Locks.SumsFirst
import MoulinCores.Proof.Wire.Locks.Rare

/-! # Weights, wraps and locks -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
namespace Locks
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-! ## A run beside a board that makes no call of `H` -/
abbrev Quiet {α : Type} (c : With (R := R) Bytes (fun _ => Out) α) : Prop := c.Calls Sum.isLeft 0
theorem quiet_bind {α β : Type} {c : With (R := R) Bytes (fun _ => Out) α} {f : α → With (R := R) Bytes (fun _ => Out) β} (h : Quiet c)
    (h' : ∀ a, Quiet (f a)) : Quiet (c >>= f) := Prog.Calls.bind h h'
theorem quiet_look (z : Table R) : Quiet (look z) := Prog.Calls.call_zero rfl 0
theorem quiet_secrets (l : Label) : Quiet (secretsOf (R := R) l) := by
  cases l with
  | release a v => exact quiet_bind (quiet_look _) fun _ => quiet_bind (quiet_look _) fun _ => trivial
  | _ => trivial
theorem quiet_cover (σ : Setting R) (s j) (l : Label) (m) : Quiet (cover C' σ s j l m) := by
  cases l with
  | release a v =>
    simp only [cover]; split_ifs
    · exact quiet_bind (quiet_look _) fun _ => quiet_bind (quiet_look _) fun _ => trivial
    · trivial
  | _ => trivial
theorem quiet_board {f} (h : ∀ j l J M, Quiet (f j l J M)) (x : Post R) (B : Board R) : Quiet (board C f x B) := by
  unfold board; split_ifs
  · cases x with
    | fix a y => trivial
    | hash z => refine Prog.Calls.map ?_; cases B.set z <;> [exact quiet_look _; trivial]
    | send j l J => exact Prog.Calls.map (h ..)
  · trivial
theorem quiet_pad (x : Post R) (B : Board R) : Quiet (padBoard C C' x B) :=
  quiet_board (fun j l J M => quiet_bind (quiet_secrets l) fun _ => quiet_bind (Prog.Calls.sample _ 0) fun _ =>
    quiet_bind (quiet_cover ..) fun _ => Prog.Calls.pure ..) x B
theorem quiet_lock (x : Post R) (B : Board R) : Quiet (lockBoard C C' x B) := by
  refine quiet_board (fun j l J M => quiet_bind (quiet_bind (quiet_secrets l) fun _ => quiet_bind (Prog.Calls.sample _ 0) fun _ => ?_)
    fun _ => Prog.Calls.pure ..) x B
  dsimp only
  split_ifs
  · trivial
  · exact quiet_bind (quiet_cover ..) fun _ => Prog.Calls.pure ..

abbrev hashes := ro (V := fun _ : Bytes => Out) fun _ => unif Out
theorem quiet_run {α : Type} {c : With (R := R) Bytes (fun _ => Out) α} (h : Quiet c) (T : Tbl R) (H : Bytes → Option Out) :
    lawWith (under hashes (keeps Table.law)) c (T, H) = (lawWith tab c T).map fun r => (r.1, r.2, H) := by
  induction c generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) T)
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
theorem pr_run {h : Host R} (q : ∀ x B, Quiet (h x B)) (D : Caller R Prop) : Pr (run h D) = (winOn h (absorb D)).toReal := by
  rw [Common.Pr, law_eq_lazy, Blur.lazy_ro, ← mean_ind_true, mean_map]
  refine congrArg ENNReal.toReal ?_
  unfold run aside winOn absorb
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  refine mean_abs (fun s : Board R × Tbl R × (Bytes → Option Out) => (s.2.2, s.1, s.2.1)) D ({}, fun _ => none, fun _ => none) fun x s => ?_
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
      simp only [onTable, under, PMF.map_comp]; rfl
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

theorem locks (F : Fine (R := R) C C' ε) (D : Env R) (n : ℕ) (h : Law.Calls counted D n) :
    winOn (padBoard C C') D ≤ winOn (lockBoard C C') D + n * .ofReal ε := by
  have w : win C C' [.secrets, .inner] .early D = win C C' [.secrets] .early D := by
    have := blur_test (ν := Cell.law R) (k := mid C C' [.secrets, .inner] .early) (k' := mid C C' [.secrets] .early)
      (fun x S => Blur.right _ fun _ => Blur.drop _ _) D {} (fun _ => none) fun r => pure r.1
    have e (a : Prop) (T : Cells R) : lazy (Cell.law R) (pure a : Code R Prop) T True = ind a := by
      rw [← mean_ind_true]; exact mean_pure _ _
    simp only [e] at this; exact this
  have l : lose C C' [.secrets, .inner] .early D = lose C C' [.secrets] .early D :=
    blur_test (ν := Cell.law R) (k := mid C C' [.secrets, .inner] .early) (k' := mid C C' [.secrets] .early)
      (fun x S => Blur.right _ fun _ => Blur.drop _ _) D {} (fun _ => none) fun r => anyOf C' r.2 r.2.log
  refine (untilBad F D).trans (add_le_add (w ▸ (inner F D).1.trans (joined F D)) ?_)
  calc _ = lose C C' [.secrets] .early D := l
    _ ≤ lose C C' [] .mid D := (inner F D).2.trans_eq (lose_drop ..)
    _ ≤ lose C C' [] .last D := (sumsFirst F D).trans_eq (lose_drop ..)
    _ ≤ _ := rare F D n h
end Locks

open Locks in
theorem stepLocks : StepLocks := fun p R C C' ε D h' m ok rings sub card hD => by
  have F : Fine (R := R) C C' ε := ⟨ok, rings, sub, card⟩
  have pos : 0 ≤ ε := by
    by_contra c
    have := unif_le F .top 0
    rw [ENNReal.ofReal_of_nonpos (not_le.1 c).le, mean_ind_eq, nonpos_iff_eq_zero] at this
    exact (PMF.mem_support_uniformOfFintype _) this
  have calls : Law.Calls counted (absorb D) (h' + m) := absorb_calls (by
    convert calls_or hD.1 hD.2 using 1
    funext x; rcases x with _ | _ | _ | _ <;> rfl)
  rw [pr_run quiet_pad, pr_run quiet_lock]
  refine (toReal_le_add_ofReal (b := winOn (lockBoard C C') (absorb D)) (e := (h' + m : ℕ) * ε) (mean_ind_ne_top _ _) (by positivity) ?_).trans ?_
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; exact locks F _ _ calls
  · have : ((h' + m : ℕ) : ℝ) * ε ≤ (h' + m) * ε := by push_cast; exact le_rfl
    exact add_le_add le_rfl this

end MoulinCores.Wire
