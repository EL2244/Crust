import Nunatak.Engine.Keygen.Proof.Sound.Ev
/-! # What a step of an honest party keeps

A step raises the stage by one and keeps the party's number, roles and fresh string; from round 3 on it keeps the run's name,
the pair keys and the bodies of earlier rounds. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Sound
open Classical Finset Function Common Nunatak.Protocol
variable {G : FieldQ} {κ : Kem} {α β : Type}

/-- The state `st'` keeps the number, roles and fresh string of `st`, and whether it has stopped. -/
def Base (st st' : PState G κ) : Prop := st'.me = st.me ∧ st'.roles = st.roles ∧ st'.fresh = st.fresh ∧ st'.stopped = st.stopped
/-- The state `st'` keeps besides the run's name, the pair keys and the bodies of the rounds other than `r`. -/
def Kp (r : ℕ) (st st' : PState G κ) : Prop :=
  Base st st' ∧ st'.sid = st.sid ∧ st'.keys = st.keys ∧ ∀ r', r' ≠ r → st'.got r' = st.got r'
theorem Kp.refl (r : ℕ) (st : PState G κ) : Kp r st st := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
theorem Kp.keep {r : ℕ} {st st' : PState G κ} (h : Kp r st st') (j : Party) (b : Body G) : Kp r st (st'.keep r j b) :=
  ⟨h.1, h.2.1, h.2.2.1, fun r' e => (update_of_ne e _ _).trans (h.2.2.2 r' e)⟩
theorem Kp.stage {r : ℕ} {st st' : PState G κ} (h : Kp r st st') (n : ℕ) (k : Option Share) :
    Kp r st { st' with stage := n, kept := k } := h

theorem post_take (st : PState G κ) (r : ℕ) (j : Party) (ib : Outbox G κ) :
    Post (fun o => o.2 = st.keep r j o.1) (st.take r j ib) := by
  unfold PState.take
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.pure rfl
    | with_reducible refine Post.bind fun _ => ?_
    | split
    | dsimp only
theorem Post.take {P : β → Prop} {st : PState G κ} {r : ℕ} {j : Party} {ib : Outbox G κ}
    {f : Body G × PState G κ → PProg G κ β} (h : ∀ b, Post P (f (b, st.keep r j b))) : Post P (st.take r j ib >>= f) :=
  Post.bind' _ (post_take st r j ib) fun ⟨b, _⟩ e => by dsimp only at e; subst e; exact h b
theorem post_fold (st : PState G κ) (r : ℕ) (ib : Outbox G κ) (l : List Party) :
    Post (Kp r st) (l.foldlM (fun st j => do pure (← PState.take st r j ib).2) st) := by
  suffices ∀ st', Kp r st st' → Post (Kp r st) (l.foldlM (fun st j => do pure (← PState.take st r j ib).2) st') from
    this st (Kp.refl r st)
  induction l with
  | nil => exact fun st' h => Post.pure h
  | cons j l ih =>
    intro st' h
    rw [List.foldlM_cons, bind_assoc]
    exact Post.take fun b => Post.pure_bind (ih _ (h.keep j b))

variable (st : PState G κ) (ext : Over) (expandA : Rho → Mat) (ib : Outbox G κ)
theorem post₀ : Post (fun o => Base st o.2 ∧ o.2.stage = 1 ∧ ∃ l, o.2.heard₀ st.me = some (st.fresh, l)) st.round₀ :=
  Post.bind fun l => Post.pure ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, l, update_self ..⟩
theorem post₁ : Post (fun o => Base st o.2 ∧ o.2.stage = 2 ∧ o.2.heard₀ st.me = st.heard₀ st.me) (st.round₁ ib) :=
  Post.bind fun _ => Post.bind fun _ => Post.bind fun _ => Post.pure ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, if_pos rfl⟩
theorem post₂ : Post (fun o => Base st o.2 ∧ o.2.stage = 3) (st.round₂ ib) := by
  unfold PState.round₂
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
theorem post_round₃ : Post (fun o => Kp 2 st o.2 ∧ o.2.stage = 4) (st.round₃ ib) := by
  unfold PState.round₃
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_round₄ : Post (fun o => Kp 3 st o.2 ∧ o.2.stage = 5) (st.round₄ ib) := by
  unfold PState.round₄
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_round₅ : Post (fun o => Kp 4 st o.2 ∧ o.2.stage = 6) (st.round₅ ext ib) := by
  unfold PState.round₅
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_round₆ : Post (fun o => Kp 5 st o.2 ∧ o.2.stage = 7) (st.round₆ ext expandA ib) := by
  unfold PState.round₆
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_round₇ : Post (fun o => Kp 6 st o.2 ∧ o.2.stage = 8) (st.round₇ ext expandA ib) := by
  unfold PState.round₇
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_round₈ : Post (fun o => Kp 7 st o.2 ∧ o.2.stage = 9) (st.round₈ ext expandA ib) := by
  unfold PState.round₈
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _
theorem post_last : Post (fun o => Kp 8 st o.2 ∧ o.2.stage = 10) (st.last ext expandA ib) := by
  unfold PState.last
  repeat' first
    | with_reducible exact Post.fail
    | with_reducible exact Post.fail_bind
    | with_reducible refine Post.take fun _ => ?_
    | with_reducible refine Post.pure_bind ?_
    | with_reducible refine Post.bind' _ (post_fold _ _ _ _) fun _ _ => ?_
    | with_reducible refine Post.bind fun _ => ?_
    | with_reducible refine Post.pure ?_
    | split
    | dsimp only
  all_goals
    refine ⟨Kp.stage ?_ _ _, rfl⟩
    repeat' first | assumption | exact Kp.refl _ _ | refine Kp.keep ?_ _ _

/-- What a step keeps. -/
def Frame (st st' : PState G κ) : Prop :=
  Base st st' ∧ st'.stage = st.stage + 1 ∧
    (3 ≤ st.stage → st'.sid = st.sid ∧ st'.keys = st.keys ∧ ∀ r, r + 1 ≠ st.stage → st'.got r = st.got r)
theorem post_step : Post (fun o => Frame st o.2) (st.step ext expandA ib) := by
  have late : ∀ {p : PProg G κ (Outbox G κ × PState G κ)} (k : ℕ), st.stage = k + 1 →
      Post (fun o => Kp k st o.2 ∧ o.2.stage = k + 2) p → Post (fun o => Frame st o.2) p := fun k e h τ o ho =>
    let ⟨h1, h2⟩ := h τ o ho
    ⟨h1.1, by rw [h2, e], fun _ => ⟨h1.2.1, h1.2.2.1, fun r hr => h1.2.2.2 r (by omega)⟩⟩
  unfold PState.step
  split
  next e => exact fun τ o ho => let h := post₀ st τ o ho; ⟨h.1, by rw [h.2.1, e], fun l => by omega⟩
  next e => exact fun τ o ho => let h := post₁ st ib τ o ho; ⟨h.1, by rw [h.2.1, e], fun l => by omega⟩
  next e => exact fun τ o ho => let h := post₂ st ib τ o ho; ⟨h.1, by rw [h.2, e], fun l => by omega⟩
  next e => exact late 2 e (post_round₃ st ib)
  next e => exact late 3 e (post_round₄ st ib)
  next e => exact late 4 e (post_round₅ st ext ib)
  next e => exact late 5 e (post_round₆ st ext expandA ib)
  next e => exact late 6 e (post_round₇ st ext expandA ib)
  next e => exact late 7 e (post_round₈ st ext expandA ib)
  next e => exact late 8 e (post_last st ext expandA ib)
  next => exact Post.fail

end Nunatak.Engine.Keygen.Sound
