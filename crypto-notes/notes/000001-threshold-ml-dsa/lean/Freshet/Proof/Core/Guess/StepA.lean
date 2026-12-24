import Freshet.Proof.Core.Guess.StepE
/-! # The core game, with slot `n`'s secrets blanked

A win that reuses slot `n`'s binding needs slot `n` unanswered, so the win is the same in a game where slot `n`'s answer
is refused and marked given. That game never reads slot `n`'s nonce, its named `w₁`, its digest or its challenge, so they
may be blanked, and the calls that computed the challenge, whose answers nothing reads, may be left out. -/
noncomputable section
namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal

/-- Slot `n` with its secrets blanked. -/
def blankSlot (e : Slot) : Slot := ⟨0, e.g, e.bound.map fun b => ⟨b.msg, 0, b.salt, [], 0⟩, e.answered⟩
/-- The state with slot `n`'s secrets blanked. -/
def blank {S : Signer} (n : ℕ) (st : State S) : State S :=
  ⟨st.s, st.t, st.r, fun k => if k = n then (st.slots k).map blankSlot else st.slots k⟩

variable (S : Signer)
/-- The core signer's steps with slot `n` blanked: its nonce is drawn and shown but not kept, its binding makes the
digest and the challenge calls but keeps only the message and the salt, and its answer is refused and marked given. When
`calls` is false, the binding leaves out the challenge calls. -/
def stepN (n : ℕ) (calls : Bool) (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .hash y, st => step S a (.hash y) st
  | .key r o, st => step S a (.key r o) st
  | .show k g, st => if k = n then (match st.t, st.slots k with
      | some _, none => if k < S.cap then do
          let y ← sample S.nonce
          pure (some (S.form (image a.2 (rotP g y))), { st with slots := update st.slots k (some ⟨0, g, none, false⟩) })
        else pure (none, st)
      | _, _ => pure (none, st)) else step S a (.show k g) st
  | .bind k msg w1, st => if k = n then (match st.t, st.slots k with
      | some t, some e => match e.bound with
        | none => do
          let salt ← sample (unif Salt)
          let mu ← digest call (PK.of a t) (formatted salt msg)
          if calls then do let _ ← challengeOf call mu w1 else pure ()
          pure (some salt, { st with slots := update st.slots k (some { e with bound := some ⟨msg, 0, salt, [], 0⟩ }) })
        | some _ => pure (none, st)
      | _, _ => pure (none, st)) else step S a (.bind k msg w1) st
  | .answer k, st => if k = n then pure (match st.slots k with
      | some e => match e.bound with
        | some _ => if st.shownTo k then
            (none, { st with slots := update st.slots k (some { e with answered := true }) })
          else (none, st)
        | none => (none, st)
      | none => (none, st)) else step S a (.answer k) st

/-- The core game with these steps, and the win that reuses slot `n`. -/
def gameN (n : ℕ) (calls : Bool) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (stepN S n calls a) ⟨s, none, 0, fun _ => none⟩
  winsE (reuseAt n) a r.1 r.2
variable {S}

/-- **Leaving out the challenge calls changes nothing**: nothing reads their answers. -/
theorem pr_gameN_calls (n : ℕ) (𝒜 : Adversary S) : Pr (gameN S n true 𝒜) = Pr (gameN S n false 𝒜) := by
  rw [pr_eq, pr_eq]
  refine congrArg ENNReal.toReal ?_
  unfold gameN
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  refine oddsAt_serve_congr (fun x st G T => ?_) (𝒜 a) _ (fun r => winsE (reuseAt n) a r.1 r.2) _
  cases x with
  | bind k msg w1 =>
    by_cases hk : k = n
    · simp only [stepN, if_pos hk, if_true, Bool.false_eq_true, if_false]
      rcases ht : st.t with _ | t
      · rfl
      rcases hs : st.slots k with _ | e
      · rfl
      rcases hb : e.bound with _ | b
      · simp only [hb, LawfulMonad.bind_assoc, pure_bind]
        rw [oddsAt_sample, oddsAt_sample]
        refine congrArg _ (funext fun salt => ?_)
        rw [oddsAt_seq, oddsAt_seq]
        refine congrArg _ (funext fun r => ?_)
        exact oddsAt_unread _ _ _
      · simp only [hb]
    · simp only [stepN, if_neg hk]
  | hash y => rfl
  | key r o => rfl
  | «show» k g => rfl
  | answer k => rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Slot `n` answers at this step. -/
def AnsN (n : ℕ) (x : Move S.X S.Off) (st : State S) : Prop :=
  x = .answer n ∧ ∃ e b, st.slots n = some e ∧ e.bound = some b ∧ st.shownTo n

theorem blank_slots_ne {n k : ℕ} (hk : k ≠ n) (st : State S) : (blank n st).slots k = st.slots k := by simp [blank, hk]
theorem blank_slots_n (n : ℕ) (st : State S) : (blank n st).slots n = (st.slots n).map blankSlot := by simp [blank]
theorem blank_shownTo (n : ℕ) (st : State S) (k : ℕ) : (blank n st).shownTo k ↔ st.shownTo k := by
  unfold State.shownTo
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  by_cases c : i = n
  · subst c; rw [blank_slots_n]; cases st.slots i <;> simp
  · rw [blank_slots_ne c]
theorem blank_upd {n k : ℕ} (hk : k ≠ n) (st : State S) (e : Option Slot) :
    blank n ({ st with slots := update st.slots k e } : State S) =
      ({ blank n st with slots := update (blank n st).slots k e } : State S) := by
  simp only [blank, State.mk.injEq, true_and]
  funext j
  by_cases c : j = n
  · subst c; simp [update_of_ne (Ne.symm hk)]
  · by_cases d : j = k
    · subst d; simp [c]
    · simp [c, d, update_of_ne d]
theorem blank_upd_n (n : ℕ) (st : State S) (e : Slot) :
    blank n ({ st with slots := update st.slots n (some e) } : State S) =
      ({ blank n st with slots := update (blank n st).slots n (some (blankSlot e)) } : State S) := by
  simp only [blank, State.mk.injEq, true_and]
  funext j
  by_cases c : j = n
  · subst c; simp
  · simp [c, update_of_ne c]
theorem blank_t (n : ℕ) (st : State S) : (blank n st).t = st.t := rfl
theorem blankSl_upd {n k : ℕ} (hk : k ≠ n) (sl : ℕ → Option Slot) (e : Option Slot) :
    (fun j => if j = n then (update sl k e j).map blankSlot else update sl k e j) =
      update (fun j => if j = n then (sl j).map blankSlot else sl j) k e := by
  funext j
  by_cases c : j = n
  · subst c; simp [update_of_ne (Ne.symm hk)]
  · by_cases d : j = k
    · subst d; simp [c]
    · simp [c, d, update_of_ne d]
theorem blankSl_upd_n (n : ℕ) (sl : ℕ → Option Slot) (e : Slot) :
    (fun j => if j = n then (update sl n (some e) j).map blankSlot else update sl n (some e) j) =
      update (fun j => if j = n then (sl j).map blankSlot else sl j) n (some (blankSlot e)) := by
  funext j
  by_cases c : j = n
  · subst c; simp
  · simp [c, update_of_ne c]


/-- **Away from slot `n`'s answer, the blanked steps are the image of the core steps.** -/
theorem stepN_blank (n : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (st : State S) (hx : ¬ AnsN n x st) :
    stepN S n true a x (blank n st) = (fun r => (r.1, blank n r.2)) <$> step S a x st := by
  cases x with
  | hash y => simp only [stepN, step, Functor.map_map]
  | key r o =>
    simp only [stepN, step, blank_t, map_pure]
    cases st.t <;> rfl
  | «show» k g =>
    by_cases hk : k = n
    · subst hk
      simp only [stepN, if_true, step, blank_t, blank_slots_n]
      rcases ht : st.t with _ | t
      · simp
      rcases hs : st.slots k with _ | e
      · simp only [Option.map_none]
        split_ifs
        · simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp, blank, blankSl_upd_n]
          rfl
        · simp
      · simp
    · simp only [stepN, if_neg hk, step, blank_t, blank_slots_ne hk]
      rcases ht : st.t with _ | t
      · simp
      rcases hs : st.slots k with _ | e
      · split_ifs
        · simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp, blank, blankSl_upd hk]
        · simp
      · simp
  | bind k msg w1 =>
    by_cases hk : k = n
    · subst hk
      simp only [stepN, if_true, step, blank_t, blank_slots_n]
      rcases ht : st.t with _ | t
      · simp
      rcases hs : st.slots k with _ | e
      · simp
      simp only [Option.map_some]
      rcases hb : e.bound with _ | b
      · simp only [blankSlot, hb, Option.map_none, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind,
          Function.comp, if_true]
        simp only [blank, blankSl_upd_n, blankSlot]
        rfl
      · simp [blankSlot, hb]
    · simp only [stepN, if_neg hk, step, blank_t, blank_slots_ne hk]
      rcases ht : st.t with _ | t
      · simp
      rcases hs : st.slots k with _ | e
      · simp
      rcases hb : e.bound with _ | b
      · simp only [hb, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp, blank, blankSl_upd hk]
      · simp [hb]
  | answer k =>
    by_cases hk : k = n
    · subst hk
      simp only [stepN, if_true, step, blank_slots_n, map_pure]
      rcases hs : st.slots k with _ | e
      · simp
      rcases hb : e.bound with _ | b
      · simp [blankSlot, hb]
      · have hsh : ¬ st.shownTo k := fun c => hx ⟨rfl, e, b, hs, hb, c⟩
        simp [blankSlot, hb, blank_shownTo, hsh]
    · simp only [stepN, if_neg hk, step, blank_slots_ne hk, map_pure]
      rcases hs : st.slots k with _ | e
      · simp
      rcases hb : e.bound with _ | b
      · simp [hb]
      · simp only [hb, blank_shownTo]
        split_ifs
        · simp only [blank_upd hk]; rfl
        · rfl
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem coupled_of_map {α β : Type} {R : α → β → Prop} {p : PMF α} {f : α → β} (h : ∀ a ∈ p.support, R a (f a)) :
    Coupled R 1 0 p (p.map f) := by
  intro F F' _ hF
  rw [one_mul, add_zero, mean_map]
  exact mean_mono _ fun a ha => hF a (f a) (h a ha)

theorem coupled_of_left_all {α β : Type} {R : α → β → Prop} {p : PMF α} {p' : PMF β}
    (h : ∀ a ∈ p.support, ∀ b, R a b) : Coupled R 1 0 p p' := by
  intro F F' _ hF
  rw [one_mul, add_zero]
  have : ∀ b, mean p F ≤ F' b := fun b => mean_le _ fun a ha => hF a b (h a ha b)
  calc mean p F = mean p' (fun _ => mean p F) := (mean_const _ _).symm
    _ ≤ mean p' F' := mean_mono _ fun b _ => this b

/-- Slot `n` was answered. -/
def AnsweredN (n : ℕ) (st : State S) : Prop := ∃ e, st.slots n = some e ∧ e.answered = true

theorem answeredN_stays (n : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (st : State S) (h : AnsweredN n st) :
    Leaves (fun r => AnsweredN n r.2) (step S a x st) := by
  obtain ⟨e, hs, ha⟩ := h
  have keep : ∀ k (e' : Slot), (k = n → e'.answered = true) → AnsweredN n ({ st with slots := update st.slots k (some e') } : State S) := by
    intro k e' he'
    by_cases c : k = n
    · subst c; exact ⟨e', by simp, he' rfl⟩
    · exact ⟨e, by simp [update_of_ne (Ne.symm c), hs], ha⟩
  cases x with
  | hash y => exact leaves_map _ fun _ => ⟨e, hs, ha⟩
  | key r o => show Leaves _ (pure _); cases st.t <;> exact ⟨e, hs, ha⟩
  | «show» k g =>
    simp only [step]
    split
    · rename_i hk
      split_ifs
      · refine fun y => keep k _ fun c => ?_
        subst c; rw [hk] at hs; cases hs
      · exact ⟨e, hs, ha⟩
    · exact ⟨e, hs, ha⟩
  | bind k msg w1 =>
    simp only [step]
    split
    · rename_i t e0 ht hs0
      split
      · refine ShortLived.Steps.leaves_seq' _ fun salt => ShortLived.Steps.leaves_seq' _ fun mu =>
          ShortLived.Steps.leaves_seq' _ fun c => keep k _ fun c' => ?_
        subst c'; rw [hs0] at hs; cases hs; exact ha
      · exact ⟨e, hs, ha⟩
    · exact ⟨e, hs, ha⟩
  | answer k =>
    show Leaves _ (pure _)
    split
    · split
      · split_ifs
        · exact keep k _ fun _ => rfl
        · exact ⟨e, hs, ha⟩
      · exact ⟨e, hs, ha⟩
    · exact ⟨e, hs, ha⟩

theorem reuseAt_blank (n : ℕ) (st : State S) (out : Bytes × Salt × Sig) :
    reuseAt n (blank n st).slots out = reuseAt n st.slots out := by
  unfold reuseAt
  rw [blank_slots_n]
  refine propext ⟨fun ⟨e, he, ha, b, hb, hm⟩ => ?_, fun ⟨e, he, ha, b, hb, hm⟩ => ?_⟩
  · rcases hs : st.slots n with _ | e0
    · rw [hs] at he; cases he
    · rw [hs] at he; cases he
      simp only [blankSlot, Option.mem_def, Option.map_eq_some_iff] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      exact ⟨e0, rfl, ha, b0, hb0, hm⟩
  · exact ⟨blankSlot e, by rw [Option.mem_def.1 he]; rfl, ha, ⟨b.msg, 0, b.salt, [], 0⟩,
      by simp [blankSlot, Option.mem_def.1 hb], hm⟩

theorem winsE_blank (n : ℕ) (a : Rho × Mat) (out : Bytes × Salt × Sig) (st : State S) :
    winsE (reuseAt n) a out (blank n st) = winsE (reuseAt n) a out st := by
  unfold winsE
  rw [blank_t]
  cases st.t with
  | none => rfl
  | some t => simp only [reuseAt_blank]

theorem winsE_answered (n : ℕ) (a : Rho × Mat) (out : Bytes × Salt × Sig) (st : State S) (h : AnsweredN n st)
    (T : Tab fun _ : Bytes => Out) : oddsAt (winsE (reuseAt n) a out st) T = 0 := by
  refine oddsAt_zero_of_leaves ?_ T
  obtain ⟨e, hs, ha⟩ := h
  unfold winsE
  split
  · exact not_false
  · refine ShortLived.Steps.leaves_seq' _ fun ok => ?_
    rintro ⟨-, e', he', ha', -⟩
    rw [Option.mem_def.1 he'] at hs; cases hs; rw [ha] at ha'; cases ha'
end Freshet.Core.Guess

namespace Freshet.Core.Guess
open Common ShortLived ShortLived.Steps Freshet.Core.Games Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- **A win that reuses slot `n` is a win of the blanked game.** -/
theorem pr_reuse_le (n : ℕ) (𝒜 : Adversary S) : Pr (gameE S (reuseAt n) 𝒜) ≤ Pr (gameN S n true 𝒜) := by
  rw [pr_eq, pr_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => ind_le_one _)) ?_
  unfold gameE gameN
  rw [oddsAt_sample, oddsAt_sample]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, oddsAt_sample]
  refine mean_mono _ fun s _ => ?_
  rw [oddsAt_serve_eq, oddsAt_serve_eq]
  have h0 : (⟨s, none, 0, fun _ => none⟩ : State S) = blank n ⟨s, none, 0, fun _ => none⟩ := by
    simp only [blank, State.mk.injEq, true_and]; funext k; split <;> rfl
  have key := mean_lawWith_rel_until_bad_left (h := under roH (step S a)) (h' := under roH (stepN S n true a))
    (fun u v => v.1 = blank n u.1 ∧ v.2 = u.2) (fun u => AnsweredN n u.1) ?step ?stays
    (F := fun r => oddsAt (winsE (reuseAt n) a r.1 r.2.1) r.2.2)
    (F' := fun r => oddsAt (winsE (reuseAt n) a r.1 r.2.1) r.2.2)
    (fun r => mean_le_one _ fun _ => ind_le_one _)
    (fun out u v h => by rw [h.1, h.2, winsE_blank]) (𝒜 a)
    (s := (⟨s, none, 0, fun _ => none⟩, fun _ => none)) (t := (⟨s, none, 0, fun _ => none⟩, fun _ => none))
    (.inl ⟨h0, rfl⟩)
  · refine le_trans (le_of_eq (mean_congr _ fun r _ => ?_)) key
    by_cases hb : AnsweredN n r.2.1
    · rw [ind_neg (not_not.2 hb), mul_zero, winsE_answered n a r.1 r.2.1 hb]
    · rw [ind_pos hb, mul_one]
  case step =>
    intro x u v hr hnb
    obtain ⟨st, T⟩ := u
    obtain ⟨st', T'⟩ := v
    obtain ⟨h1, h2⟩ := hr
    dsimp only at h1 h2 hnb
    rw [h1, h2]
    by_cases hx : AnsN n x st
    · obtain ⟨rfl, e, b, hs, hb, hsh⟩ := hx
      refine coupled_of_left_all fun r hr b' => .inr ?_
      unfold under at hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      simp only [step, hs, hb, if_pos hsh, lawWith_pure, PMF.mem_support_pure_iff] at hr0
      subst hr0
      exact ⟨{ e with answered := true }, by simp [hb], rfl⟩
    · have e1 : under roH (stepN S n true a) x (blank n st, T) =
          (under roH (step S a) x (st, T)).map fun r => (r.1, blank n r.2.1, r.2.2) := by
        unfold under
        rw [stepN_blank n a x st hx, lawWith_map, PMF.map_comp, PMF.map_comp]
        rfl
      rw [e1]
      exact coupled_of_map fun r _ => .inl ⟨rfl, rfl, rfl⟩
  case stays =>
    intro x u hb r hr
    unfold under at hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    exact lawWith_leaves (answeredN_stays n a x u.1 hb) u.2 r0 hr0
end Freshet.Core.Guess
