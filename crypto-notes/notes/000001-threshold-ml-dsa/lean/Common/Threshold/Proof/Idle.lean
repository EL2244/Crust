import Common.Threshold.Statement.Idle
import Common.Threshold.Proof.Serve
/-! # Proofs that schemes that do nothing reach nothing -/
noncomputable section
namespace Common.Threshold.Witness.Idle
open Classical Finset Function Common

section Gen
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem lv_law {P : α → Prop} (h : (x : Q) → σ → PMF (R x × σ)) :
    ∀ (p : Prog Q R α) s, Leaves P p → ∀ r ∈ (lawWith h p s).support, P r.1
  | .ret _, _, x, r, hr => by simp [lawWith] at hr; rw [hr]; exact x
  | .draw _ k, s, x, r, hr => by
    simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, _, hb⟩ := hr; exact lv_law h (k b) s (x b) r hb
  | .ask _ k, s, x, r, hr => by
    simp only [lawWith, PMF.mem_support_bind_iff] at hr; obtain ⟨b, _, hb⟩ := hr; exact lv_law h (k b.1) b.2 (x b.1) r hb
/-- A program none of whose results is true has chance 0 in every environment. -/
theorem pr_zero (E : Env Q R) (p : Prog Q R Prop) (h : Leaves (fun v => ¬ v) p) : E.Pr p = 0 := by
  have : E.law p True = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro hx
    simp only [Env.law, PMF.mem_support_bind_iff, PMF.support_map] at hx
    obtain ⟨s, _, r, hr, e⟩ := hx
    exact lv_law _ p s h r hr (e ▸ trivial)
  simp [Env.Pr, this]
theorem lv_serve {P : α → Prop} (I : σ → Prop) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) :
    ∀ (p : Prog Q R α) s, Leaves P p → I s → Leaves (fun r => P r.1 ∧ I r.2) (p.serve h s)
  | .ret _, _, x, y => ⟨x, y⟩
  | .draw _ k, s, x, y => fun b => lv_serve I h hh (k b) s (x b) y
  | .ask z k, s, x, y => leaves_bind _ _ (leaves_mono _ (hh z s y) fun r hr => lv_serve I h hh (k r.1) r.2 (x r.1) hr)
end Gen

variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)
/-- Every logged step has notes that meet `N`. -/
def NotesMeet (N : List (Note τ) → Prop) (g : Config S) : Prop := ∀ i r x o n, Event.step i r x o n ∈ g.log.events → N n
theorem notesMeet_answer (N : List (Note τ) → Prop) (hS : ∀ i run x c s, Leaves (fun r => N r.1.2) (S.step i run x c s))
    (x : Move S) (g : Config S) (hg : NotesMeet N g) : Leaves (fun r => NotesMeet N r.2) (M.answer x g) := by
  cases x with
  | oracle x => exact fun v => hg
  | step i run x =>
    simp only [Model.answer]
    split_ifs
    · intro c
      show Leaves _ ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared >>= _)
      refine leaves_bind _ _ (leaves_mono _ (lv_serve (fun _ => True) _ (fun _ _ _ => leaves_all _ fun _ => trivial) _ _ (hS i run x c _) trivial) ?_)
      rintro ⟨⟨y, s⟩, z⟩ ⟨hy, _⟩ j r x' o n hm
      rcases List.mem_cons.mp hm with e | e
      · cases e; exact hy
      · exact hg _ _ _ _ _ e
    · exact hg
  | corrupt i =>
    simp only [Model.answer]
    split_ifs
    · intro j r x' o n hm
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact hg _ _ _ _ _ e
    · exact hg
  | ideal c x =>
    simp only [Model.answer]
    split_ifs
    · show Leaves _ (S.ideal g.log.Corrupt c x g.shared >>= _)
      exact leaves_bind _ _ (leaves_all _ fun _ => hg)
    · exact hg
/-- If every step's notes meet `N` and no log whose notes meet `N` wins, the goal has chance 0. -/
theorem adv_zero {α : Type} (N : List (Note τ) → Prop) (hS : ∀ i run x c s, Leaves (fun r => N r.1.2) (S.step i run x c s))
    (win : Goal S α) (hw : ∀ a g, NotesMeet N g → Leaves (fun v => ¬ v) (win a g)) (E : Env O RO) (C : Finset τ.Id)
    (A : Adversary S α) : M.adv E C win A = 0 := by
  apply pr_zero
  refine leaves_bind _ _ (leaves_mono _ ?_ fun r hr => hw r.1 r.2 hr)
  refine leaves_bind _ _ (leaves_all _ fun r => ?_)
  refine leaves_mono _ (lv_serve (NotesMeet N) _ (notesMeet_answer M N hS) _ _ (leaves_all _ fun _ => trivial) ?_) fun _ h => h.2
  intro i r x o n hm
  simp at hm

theorem leaves_mapM_loop_false {γ : Type} (f : γ → Prog O RO Prop) :
    ∀ (l : List γ) (acc : List Prop), (∀ x ∈ l, f x = pure False) → (∀ v ∈ acc, ¬ v) →
      Leaves (fun ok : List Prop => ∀ v ∈ ok, ¬ v) (List.mapM.loop f l acc)
  | [], acc, _, hacc => by
    show Leaves _ (pure acc.reverse)
    intro v hv; exact hacc v (List.mem_reverse.mp hv)
  | x :: l, acc, h, hacc => by
    show Leaves _ (f x >>= fun a => List.mapM.loop f l (a :: acc))
    rw [h x List.mem_cons_self, Pg.pure_eq, Pg.ret_bind]
    refine leaves_mapM_loop_false f l _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) fun v hv => ?_
    rcases List.mem_cons.mp hv with rfl | hv
    · exact id
    · exact hacc v hv
theorem leaves_mapM_false {γ : Type} (f : γ → Prog O RO Prop) (l : List γ) (h : ∀ x ∈ l, f x = pure False) :
    Leaves (fun ok : List Prop => ∀ v ∈ ok, ¬ v) (l.mapM f) :=
  leaves_mapM_loop_false f l [] h fun _ hv => by simp at hv

theorem notes_mem {g : Config S} {i : τ.Id} {run : ℕ} {y : Note τ} (h : y ∈ g.log.notes i run) :
    ∃ x o n, Event.step i run x o n ∈ g.log.events ∧ y ∈ n := by
  simp only [Log.notes, List.mem_flatMap] at h
  obtain ⟨e, he, hy⟩ := h
  cases e with
  | step j r x o n =>
    simp only at hy
    split_ifs at hy with hj
    · obtain ⟨rfl, rfl⟩ := hj; exact ⟨x, o, n, he, hy⟩
    · simp at hy
  | corrupt _ => simp at hy

/-- A log with no note of a signature delivers none. -/
theorem not_delivered (a : Session τ × Request τ) (g : Config S) (hg : NotesMeet (fun n => ∀ y, Note.signature y ∉ n) g) :
    Leaves (fun v => ¬ v) (M.delivered a g) := by
  refine leaves_bind _ _ ?_
  show Leaves _ (List.mapM _ _ >>= fun ok => pure (∃ v ∈ ok, v))
  refine leaves_bind _ _ (leaves_mono _ (leaves_mapM_false _ _ fun y hy => ?_) fun ok hok => ?_)
  · cases y with
    | signature s => obtain ⟨x, o, n, he, hn⟩ := notes_mem hy; exact absurd hn (hg _ _ _ _ _ he s)
    | _ => rfl
  · show ¬ (_ ∧ ∃ v ∈ ok, v); rintro ⟨-, v, hv, hv'⟩; exact hok v hv hv'

/-- Machine `j` is corrupt, and no step has noted anything. -/
def Mute (j : τ.Id) (g : Config (wary S)) : Prop := g.log.Corrupt j ∧ NotesMeet (fun n => n = []) g
theorem mute_answer (M : Model (wary S)) (j : τ.Id) (x : Move (wary S)) (g : Config (wary S)) (hg : Mute j g) :
    Leaves (fun r => Mute j r.2) (M.answer x g) := by
  cases x with
  | oracle x => exact fun v => hg
  | step i run x =>
    simp only [Model.answer]
    split_ifs
    · intro c
      show Leaves _ (((wary S).step i run x c (g.state i)).serve ((wary S).link g.log.Corrupt i) g.shared >>= _)
      have e : ((wary S).step i run x c (g.state i)).serve ((wary S).link g.log.Corrupt i) g.shared =
          .ret (((none, []), g.state i), g.shared) := by
        have hv : ∃ i, g.log.Corrupt i := ⟨j, hg.1⟩
        show Prog.serve _ (if (∃ i, g.log.Corrupt i) then _ else _) _ = _
        erw [if_pos hv]; rfl
      rw [e]
      refine ⟨List.mem_cons_of_mem _ hg.1, fun k r x' o n hm => ?_⟩
      rcases List.mem_cons.mp hm with e | e
      · cases e; rfl
      · exact hg.2 _ _ _ _ _ e
    · exact hg
  | corrupt i =>
    simp only [Model.answer]
    split_ifs
    · refine ⟨List.mem_cons_of_mem _ hg.1, fun k r x' o n hm => ?_⟩
      rcases List.mem_cons.mp hm with e | e
      · cases e
      · exact hg.2 _ _ _ _ _ e
    · exact hg
  | ideal c x =>
    simp only [Model.answer]
    split_ifs
    · show Leaves _ ((wary S).ideal g.log.Corrupt c x g.shared >>= _)
      exact leaves_bind _ _ (leaves_all _ fun _ => hg)
    · exact hg

theorem idle_reaches_nothing : IdleReachesNothing := by
  intro τ O RO S E C ε hε
  refine ⟨fun hS M A h => ?_, fun hg hS M A h => ?_, fun ⟨j, hj⟩ M A h => ?_⟩
  · rw [Model.Reaches, adv_zero M (fun n => ∀ y, Note.signature y ∉ n) hS _ (not_delivered M) E C A] at h
    linarith
  · rw [Model.Reaches, adv_zero M (fun n => ∀ k, Note.key k ∉ n) hS _ (fun a g hG => ?_) E C A] at h
    · linarith
    refine leaves_bind _ _ (leaves_all _ fun v => ?_)
    rintro ⟨⟨-, -, -, -, ⟨hb | ⟨c, -, i, -, run, aux, -, x, o, n, h1, h2⟩, -⟩, -⟩, -⟩
    · exact hg _ _ hb
    · exact hG _ _ _ _ _ h1 _ h2
  · have : M.adv E C M.delivered A = 0 := by
      apply pr_zero
      refine leaves_bind _ _ (leaves_mono (P := fun r => Mute j r.2) _ ?_ fun r hr =>
        not_delivered M r.1 r.2 fun i run x o n hm y hy => by rw [hr.2 i run x o n hm] at hy; cases hy)
      refine leaves_bind _ _ (leaves_all _ fun r => ?_)
      refine leaves_mono _ (lv_serve (Mute j) _ (mute_answer M j) _ _ (leaves_all _ fun _ => trivial) ⟨?_, ?_⟩) fun _ h => h.2
      · exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩
      · intro i r x o n hm; simp at hm
    rw [Model.Reaches, this] at h
    linarith

theorem blame_of_corrupt_is_fair : BlameOfCorruptIsFair := by
  intro τ O RO S M J g i p r e hi
  exact ⟨fun ⟨_, _, _, hc, _⟩ => hc.2 ⟨i, rfl, hi⟩,
    leaves_bind _ _ (leaves_all _ fun _ ⟨_, _, hc⟩ => hc.2 ⟨i, rfl, hi⟩)⟩
end Common.Threshold.Witness.Idle
