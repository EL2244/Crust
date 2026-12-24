import MoulinMajority.Adaptive.Proof.LinkWorld
/-! # The relation under the moves after the commit point -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} (g : Oracles) (w : World G) (ds : List (Due G)) (q : Passed' G)

/-- The buffers hold the same entries, each run comes from a released entry, and the shadows agree. -/
structure Buffered (h h' : Held G) : Prop where
  waits : List.Forall₂ (Waits w ds q) h.buf h'.buf
  used : h'.used = h.used
  apart : h.buf.Pairwise fun e e' => e.party = e'.party → e.runNo ≠ e'.runNo
  came : ∀ b ∈ h.s.runs, ∃ i ∈ h.used, ∃ e ∈ h.buf[i]?, e.party = b.party ∧ e.runNo = b.own.1
  ghosts : h'.ghosts.map bare = h.ghosts.map bare ∧ ∀ a ∈ h.ghosts, Ghost g h.s (w.crowds ds) a
  lost : h'.lost = false
def Tied (h : Held G) (z : Held G × Notes G × List KeyState) : Prop := ∃ p γ, Well w g h.s ds ∧ Joined g w h.s ds p γ z.2.2 ∧
  Noted w h.s ds p q γ z.2.1 ∧ z.1.s = h.s.less γ z.2.2 ∧ Buffered g w ds q h z.1
/-- The step y on the simulator's side keeps up with the step x of the game. -/
def Carries {β : Type} (x : PMF (β × Held G)) (y : PMF (((β × Held G) × Notes G) × List KeyState)) : Prop :=
  ∀ (F : β × Held G → ℝ≥0∞) (F' : ((β × Held G) × Notes G) × List KeyState → ℝ≥0∞),
    (∀ r h h' n l, Tied g w ds q h (h', n, l) → F (r, h) ≤ F' (((r, h'), n), l)) → avg x F ≤ avg y F'

variable {g w ds q} {h h' : Held G} {n : Notes G} {l : List KeyState} {α β : Type}
theorem box_sims_map (f : α → β) (x : Sims G α) : onBox G g ((f <$> x) n) l = (onBox G g (x n) l).map fun r => ((f r.1.1, r.1.2), r.2) :=
  (congrArg (onBox G g · l) (StateT.run_map f x n)).trans (onBox_map ..)
theorem carries_pure (T : Tied g w ds q h (h', n, l)) (r : β) :
    Carries g w ds q (fixed g (pure (r, h))) (onBox G g ((pure (r, h') : Sims G _) n) l) := fun _ _ H =>
  (Up.mean_pure ..).trans_le ((H _ _ _ _ _ T).trans_eq (Up.mean_pure ..).symm)
omit [Bad] in
theorem forall₂_get {α β : Type} {R : α → β → Prop} {x : List α} {y : List β} (h : List.Forall₂ R x y) (i : ℕ) :
    x[i]? = none ∧ y[i]? = none ∨ ∃ a b, x[i]? = some a ∧ y[i]? = some b ∧ R a b := by
  by_cases c : i < x.length
  · exact .inr ⟨_, _, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (h.length_eq ▸ c), h.get c _⟩
  · exact .inl ⟨List.getElem?_eq_none (not_lt.1 c), List.getElem?_eq_none (h.length_eq ▸ not_lt.1 c)⟩
theorem Ghost.tags {s s' : State G} {cs : List (Crowd G)} {b : OnlineRun G} (h : Ghost g s cs b) (m : s.tags ⊆ s'.tags) : Ghost g s' cs b :=
  List.append_nil cs ▸ h.wider m

variable (hG : G.Ok) (T : Tied g w ds q h (h', n, l))
include hG T
theorem carries_plain (answers : Answers) (stays : Stays) (x : OnlineMove G) :
    Carries g w ds q (fixed g ((fun y => (y.1, { h with s := y.2 })) <$> State.answer (plainHooks midWide) x h.s))
      (onBox G g (((fun y => (y.1, { h' with s := y.2 })) <$> State.answer Sim.freeHooks x h'.s) n) l) := by
  obtain ⟨p, γ, W, J, N, e, B⟩ := T
  intro F F' H
  rw [fixed_map, box_sims_map, Up.mean_map, Up.mean_map, show h'.s = _ from e]
  refine answers G g w h.s ds p q γ n l x hG W J N _ _ fun r s γ' n' l' m J' N' => H _ _ _ _ _ ⟨p, γ',
    ((kept_holds G g hG).2 w _ ds W).2.2.2 x _ _ m, J', N', rfl, B.waits, B.used, B.apart, fun b hb => ?_,
    ⟨B.ghosts.1, fun a ha => (B.ghosts.2 a ha).tags ((stays G g w _ ds _ hG W).1 x _ m)⟩, B.lost⟩
  obtain ⟨a, ha, e1, e2⟩ := (Up.answer_tidy hG W.tidy _ x _ m).2 b hb
  exact e1 ▸ e2 ▸ B.came a ha
theorem carries_release (releases : Releases) (stays : Stays) {i : ℕ} (hi : i ∉ h.used) {e e' : Entry G} (he : h.buf[i]? = some e)
    (wt : Waits w ds q e e') (r : Broadcast G) :
    Carries g w ds q (fixed g (do
        let y ← State.enter (plainHooks midWide) (← (pure (e.rehead r) : X _)) h.s; pure (y.1, { h with s := y.2, used := i :: h.used })))
      (onBox G g ((do let y ← State.enter Sim.freeHooks (← Sim.addLate (e'.rehead r)) h'.s
                      pure (y.1, { h' with s := y.2, used := i :: h'.used }) : Sims G _) n) l) := by
  obtain ⟨p, γ, W, J, N, e₀, B⟩ := T
  have fresh : ∀ b ∈ h.s.runs, b.party = e.party → b.own.1 ≠ e.runNo := fun b hb e1 e2 => by
    obtain ⟨i', hi', x, hx, e3, e4⟩ := B.came b hb
    have ne : i' ≠ i := fun c => hi (c ▸ hi')
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 he
    rcases lt_or_gt_of_ne ne with c | c
    · exact List.pairwise_iff_getElem.1 B.apart _ _ l1 l2 c (e3.trans e1) (e4.trans e2)
    · exact List.pairwise_iff_getElem.1 B.apart _ _ l2 l1 c (e3.trans e1).symm (e4.trans e2).symm
  intro F F' H
  rw [pure_bind, bind_pure_comp, fixed_map, ← LawfulMonad.bind_assoc, bind_pure_comp, box_sims_map, Up.mean_map, Up.mean_map, show h'.s = _ from e₀]
  refine releases G g w h.s ds p q γ n l e e' r hG W J N wt fresh _ _ fun y s γ' n' l' m J' N' => ?_
  obtain ⟨W', tg, am⟩ := (stays G g w _ ds _ hG W).2 q e e' r wt fresh _ m
  refine H _ _ _ _ _ ⟨p, γ', W', J', N', rfl, B.waits, congrArg (i :: ·) B.used, B.apart, fun b hb => ?_,
    ⟨B.ghosts.1, fun a ha => (B.ghosts.2 a ha).tags tg⟩, B.lost⟩
  rcases am b hb with ⟨a, ha, e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨i', hi', r⟩ := B.came a ha
    exact ⟨i', List.mem_cons_of_mem _ hi', e1 ▸ e2 ▸ r⟩
  · exact ⟨i, List.mem_cons_self, e, he, e1.symm, e2.symm⟩
omit hG T in
theorem carries_shadow {p γ} (W : Well w g h.s ds) (e : h'.s = h.s.less γ l) (B : Buffered g w ds q h h') {x x'}
    (S : Shadowed g w h.s ds p q n l x x') {put put' : List (OnlineRun G) → List (OnlineRun G)}
    (same : ∀ u u', u'.map bare = u.map bare → (put' u').map bare = (put u).map bare) (mem : ∀ u, ∀ a ∈ put u, a ∈ h.ghosts ∨ a ∈ u) :
    Carries g w ds q (fixed g (h.shadow x put)) (onBox G g (h'.shadow x' put' n) l) := by
  obtain ⟨r, r', γ', n', l', u, u', e1, e2, e3, e4, e5, gh, bk, J, N⟩ := S
  intro F F' H
  have len : h'.s.runs.length = (h.s.runs.map (·.less γ')).length := by rw [e, less_runs, List.length_map, List.length_map]
  rw [Held.shadow, Held.shadow, fixed_map, box_sims_map, e1, e2, PMF.pure_map, PMF.pure_map, Up.mean_pure, Up.mean_pure, e3, e4, len,
    List.take_left, List.drop_left, List.take_left, List.drop_left]
  refine H _ _ _ _ _ ⟨p, γ', W, J, N, ?_, B.waits, B.used, B.apart, B.came,
    ⟨same _ _ e5, fun a ha => (mem u a ha).elim (B.ghosts.2 a) (gh a)⟩, B.lost⟩
  show ({ h'.s with runs := _ } : State G) = _
  rw [e]; simp only [State.less, bk]; rfl
omit hG in
theorem carries_ghost (i : ℕ) {f : OnlineRun G → X (Response G × Held G)} {f' : OnlineRun G → Sims G (Response G × Held G)}
    (go : ∀ a a', h.ghosts[i]? = some a → bare a' = bare a → Carries g w ds q (fixed g (f a)) (onBox G g (f' a' n) l)) :
    Carries g w ds q (fixed g (h.ghosts[i]?.elim (pure (.quiet, h)) f)) (onBox G g (h'.ghosts[i]?.elim (pure (.quiet, h')) f' n) l) := by
  have B := (T.choose_spec.choose_spec.2.2.2.2).ghosts.1
  have := congrArg (·[i]?) B
  simp only [List.getElem?_map] at this
  rcases ha : h.ghosts[i]? with _ | a <;> rcases ha' : h'.ghosts[i]? with _ | a' <;> rw [ha, ha'] at this
  · exact carries_pure T _
  · cases this
  · cases this
  · exact go a a' ha (Option.some.inj this)
omit hG T [Bad] in
theorem head_bare {u u' : List (OnlineRun G)} {a a' : OnlineRun G} (h : u'.map bare = u.map bare) (e : bare a' = bare a) :
    bare (u'.headD a') = bare (u.headD a) := by
  cases u <;> cases u'
  · exact e
  · cases h
  · cases h
  · exact (List.cons.inj h).1
omit hG T [Bad] in
theorem mem_put {x u : List (OnlineRun G)} {i : ℕ} {a b : OnlineRun G} (ha : x[i]? = some a) (h : b ∈ x.set i (u.headD a)) : b ∈ x ∨ b ∈ u := by
  rcases List.mem_or_eq_of_mem_set h with h | rfl
  · exact .inl h
  · cases u
    exacts [.inl (List.mem_of_getElem? ha), .inr List.mem_cons_self]

theorem carries_answer (answers : Answers) (releases : Releases) (stays : Stays) (shadows : Shadows) (x : OnlineMove G) :
    Carries g w ds q (fixed g (Held.answer (plainHooks midWide) pure x h)) (onBox G g (Held.answer Sim.freeHooks Sim.addLate x h' n) l) := by
  obtain ⟨p, γ, W, J, N, e, B⟩ := id T
  dsimp only at J N e B
  obtain ⟨new, old⟩ := shadows G g w h.s ds p q γ n l hG W J N
  cases x with
  | ora z => exact carries_plain hG T answers stays _
  | look => exact carries_plain hG T answers stays _
  | next c r o =>
    simp only [Held.answer]
    split_ifs with c0 c1 c2 c3 c4 c5
    · exact carries_plain hG T answers stays _
    · exact carries_pure T _
    · exact absurd (B.used ▸ c2) c3
    · exact absurd (B.used ▸ c4) c2
    · rcases forall₂_get B.waits (c / 4) with ⟨e1, e2⟩ | ⟨x, x', e1, e2, wt⟩ <;> rw [e1, e2]
      · exact carries_pure T _
      · exact carries_release hG T releases stays c2 e1 wt r
    · rcases forall₂_get B.waits (c / 4).unpair.1 with ⟨e1, e2⟩ | ⟨x, x', e1, e2, wt⟩ <;> rw [e1, e2]
      · exact carries_pure T _
      · have et : x'.transcript = x.transcript := by obtain ⟨_, _, _, _, _, _, -, -, -, rfl, rfl, -⟩ := wt; rfl
        simp only [Option.elim, et]
        cases hj : ((x.transcript.task.parties ∪ x.transcript.task.receivers) ∩ G.corrupt).toList.find? (·.val = (c / 4).unpair.2) with
        | none => exact carries_pure T _
        | some j =>
          refine carries_shadow W e B (e ▸ new x x' r j wt (mem_toList.1 (List.mem_of_find?_eq_some hj)))
            (fun u u' hu => by rw [List.map_append, List.map_append, hu, B.ghosts.1]) fun u a ha => List.mem_append.1 ha
    · refine carries_ghost T _ fun a a' ha ea => carries_shadow W e B
        (e ▸ (old a a' ea (B.ghosts.2 a (List.mem_of_getElem? ha))).1 r o)
        (fun u u' hu => by rw [List.map_set, List.map_set, head_bare hu ea, B.ghosts.1]) fun u b hb => mem_put ha hb
  | sign c ts msg =>
    simp only [Held.answer]
    split_ifs with c0
    · exact carries_plain hG T answers stays _
    · refine carries_ghost T _ fun a a' ha ea => carries_shadow W e B
        (e ▸ (old a a' ea (B.ghosts.2 a (List.mem_of_getElem? ha))).2 ts msg)
        (fun u u' hu => by
          rw [List.map_append, List.map_append, List.map_set, List.map_set, head_bare hu ea, B.ghosts.1, List.map_tail, List.map_tail, hu])
        fun u b hb => (List.mem_append.1 hb).elim (mem_put ha) fun hb => .inr (List.mem_of_mem_tail hb)
end MoulinMajority.Adaptive.Link
