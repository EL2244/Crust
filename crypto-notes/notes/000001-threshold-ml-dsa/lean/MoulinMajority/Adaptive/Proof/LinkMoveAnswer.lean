import MoulinMajority.Adaptive.Proof.LinkMoveSettle
/-! # A move at the runs of honest parties -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l : List KeyState} {β : Type}

theorem covers_pure {r : β} (J : Joined g w s ds p γ l) (N : Noted w s ds p q γ n) :
    Covers g w ds p q (PMF.pure (r, s)) (PMF.pure (((r, s.less γ l), n), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J N

theorem answers (ah : Aheads) : Answers := by
  intro G g w s ds p q γ n l x hG W J N
  cases x with
  | ora z => exact covers_pure J N
  | look =>
    have : State.answer Sim.freeHooks .look (s.less γ l) = (fun r => (r.1, s.less γ l)) <$> State.answer Sim.freeHooks .look s := by
      simp only [State.answer, State.less, map_pure, List.map_map]; rfl
    rw [this]; exact covers_pure J N
  | next c r o =>
    rw [answer_next, answer_next]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J N
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ _ (fixed g (match a.take s.tags _ r o with | none => _ | some (.inl x) => _ | some (.inr P) => _))
        (onBox G g ((match a.take s.tags _ r o with | none => _ | some (.inl x) => _ | some (.inr P) => _ : Sims G _) n) l)
      have put : (s.less γ l).put c ((a.less γ).took r) = (s.put c (a.took r)).less γ l := less_put c (a.took r)
      have kept := keeps_set (a' := a.took r) ha rfl rfl
      rcases ht : a.take s.tags (fun _ => False) r o with _ | x | P
      · exact covers_pure J N
      · dsimp only; rw [put]; exact covers_pure (J.put ha rfl rfl) (N.grow kept)
      · dsimp only; rw [put]
        have hm := List.mem_of_getElem? ha
        obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
        rcases (truth G g s _ hG W.tidy a hm C hC).1 r o P ht with rfl | ⟨rfl, re⟩
        · exact covers_pure (J.put ha rfl rfl) (N.grow kept)
        · obtain ⟨γ', n', l', e, J', N'⟩ := settle_link ah hG W J N hC' (put_get ha (a.took r)) hn re en rfl rfl kept
            fun _ => ⟨a, hm, rfl, hn, r, rfl⟩
          rw [fixed_settle g _ _ _ (put_get ha _)]
          exact e ▸ covers_pure J' N'
  | sign c ts msg =>
    rw [answer_wave, answer_wave]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J N
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g ((match a.result with | some (some pool) => _ | _ => _ : Sims G _) n) l)
      rcases hk : a.result with _ | _ | pool
      · exact covers_pure J N
      · exact covers_pure J N
      · show Covers _ _ _ _ _ (fixed g (if s.Opens a pool ts then _ else _)) (onBox G g ((if s.Opens a pool ts then _ else _ : Sims G _) n) l)
        split_ifs with ho
        · have hm := List.mem_of_getElem? ha
          obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
          obtain ⟨e, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hk ho.1 ho.2.1 ho.2.2.1
          obtain ⟨γ', n', l', e', J', N'⟩ := settle_link ah hG W J N hC' (waved_get s c a pool ts msg) hn re en rfl rfl
            (fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl b hb; ⟨b', List.mem_append_left _ h1, h2⟩)
            fun h => absurd h (by show ¬ 4 ≤ C.at ⟨_, _⟩; omega)
          have wv : (s.less γ l).waved c (a.less γ) pool ts msg = (s.waved c a pool ts msg).less γ l := by
            simp only [State.waved, State.less, List.map_append, List.map_set]; rfl
          show Covers _ _ _ _ _ (fixed g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _))
            (onBox G g (State.settle Sim.freeHooks _ (_ <$> signing a.transcript.task a.party pool ts msg) _ n) l)
          rw [e, wv, less_runs, List.length_map, fixed_settle g _ _ _ (waved_get ..)]
          exact e' ▸ covers_pure J' N'
        · exact covers_pure J N
theorem tags_answer (wide : Bool → X Vals) (x : OnlineMove G) (s : State G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, s.tags ⊆ r.2.tags := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.tags = s.tags) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, s.tags ⊆ r.2.tags := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rewrite [hr, h]; exact fun _ h => h
  have goes {c a p} {s' : State G} (h : s'.tags = s.tags) (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, s.tags ⊆ r.2.tags := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h ▸ tags_ends p
  cases x with
  | ora z => exact same rfl
  | look => exact same rfl
  | next c r p =>
    rw [answer_next]; split
    · exact same rfl
    · rename_i a ha; split
      exacts [same rfl, same rfl, goes rfl (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same rfl
    · split
      · split_ifs
        exacts [goes rfl (waved_get ..), same rfl]
      · exact same rfl
end MoulinMajority.Adaptive.Link
