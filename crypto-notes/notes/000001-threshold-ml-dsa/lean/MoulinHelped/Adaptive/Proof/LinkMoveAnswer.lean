import MoulinHelped.Adaptive.Proof.LinkMoveSettle
import MoulinHelped.Adaptive.Proof.LinkStrip
/-! # A move at the runs of honest parties -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l : List KeyState} {β : Type}

theorem covers_pure [Side] {r : β} (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l) :
    Covers g w ds p q (PMF.pure (r, s)) (PMF.pure (((r, s.down γ l), n), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J N
theorem covers_put [Side] (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l) {c : ℕ} {a : OnlineRun G} (h : s.runs[c]? = some a) (r : Broadcast G)
    {x : β} : Covers g w ds p q (PMF.pure (x, s.put c (a.took r))) (PMF.pure (((x, (s.put c (a.took r)).down γ l), n), l)) :=
  covers_pure (J.grow (later_took h r) fun _ _ _ _ h _ => .inl h) (N.later (later_took h r) rfl)

theorem answers (ah : Aheads) : Answers := by
  intro _ G g w s ds p q γ n l x hG W J N long still
  cases x with
  | ora z => exact covers_pure J N
  | fastSign => exact absurd (.inl rfl) long
  | fastNext => exact absurd (.inr rfl) long
  | peek c r =>
    rw [fixed_peek, free_peek, peeked_eq (s := s) (s' := s.down γ l) (by rw [less_runs, List.getElem?_map, Option.isSome_map]) rfl]
    exact covers_pure J N
  | look =>
    have : State.answer Sim.freeHooks .look (s.down γ l) = (fun r => (r.1, s.down γ l)) <$> State.answer Sim.freeHooks .look s := by
      simp only [State.answer, State.down, map_pure, List.map_map]; rfl
    rw [this]; exact covers_pure J N
  | next c r o =>
    rw [answer_next, answer_next]
    cases ha : s.runs[c]? with
    | none => rw [less_runs, List.getElem?_map, ha]; exact covers_pure J N
    | some a =>
      rw [less_get ha]
      show Covers _ _ _ _ _ (fixed g (match a.take s.tags _ r o with | none => _ | some (.inl x) => _ | some (.inr P) => _))
        (onBox G g ((match a.take s.tags _ r o with | none => _ | some (.inl x) => _ | some (.inr P) => _ : Sims G _) n) l)
      have put : (s.down γ l).put c ((a.less γ).took r) = (s.put c (a.took r)).down γ l := less_put c (a.took r)
      rcases ht : a.take s.tags (fun _ => False) r o with _ | x | P
      · exact covers_pure J N
      · dsimp only; rw [put]; exact covers_put J N ha r
      · dsimp only; rw [put]
        have hm := List.mem_of_getElem? ha
        obtain ⟨C, hC, hC', hn, en⟩ := W.crowd hm
        rcases (truth G g s _ hG W.tidy a hm C hC).1 r o P ht with rfl | ⟨rfl, re⟩
        · exact covers_put J N ha r
        · have F := W.tidy.fine hC' hm hn
          have waits : a.wait ≠ none := fun e => by simp [Run.take, e] at ht
          have nx : C.at (a.took r).transcript = C.at a.transcript + 1 := F.under.1.at_cons r
          obtain ⟨γ', n', l', e, J', N'⟩ := settle_link ah hG W J N hC' (put_get ha (a.took r)) hn re en rfl rfl (later_took ha r)
            (fun _ => ⟨a, hm, rfl, hn, r, rfl⟩) (timed_of hG W hC' J re fun hand four => still c r o a C rfl ⟨⟨ha, hC⟩, ht, re, hand, four⟩)
            (fun ⟨p, hp⟩ => waits (F.kept p hp).2.2.1) fun h => own_early (a := a) W hC' hm hn (by omega)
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
          obtain ⟨-, -, -, S, key, K, hb, -⟩ := (W.tidy.fine hC' hm hn).kept pool hk
          obtain ⟨γ', n', l', e', J', N'⟩ := settle_link ah hG W J N hC' (waved_get s c a pool ts msg) hn re en rfl rfl
            ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
              ⟨b', List.mem_append_left _ h1, h2⟩, fun _ m => m, fun _ m => m, fun _ _ m => m, rfl⟩
            (fun h => absurd h (by show ¬ 4 ≤ C.at ⟨_, _⟩; omega)) (fun hand => by rw [hb] at hand; cases hand) nofun
            fun h => absurd h (by show ¬ C.at ⟨_, _⟩ < 3; omega)
          have wv : (s.down γ l).waved c (a.less γ) pool ts msg = (s.waved c a pool ts msg).down γ l := by
            simp only [State.waved, State.down, List.map_append, List.map_set]; rfl
          show Covers _ _ _ _ _ (fixed g (State.settle _ _ (_ <$> signing a.transcript.task a.party pool ts msg) _))
            (onBox G g (State.settle Sim.freeHooks _ (_ <$> signing a.transcript.task a.party pool ts msg) _ n) l)
          rw [e, wv, less_runs, List.length_map, fixed_settle g _ _ _ (waved_get ..)]
          exact e' ▸ covers_pure J' N'
        · exact covers_pure J N
theorem tags_briefly {c a P y} (h : s.Briefly g c a P y) : y.2.tags = s.tags := by
  have t : (s.called g a P).tags = s.tags := (foldl_did_tags _ _).1
  unfold State.Briefly at h
  split at h
  · obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    exact t
  · exact h ▸ t
theorem tags_answer (wide : Bool → X Vals) {pad : Pad G} (fits : Pad.Fits g pad) (x : OnlineMove G) (s : State G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, s.tags ⊆ r.2.tags := by
  have same {β : Type} {y : β} {s' : State G} (h : s'.tags = s.tags) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, s.tags ⊆ r.2.tags := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rewrite [hr, h]; exact fun _ h => h
  have goes {c a p} {s' : State G} (h : s'.tags = s.tags) (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c p s')).support, s.tags ⊆ r.2.tags := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h ▸ tags_ends p
  cases x with
  | ora z => exact same rfl
  | look => exact same rfl
  | peek c r => rw [fixed_peek]; exact same rfl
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
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same rfl
    · split
      · split_ifs
        exacts [fun r hr _ h => tags_briefly (briefly_of g wide fits (briefed_get ..) x _ r hr) ▸ h, same rfl]
      · exact same rfl
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _; exact fun y hy _ h => tags_briefly (briefly_of g wide fits (onward_get ha r) x _ y hy) ▸ h
    · exact same rfl
end MoulinHelped.Adaptive.Link
