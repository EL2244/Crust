import MoulinHelped.Adaptive.Proof.LinkBox
import MoulinHelped.Adaptive.Proof.LinkSays
/-! # A run of an honest party goes on, in the game and at the simulator with notes -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p q : Passed' G} {γ γ' : Gap G} {n : Notes G}
  {l l' : List KeyState} {C : Crowd G} {a : OnlineRun G} {c : ℕ}

theorem tags_ends (P : PostCommit G (Option ReadyBatch)) : s.tags ⊆ (s.ends g c a P).2.tags := by
  have t : (s.called g a P).tags = s.tags := (foldl_did_tags _ _).1
  unfold State.ends; dsimp only; split
  · intro τ m
    show τ ∈ if _ then _ else _
    rw [t]; split_ifs
    exacts [List.mem_cons_of_mem _ m, m]
  · exact t ▸ fun _ m => m
  · exact t ▸ fun _ m => m
theorem side_ends (P : PostCommit G (Option ReadyBatch)) : (s.ends g c a P).2.fast = s.fast := by
  have t : (s.called g a P).fast = s.fast := foldl_did_side _ _
  unfold State.ends; dsimp only; split <;> exact t
theorem later_ends (h : s.runs[c]? = some a) (kept : ¬ ∃ p, a.result = some (some p)) (P : PostCommit G (Option ReadyBatch)) :
    s.Later (s.ends g c a P).2 := by
  refine ⟨?_, tags_ends P, ?_, fun j d m => by unfold State.Marked at m ⊢; rwa [side_ends], congrArg FastState.drawn (side_ends P)⟩
  · have r := called_runs g s a P
    unfold State.ends; dsimp only; split
    · rename_i f k _
      have := keeps_set (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) h rfl rfl id
      rw [← r] at this; rw [← r]; exact this
    · rename_i b _
      have := keeps_set (a' := a.ready b) h rfl rfl (absurd · kept)
      refine fun x hx => (this x hx).imp fun y hy => ⟨?_, hy.2⟩
      show y ∈ List.modify _ _ _
      rw [r, List.modify_eq_set_getElem?, h]; exact hy.1
    · exact fun b hb => ⟨b, r ▸ hb, rfl, rfl, id⟩
  · have t : s.sessions ⊆ (s.called g a P).sessions := (foldl_did_tags _ _).2
    unfold State.ends; dsimp only; split <;> exact t

theorem settle_link [Side] (ah : Aheads) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l)
    (hC : (w.crowds ds)[C.no]? = some C) {s₀ : State G} (ha : s₀.runs[c]? = some a) (hn : a.own.1 = C.no)
    (re : s.Reached C a.party a.transcript) (en : C.t.receivers ≠ ∅ → w.Entered C.base a.party) (tags : s₀.tags = s.tags)
    (side : s₀.fast = s.fast) (gr : s.Later s₀)
    (last : 4 ≤ C.at a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ r, a.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩)
    (tm : Timed C a.transcript) (kept : ¬ ∃ p, a.result = some (some p))
    (own : C.at a.transcript < 3 → ¬ s.Termed C.no a.party ∧ ∃ u, a.own.2 = C.E a.party + Pi.single .wideMask u) :
    let y := s₀.ends g c a (C.flow g a.party a.transcript)
    ∃ γ' n' l', onBox G g (State.settle Sim.freeHooks c (C.flow g a.party a.transcript) (s₀.down γ l) n) l =
      PMF.pure (((y.1, y.2.down γ' l'), n'), l') ∧ Joined g w y.2 ds p γ' l' ∧ Noted g w y.2 ds p q γ' n' l' := by
  intro y
  set P := C.flow g a.party a.transcript with hP
  have called : (s₀.down γ l).called g (a.less γ) P = (s₀.called g a P).down γ l :=
    less_foldl _ _ fun key share m => by
      have := stores G g w s ds p γ l C a.party a.transcript hG W J hC re en key share a.own.2 m
      rwa [← hn] at this
  have t1 : (s₀.called g a P).tags = s.tags := (foldl_did_tags _ _).1.trans tags
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  have up : s.Later y.2 := gr.trans (later_ends ha kept P)
  have sd : y.2.fast = s.fast := (side_ends P).trans side
  rw [free_settle g n l P _ (less_get ha)]
  cases hh : P.head g with
  | send f k =>
    obtain ⟨γ', n', l', hb, bk, J', N', tk⟩ := ah G g w s ds p q γ n l C a.party a.party a.transcript (a.less γ) f k hG W J N hC re hh rfl hn
    replace tk := tk last
    have body := says_holds G g w s ds p γ' l' C a.party a.transcript hG W J' hC re en trivial tk tm f k a.own.2
      (fun h0 => (own (by omega)).2) hh
    have hy : y = (s₀.called g a P).sends c a f k := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ', n', l', ?_, J'.grow up fun C' hC' j d hj u => ?_, N'.later up sd⟩
    · dsimp only
      rw [called, hb, moved_less _ bk, PMF.pure_map, less_get (r1 ▸ ha), Option.getD_some, less_sends (by rw [← hn] at body; exact body), hy]
    · rw [hy] at hj
      obtain ⟨τ, m, rfl, rfl⟩ := hj
      change τ ∈ if _ then _ else _ at m
      rw [t1] at m
      split_ifs at m
      · rcases List.mem_cons.1 m with rfl | m
        · obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC') hC u re.under
          exact .inr ⟨tk, tm⟩
        · exact .inl ⟨τ, m, rfl, rfl⟩
      · exact .inl ⟨τ, m, rfl, rfl⟩
  | done b =>
    have hy : y = (a.deposit b, { s₀.called g a P with runs := (s₀.called g a P).runs.modify c (·.ready b) }) := by
      simp only [y, State.ends, ← hP, hh]
    have ready : (a.less γ).ready b = (a.ready b).less γ ∧ (a.less γ).deposit b = a.deposit b := ready_less J hC hn re hh own
    refine ⟨γ, n, l, ?_, J.grow up fun _ _ j d hj _ => .inl (State.Tagged.more hj ?_), N.later up sd⟩
    · simp only [State.ends, hh, called, hy, less_modify (r1 ▸ ha) ready.1, ready.2]; rfl
    · rw [hy]; exact t1 ▸ fun _ m => m
  | _ =>
    have hy : y = (.quiet, s₀.called g a P) := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, n, l, by simp only [State.ends, hh, called, hy],
      J.grow up fun _ _ j d hj _ => .inl (State.Tagged.more hj ?_), N.later up sd⟩
    rw [hy]; exact t1 ▸ fun _ m => m
end MoulinHelped.Adaptive.Link
