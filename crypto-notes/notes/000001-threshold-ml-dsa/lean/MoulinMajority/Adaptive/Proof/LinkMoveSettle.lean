import MoulinMajority.Adaptive.Proof.LinkDefs
/-! # A run of an honest party goes on, in the game and at the simulator with notes -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {p q : Passed' G} {γ γ' : Gap G} {n : Notes G}
  {l l' : List KeyState} {C : Crowd G} {a : OnlineRun G} {c : ℕ}

theorem Noted.grow (N : Noted w s ds p q γ n) (runs : ∀ b ∈ s.runs, ∃ b' ∈ s'.runs, b'.party = b.party ∧ b'.own.1 = b.own.1) :
    Noted w s' ds p q γ n where
  rids := N.rids
  len := N.len
  recs C hC := let ⟨y, hy, ω, hω, x, hx, x', hx', R⟩ := N.recs C hC
    ⟨y, hy, ω, hω, x, hx, x', hx', fun j hj h => R.due j hj fun b hb e =>
      let ⟨b', hb', e1, e2⟩ := runs b hb; e2 ▸ h b' hb' (e1.trans e), R.secret⟩
theorem move_settle (P : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.settle Sim.freeHooks c P s n) l = match P.head g with
      | .send f k => (onBox G g (Sim.ahead a f.step (s.called g a P) n) l).map fun r =>
          ((r.1.1.sends c (r.1.1.runs[c]?.getD a) f k, r.1.2), r.2)
      | _ => PMF.pure ((s.ends g c a P, n), l) := by
  induction P with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show onBox G g (Sim.ahead a f.step s n >>= _) l = _
    rw [onBox_bind]; rfl
  | ask x k ih =>
    intro s h
    simp only [State.settle, h, Option.elim]
    show onBox G g (((·, n) <$> viaIdeal (s.serve a x)) >>= _) l = _
    rw [onBox_bind, onBox_map, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem less_moved (bk : ∀ m, boxKey l' m = boxKey l m) :
    { s.less γ l with runs := (s.less γ l).runs.map (·.less (γ' - γ)) } = s.less γ' l' := by
  simp only [State.less, List.map_map, bk]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [comp, OnlineRun.less, Pi.sub_apply, sub_sub, add_sub_cancel]
theorem keeps_ends (h : s.runs[c]? = some a) (P : PostCommit G (Option ReadyBatch)) :
    ∀ b ∈ s.runs, ∃ b' ∈ (s.ends g c a P).2.runs, b'.party = b.party ∧ b'.own.1 = b.own.1 := by
  have r := called_runs g s a P
  unfold State.ends; dsimp only; split
  · rename_i f k _
    have := keeps_set (a' := { a with wait := some k, log := (f, f.body a.own.2) :: a.log }) h rfl rfl
    rw [← r] at this; rw [← r]; exact this
  · rename_i b _
    have := keeps_set (a' := { a with result := b.bind fun p => some (some p) }) h rfl rfl
    refine fun x hx => (this x hx).imp fun y hy => ⟨?_, hy.2⟩
    show y ∈ List.modify _ _ _
    rw [r, List.modify_eq_set_getElem?, h]; exact hy.1
  · exact fun b hb => ⟨b, r ▸ hb, rfl, rfl⟩
theorem tags_ends (P : PostCommit G (Option ReadyBatch)) : s.tags ⊆ (s.ends g c a P).2.tags := by
  have t : (s.called g a P).tags = s.tags := (foldl_did_tags _ _).1
  unfold State.ends; dsimp only; split
  · intro τ m
    show τ ∈ if _ then _ else _
    rw [t]; split_ifs
    exacts [List.mem_cons_of_mem _ m, m]
  · exact t ▸ fun _ m => m
  · exact t ▸ fun _ m => m

theorem settle_link (ah : Aheads) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (N : Noted w s ds p q γ n)
    (hC : (w.crowds ds)[C.no]? = some C) {s₀ : State G} (ha : s₀.runs[c]? = some a) (hn : a.own.1 = C.no)
    (re : s.Reached C a.party a.transcript) (en : C.t.receivers ≠ ∅ → w.Entered C.base a.party) (tags : s₀.tags = s.tags) (waves : s₀.sessions = s.sessions)
    (runs : ∀ b ∈ s.runs, ∃ b' ∈ s₀.runs, b'.party = b.party ∧ b'.own.1 = b.own.1)
    (last : 4 ≤ C.at a.transcript → ∃ b ∈ s.runs, b.party = a.party ∧ b.own.1 = C.no ∧ ∃ r, a.transcript = ⟨b.transcript.task, r :: b.transcript.past⟩) :
    let y := s₀.ends g c a (C.flow g a.party a.transcript)
    ∃ γ' n' l', onBox G g (State.settle Sim.freeHooks c (C.flow g a.party a.transcript) (s₀.less γ l) n) l =
      PMF.pure (((y.1, y.2.less γ' l'), n'), l') ∧ Joined g w y.2 ds p γ' l' ∧ Noted w y.2 ds p q γ' n' := by
  intro y
  set P := C.flow g a.party a.transcript with hP
  have called : (s₀.less γ l).called g (a.less γ) P = (s₀.called g a P).less γ l :=
    less_foldl _ _ fun key share m => by
      have := stores_of enters_holds G g w s ds p γ l C a.party a.transcript hG W J hC re en key share a.own.2 m
      rwa [← hn] at this
  have t1 : (s₀.called g a P).tags = s.tags := (foldl_did_tags _ _).1.trans tags
  have w1 : s.sessions ⊆ (s₀.called g a P).sessions := waves ▸ (foldl_did_tags _ _).2
  have r1 : (s₀.called g a P).runs = s₀.runs := called_runs ..
  have kept : ∀ b ∈ s.runs, ∃ b' ∈ y.2.runs, b'.party = b.party ∧ b'.own.1 = b.own.1 := fun b hb =>
    let ⟨b', hb', e1, e2⟩ := runs b hb; let ⟨b'', hb'', e3, e4⟩ := keeps_ends (g := g) ha P b' hb'; ⟨b'', hb'', e3.trans e1, e4.trans e2⟩
  have more : s.tags ⊆ y.2.tags := tags ▸ tags_ends P
  rw [move_settle P _ (less_get ha)]
  cases hh : P.head g with
  | send f k =>
    obtain ⟨γ', n', l', hb, bk, J', N', tk⟩ := ah G g w s ds p q γ n l C a.party a.party a.transcript (a.less γ) f k hG W J N hC re hh rfl hn
    replace tk := tk last
    have body := says_of enters_holds G g w s ds p γ' l' C a.party a.transcript hG W J' hC re en tk f k a.own.2 hh
    have hy : y = (s₀.called g a P).sends c a f k := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ', n', l', ?_, J'.grow kept more (hy ▸ w1) fun C' hC' j d hj u => ?_, N'.grow kept⟩
    · dsimp only
      rw [called, hb, less_moved bk, PMF.pure_map, less_get (r1 ▸ ha), Option.getD_some, less_sends (by rw [← hn] at body; exact body), hy]
    · rw [hy] at hj
      obtain ⟨τ, m, rfl, rfl⟩ := hj
      change τ ∈ if _ then _ else _ at m
      rw [t1] at m
      split_ifs at m
      · rcases List.mem_cons.1 m with rfl | m
        · obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC') hC u re.under
          exact .inr tk
        · exact .inl ⟨τ, m, rfl, rfl⟩
      · exact .inl ⟨τ, m, rfl, rfl⟩
  | done b =>
    have hy : y = (.quiet, { s₀.called g a P with runs := (s₀.called g a P).runs.modify c ({ · with result := b }) }) := by
      simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, n, l, ?_, J.grow kept more (hy ▸ w1) fun _ _ j d hj _ => .inl (State.Tagged.more hj ?_), N.grow kept⟩
    · simp only [State.ends, hh, called, hy, less_modify]; rfl
    · rw [hy]; exact t1 ▸ fun _ m => m
  | _ =>
    have hy : y = (.quiet, s₀.called g a P) := by simp only [y, State.ends, ← hP, hh]
    refine ⟨γ, n, l, by simp only [State.ends, hh, called, hy],
      J.grow kept more (hy ▸ w1) fun _ _ j d hj _ => .inl (State.Tagged.more hj ?_), N.grow kept⟩
    rw [hy]; exact t1 ▸ fun _ m => m
end MoulinMajority.Adaptive.Link
