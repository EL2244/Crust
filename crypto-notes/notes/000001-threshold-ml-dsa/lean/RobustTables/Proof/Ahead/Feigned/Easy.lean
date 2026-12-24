import RobustTables.Proof.Ahead.Feigned.Plan

/-! # The moves that need no new values -/
noncomputable section
namespace RobustTables.Ahead.Feigned
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.After (Hasher Wires Lates rearBy wireBy Sound)
open MoulinCores (coupled_maps)
open Pairs (gives_seq gives_map)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key} {τ : Type} {h : Hasher τ} {g : Values X} {ε : ℝ}

theorem far_move (x : X.Move) (nl : ∀ j b, x ≠ .lock j b) (s : Far X τ) : far C C' Q ν key h g (.inr x) s =
    (lawWith (aheadBy C C' Q ν key h g) (aheadMove C C' x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  cases x with
  | lock j b => exact (nl _ _ rfl).elim
  | _ => rfl
theorem Tie.shape {s : St X τ} {s' : Far X τ} (e : Tie g s s') :
    ∃ m U, s' = (⟨{ s.1.front with formed := m }, s.1.leaf, s.1.set⟩, (U, s.2.1, s.2.2.1), s.2.2.2) := by
  obtain ⟨⟨F, L, T⟩, ⟨U, W, V⟩, t⟩ := s'
  obtain ⟨a, rfl, rfl, rfl, rfl, rfl, -⟩ := e
  exact ⟨_, U, by rw [← a]⟩
theorem reform {F F' : X.Front} {m} (k : F' = { F with formed := m }) : F' = { F with formed := F'.formed } ∧ F'.formed = m := by subst k; exact ⟨rfl, rfl⟩
/-- A move that both sides answer with one value and that changes the records alike. -/
theorem matches_pure {x : X.Move} (nl : ∀ j b, x ≠ .lock j b) (f : X.Front → Set Item → X.Front) (v : X.Front → ((z : X.Early) → Option z.Val) → x.Reply)
    (a : ∀ s : St X τ, near C C' Q ν key h g (.inr x) s = .pure (v s.1.front s.1.set, { s.1 with front := f s.1.front s.2.1.desk.book.made }, s.2))
    (b : ∀ (G : X.Grove) u, lawWith (aheadBy C C' Q ν key h g) (aheadMove C C' x G) u =
      .pure ((v G.front G.set, { G with front := f G.front u.1.2.1.desk.book.made }), u))
    (c : ∀ F m M, f { F with formed := m } M = { f F M with formed := m }) (d : ∀ F m, v { F with formed := m } = v F) :
    Matches C C' Q ν key h g x := fun s s' i e => by
  obtain ⟨m, U, rfl⟩ := e.shape
  rw [a, far_move x nl, b, PMF.pure_map]
  have k := c s.1.front m s.2.1.desk.book.made
  exact Coupled.pure ⟨(congrFun (d _ m) _).symm, fun w => e.grow w (fun j b u => (nl j b u).elim) (reform k).1 (reform k).2 rfl rfl rfl rfl rfl
    (fun _ => .inl) fun _ => .inl⟩
theorem note_formed (F : X.Front) (m M x) : Front.note { F with formed := m } M x = { F.note M x with formed := m } := by
  cases x with
  | name | spoil | ready | pass => simp only [Front.note]; split_ifs <;> rfl
  | late x =>
    cases x with
    | call x named => cases x <;> rfl
    | _ => rfl
  | _ => rfl
theorem matches_ask (z) : Matches C C' Q ν key h g (.ask z) :=
  matches_pure nofun (fun F _ => F) (fun _ T => (T z).getD (tableAt g z)) (fun s => by
    simp only [near, Ahead.beside, host]; cases s.1.set z <;> rfl) (fun G u => by
    simp only [aheadMove]
    cases G.set z with
    | none => exact gives_map (by_early z) _ u
    | some v => rfl) (fun _ _ _ => rfl) fun _ _ => rfl
theorem matches_keys (a) : Matches C C' Q ν key h g (.keys a) :=
  matches_pure nofun (fun F _ => F) (fun _ _ => knownAt C g a) (fun s => by
    simp only [near, Ahead.beside, host]; rw [ev_map, ev_known, PMF.pure_map]) (fun G u => gives_map (by_keys a) _ u) (fun _ _ _ => rfl) fun _ _ => rfl
theorem matches_name (y m n) : Matches C C' Q ν key h g (.name y m n) :=
  matches_pure nofun (fun F M => F.note M (.name y m n)) (fun _ _ => ()) (fun _ => rfl) (fun G u => by
    simp only [aheadMove]; rw [lawWith_map, by_core, PMF.pure_map]; rfl) (fun _ _ _ => note_formed ..) fun _ _ => rfl
theorem matches_spoil (b) : Matches C C' Q ν key h g (.spoil b) :=
  matches_pure nofun (fun F _ => F.note ∅ (.spoil b)) (fun _ _ => ()) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => note_formed ..) fun _ _ => rfl
theorem matches_ready (j b) : Matches C C' Q ν key h g (.ready j b) :=
  matches_pure nofun (fun F _ => F.note ∅ (.ready j b)) (fun _ _ => ()) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => note_formed ..) fun _ _ => rfl
theorem matches_pass (j b K) : Matches C C' Q ν key h g (.pass j b K) :=
  matches_pure nofun (fun F _ => F.note ∅ (.pass j b K)) (fun _ _ => ()) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => note_formed ..) fun _ _ => rfl
theorem matches_dismiss (j b) : Matches C C' Q ν key h g (.dismiss j b) :=
  matches_pure nofun (fun F _ => F.note ∅ (.dismiss j b)) (fun _ _ => ()) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => note_formed ..) fun _ _ => rfl
theorem matches_judge (j c) : Matches C C' Q ν key h g (.judge j c) :=
  matches_pure nofun (fun F _ => F) (fun F _ => if j ∈ C then match c with
      | .sums a K u y => y = sums C' (F.at' (some (.attempt a))) (F.points a) a 0 0 0 (tableAt g (.blend a K u)) j
      | .keys a y => y = keyPoints C' (F.points a) a 0 j
    else c ∈ F.told j) (fun s => by
    simp only [near, Ahead.beside, host]; split_ifs
    · cases c <;> rfl
    · rfl) (fun G u => by
    simp only [aheadMove]; split_ifs
    · cases c with
      | sums a K s y => exact gives_map (by_early (.blend a K s)) _ u
      | keys => rfl
    · rfl) (fun _ _ _ => rfl) fun _ _ => rfl

theorem matches_shown (y) : Matches C C' Q ν key h g (.shown y) := by
  rintro ⟨G, W, V, t⟩ s' i e
  obtain ⟨m, U, rfl⟩ := e.shape
  rw [far_move (.shown y) nofun]
  simp only [near, Ahead.beside, host, aheadMove, ev_pure]
  by_cases c : X.batch y ∈ G.front.spoiled
  · have n : y ∉ U.used := fun u => i.base.apart _ c (e.used y u).1
    rw [if_pos c, lawWith_map, by_reveal, PMF.pure_map, PMF.pure_map]
    simp only [Spare.reveal, c, n, true_and, not_false_iff]
    split_ifs
    · exact Coupled.pure ⟨rfl, fun w => e.grow w nofun e.front rfl e.leaf e.set rfl rfl e.hash (fun _ => .inl) fun z u => u.elim
        (fun u => .inr (.inl (u ▸ c))) .inl⟩
    · exact Coupled.pure ⟨rfl, fun _ => e⟩
  · rw [if_neg c, if_neg fun u => c u.1, lawWith_map, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, fun _ => e⟩

/-- An item that may be held was not shown, lies in a live batch, and is no audited attempt. -/
theorem may_hold {F : X.Front} {W V j y} (i : Inv C C' key g F W V) (m : F.MayHold j y) : X.batch y ∈ F.live ∧ ∀ a, y = .attempt a → Outside F a := by
  refine ⟨i.base.live j _ ?_, ?_⟩
  · cases y with
    | attempt a => exact .inr m.1
    | _ => exact m
  · rintro a rfl
    obtain ⟨K, k⟩ := Option.ne_none_iff_exists'.1 (i.base.chosen j _ m.1)
    exact ⟨K, k, fun u => m.2 ⟨m.1, K, k, u⟩⟩
theorem not_shown {s : St X τ} {s' : Far X τ} (i : Inv C C' key g s.1.front s.2.1 s.2.2.1) (e : Tie g s s') {j y} (m : s.1.front.MayHold j y) :
    y ∉ s'.2.1.1.shown := fun u => by
  obtain ⟨a, b⟩ := may_hold i m
  rcases e.shown y u with c | ⟨n, rfl, K, k, c⟩
  · exact i.base.apart _ c a
  · obtain ⟨K', k', d⟩ := b n rfl
    exact d (Option.some.inj (k.symm.trans k') ▸ c)
theorem matches_hold (same : StepSame) (F : X.Fine C C' ε) (j y) : Matches C C' Q ν key h g (.hold j y) := by
  rintro ⟨G, W', V', t'⟩ s' i e
  obtain ⟨m, U, rfl⟩ := e.shape
  have mh : Front.MayHold { G.front with formed := m } j y = G.front.MayHold j y := by cases y <;> rfl
  have at' : Front.at' { G.front with formed := m } = G.front.at' := rfl
  rw [far_move (.hold j y) nofun]
  simp only [near, Ahead.beside, host, aheadMove, mh, at']
  split_ifs with c
  · rw [ev_map, ev_rear, lawWith_map, by_mid]
    simp only [midMove]
    rw [if_pos ⟨not_shown i e c, trivial⟩, lawWith_map, same p X C C' Q ε ν key τ h F g _ W' V' t' i.sound.opened, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact coupled_maps _ fun r _ => ⟨trivial, fun w => e.grow w nofun e.front rfl e.leaf e.set rfl rfl rfl
      (fun z u => u.elim (fun u => .inr (u ▸ may_hold i c)) .inl) fun _ => .inl⟩
  · rw [lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨trivial, fun _ => e⟩

theorem matches_late (same : StepSame) (F : X.Fine C C' ε) (x) : Matches C C' Q ν key h g (.late x) := by
  rintro ⟨G, W', V', t'⟩ s' i e
  obtain ⟨m, U, rfl⟩ := e.shape
  rw [far_move (.late x) nofun]
  by_cases c : ∃ j y named, x = .call (.hold j y) named
  · obtain ⟨j, y, named, rfl⟩ := c
    exact (PMF.pure_map _ _).symm ▸ Coupled.pure ⟨rfl, fun _ => e⟩
  have a : near C C' Q ν key h g (.inr (.late x)) (G, W', V', t') = ev C ν g
      ((fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2)) <$> rear h (step C C' Q key x (W', V')) t') := by
    cases x with
    | call x named =>
      cases x with
      | hold => exact (c ⟨_, _, _, rfl⟩).elim
      | _ => rfl
    | _ => rfl
  have b (G' : X.Grove) : aheadMove C C' (.late x) G' = (·, { G' with front := G'.front.note ∅ (.late x) }) <$> mid (.late x) := by
    cases x with
    | call x named =>
      cases x with
      | hold => exact (c ⟨_, _, _, rfl⟩).elim
      | _ => rfl
    | _ => rfl
  have d : midMove C C' Q ν key (.late x) (U, W', V') = (fun r => (r.1, U, r.2)) <$> step C C' Q key x (W', V') := by
    cases x with
    | call x named =>
      simp only [midMove]
      by_cases u : W'.desk.Admits x
      · rw [if_pos ⟨by cases x <;> first | trivial | exact (c ⟨_, _, _, rfl⟩).elim | exact u.elim, u⟩]
        cases x <;> first | rfl | exact (c ⟨_, _, _, rfl⟩).elim | exact u.elim
      · rw [if_neg fun v => u v.2]
        simp only [step]
        rw [if_neg fun v => u v.1]; rfl
    | _ => rfl
  rw [a, b, ev_map, ev_rear, lawWith_map, by_mid, d, lawWith_map, same p X C C' Q ε ν key τ h F g _ W' V' t' i.sound.opened, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  have k := note_formed G.front m ∅ (.late x)
  exact coupled_maps _ fun r _ => ⟨rfl, fun w => e.grow w nofun (reform k).1 (reform k).2 rfl rfl rfl rfl rfl (fun _ => .inl) fun _ => .inl⟩

end RobustTables.Ahead.Feigned
