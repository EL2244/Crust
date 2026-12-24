import RobustTables.Proof.Ahead.Real.Tools

/-! # The real game and the caller in the third mode, move by move -/
noncomputable section
namespace RobustTables.Ahead.RealGame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (coupled_maps coupled_binds)
variable {p : Profile} {X : Firm p} (ν : Shares → PMF Pair) (C C' : Finset p.Party) (Q : ℕ) {τ : Type} (h : (x : Bytes) → τ → PMF (Out × τ)) (g : Values X)

abbrev Formed (p : Profile) := p.Party → Name → Salt × Sent
/-- The state of the game, from the state of the caller and the salts and Commits `φ`. -/
def back (φ : Formed p) (s : St X τ) : X.State × τ := (({ s.1.front with formed := φ }, s.2.1, s.2.2.1), s.2.2.2)
def subject : X.Fore → Name | .sums a .. => a | .keys a _ => a
/-- The statement is on a named attempt and is true. -/
def Sound (F : X.Front) (V : Vault p) (j : p.Party) (c : X.Fore) : Prop := F.names (some (.attempt (subject c))) ≠ none ∧ HoldsAt C' g F V j c
structure Inv (φ : Formed p) (s : St X τ) : Prop where
  base : Base C s.1.front s.2.1
  set : s.1.set = fun _ => none
  salts : ∀ j a, Busy (s.1.front.stage j (X.batch (.attempt a))) → j ∈ members a → φ j a = (g (.salt, .salt j a), (s.1.front.formed j a).2)
  told : ∀ j, ∀ c ∈ s.1.front.told j, Sound C' g s.1.front s.2.2.1 j c
/-- What a move leaves on both sides. -/
def Post (x : X.Move) (φ : Formed p) (s : St X τ) (l : x.Reply × X.State × τ) (r : x.Reply × St X τ) : Prop :=
  l.1 = r.1 ∧ ∃ φ', l.2 = back φ' r.2 ∧ r.2.1.set = s.1.set ∧
    (∀ j a, Busy (s.1.front.stage j (X.batch (.attempt a))) → φ' j a = φ j a) ∧
    (∀ j a, x = .lock j (X.batch (.attempt a)) → s.1.front.MayLock C j (X.batch (.attempt a)) → j ∈ members a →
      φ' j a = (g (.salt, .salt j a), (r.2.1.front.formed j a).2)) ∧
    ∀ j, ∀ c ∈ r.2.1.front.told j, c ∈ s.1.front.told j ∨ Sound C' g s.1.front s.2.2.1 j c
variable {C C' g} in
theorem Post.plain {x : X.Move} {φ : Formed p} {s : St X τ} {l : x.Reply × X.State × τ} {r : x.Reply × St X τ} (n : ∀ j b, x ≠ .lock j b)
    (a : l.1 = r.1) (b : l.2 = back φ r.2) (c : r.2.1.set = s.1.set) (d : r.2.1.front.told = s.1.front.told) : Post C C' g x φ s l r :=
  ⟨a, φ, b, c, fun _ _ _ => rfl, fun _ _ e => (n _ _ e).elim, fun _ _ e => .inl (d ▸ e)⟩
variable {C C' g} in
theorem Post.tell {x : X.Move} {φ : Formed p} {s : St X τ} {l : x.Reply × X.State × τ} {r : x.Reply × St X τ} (n : ∀ j b, x ≠ .lock j b)
    (a : l.1 = r.1) (b : l.2 = back φ r.2) (c : r.2.1.set = s.1.set) {j y} (d : r.2.1.front.told = (s.1.front.tell j y).told)
    (e : Sound C' g s.1.front s.2.2.1 j y) : Post C C' g x φ s l r := by
  refine ⟨a, φ, b, c, fun _ _ _ => rfl, fun _ _ e => (n _ _ e).elim, fun i z u => ?_⟩
  rw [d] at u
  by_cases w : i = j
  · subst w
    simp only [Front.tell, update_self] at u
    rcases u with rfl | u; exacts [.inr e, .inl u]
  · simp only [Front.tell, update_of_ne w] at u; exact .inl u

theorem note_formed (F : X.Front) (φ : Formed p) (made) (x : X.Move) :
    ({ F with formed := φ } : X.Front).note made x = { F.note made x with formed := φ } ∧ (F.note made x).told = F.told := by
  cases x with
  | name | spoil | ready | pass => simp only [Front.note]; split_ifs <;> exact ⟨rfl, rfl⟩
  | late x =>
    cases x with
    | call x named => cases x <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩
theorem mem_leaves {ε : ℝ} (ok : X.Ok ε) {a b : Name} {j : p.Party} : a ∈ X.leaves b j ↔ X.batch (.attempt a) = b ∧ j ∈ members a := by
  simp only [leaves, attempts, List.mem_filter, List.mem_filterMap, decide_eq_true_eq, ← (ok.items b).2]
  refine and_congr_left' ⟨fun ⟨y, u, e⟩ => ?_, fun u => ⟨_, u, rfl⟩⟩
  cases y <;> cases e; exact u
variable (key : Key)
/-- The two laws of a move. -/
abbrev lawL (x : X.Move) (s : X.State × τ) : PMF (x.Reply × X.State × τ) := fixed g (salted C C' Q h key (.inr x) s)
abbrev lawR (x : X.Move) (s : St X τ) : PMF (x.Reply × St X τ) := ev ν C g (host C C' Q h .real key x s)
theorem lawL_eq (x : X.Move) (n : ∀ j b, x ≠ .lock j b) (φ : Formed p) (G : X.Grove) (W V) (t : τ) :
    lawL C C' Q h g key x (back φ (G, W, V, t)) =
      (run h g (Firm.move C C' Q key x ({ G.front with formed := φ }, W, V)) t).map fun r => (r.1.1, r.1.2, r.2) := by
  cases x with
  | lock j b => exact (n j b rfl).elim
  | _ => exact fixed_map g _ _
variable {ε : ℝ} {φ : Formed p} {G : X.Grove} {W : X.Held} {V : Vault p} {t : τ}

theorem post_lock (F : X.Fine C C' ε) (j b) : Coupled (Post C C' g (.lock j b) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.lock j b) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.lock j b) (G, W, V, t)) := by
  rw [show lawL C C' Q h g key (.lock j b) (back φ (G, W, V, t)) = (fixed g (lockBy C C' table allKeys (fun j a => cell .salt (.salt j a)) key j b
    { G.front with formed := φ } V)).map fun r => (r.1, (r.2, W, V), t) from fixed_map g _ _]
  simp only [lockBy, lawR, host]
  by_cases e : G.front.MayLock C j b
  swap
  · rw [if_neg e, if_neg (show ¬ (Front.MayLock C { G.front with formed := φ } j b) from e), fixed_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, φ, rfl, rfl, fun _ _ _ => rfl, fun i a u v => by cases u; exact (e v).elim, fun _ _ => .inl⟩
  let m a := commitAt C' g key G.front V a j
  let L a : Dig := tableAt g (.leaf a j (g (.salt, .salt j a)) (m a))
  rw [if_pos e,
    if_pos (show Front.MayLock C { G.front with formed := φ } j b from e), fixed_seq, fixed_mapM g (v := fun a => ((a, g (.salt, .salt j a), m a), L a)), PMF.pure_bind, fixed_seq, fixed_table,
    PMF.pure_bind, fixed_pure, PMF.pure_map, ev_seq, ev_mapM (v := fun a => (a, m a, L a)), PMF.pure_bind, ev_seq, ev_ask, PMF.pure_bind]
  · simp only [List.map_map, comp_def, List.foldl_map]
    refine Coupled.pure ⟨congrArg (fun l => some (tableAt g (.root b j l) : Dig)) (by simp only [List.map_map, comp_def]), _, rfl, rfl, fun i a u => ?_,
      fun i a u _ v => ?_, fun _ _ => .inl⟩
    · by_cases w : i = j
      · subst w
        rw [update_self, foldl_update _ fun a => (g (.salt, .salt i a), m a), if_neg]
        intro z
        rw [((mem_leaves F.ok).1 z).1, e.2.1] at u
        rcases u with u | u | u <;> cases u
      · rw [update_of_ne w]
    · cases u
      have z := (mem_leaves F.ok (j := j)).2 ⟨rfl, v⟩
      simp only [update_self]
      rw [foldl_update _ fun a => (g (.salt, .salt j a), m a), foldl_update _ fun a => ((0 : Salt), m a), if_pos z, if_pos z]
  · intro a; rw [row, ev_seq, ev_form, PMF.pure_bind, ev_map, ev_leaf, PMF.pure_map]
  · intro a
    rw [fixed_seq, fixed_allKeys, PMF.pure_bind, fixed_seq]
    erw [fixed_remake]
    rw [PMF.pure_bind]; rfl

theorem post_commit (i : Inv C C' g φ (G, W, V, t)) (j a) : Coupled (Post C C' g (.commit j a) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.commit j a) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.commit j a) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  simp only [Firm.move, lawR, host]
  by_cases e : G.front.MayHold j (.attempt a) ∧ W.desk.Waits j a
  swap
  · rw [if_neg e, if_neg (show ¬ (Front.MayHold { G.front with formed := φ } j (.attempt a) ∧ W.desk.Waits j a) from e), run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  rw [if_pos e,
    if_pos (show Front.MayHold { G.front with formed := φ } j (.attempt a) ∧ W.desk.Waits j a from e), run_seq, run_lift ν C, PMF.map_bind, ev_seq]
  refine coupled_binds _ ?_
  rintro ⟨⟨⟨o, B⟩, V'⟩, t'⟩ -
  dsimp only
  rw [run_pure, PMF.pure_map]
  split_ifs with u v
  · rw [pure_bind, ev_map, leave, ev_map, ev_salt, PMF.pure_map, PMF.pure_map]
    refine Coupled.pure (.plain (fun _ _ => nofun) ?_ rfl rfl rfl)
    exact congrArg (fun y => some (some y)) (i.salts j a (.inr (.inr e.1.1)) v)
  all_goals exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)

theorem post_audit (i : Inv C C' g φ (G, W, V, t)) (j a) : Coupled (Post C C' g (.audit j a) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.audit j a) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.audit j a) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  simp only [Firm.move, lawR, host]
  by_cases e : G.front.Audits j a ∧ j ∈ members a
  swap
  · rw [if_neg e, if_neg (show ¬ (Front.Audits { G.front with formed := φ } j a ∧ j ∈ members a) from e), run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  rw [if_pos e,
    if_pos (show Front.Audits { G.front with formed := φ } j a ∧ j ∈ members a from e), run_map, truth, run_map, run_keys, PMF.pure_map, PMF.pure_map, PMF.pure_map, ev_seq, ev_keys, PMF.pure_bind, pure_bind,
    ev_map, leave, ev_map, ev_salt, PMF.pure_map, PMF.pure_map]
  refine Coupled.pure (.plain (fun _ _ => nofun) ?_ rfl rfl rfl)
  exact congrArg (fun y : Salt × Sent => some (y.1, _)) (i.salts j a (.inr (.inr e.1.1)) e.2)

theorem named_of (F : X.Fine C C' ε) (i : Inv C C' g φ (G, W, V, t)) {j a} (e : G.front.Audits j a) : G.front.names (some (.attempt a)) ≠ none :=
  (i.base.locked j _ (.inr (.inr e.1))).2.2 _ (((F.ok.items _).2 _).2 rfl)
theorem post_sums (F : X.Fine C C' ε) (i : Inv C C' g φ (G, W, V, t)) (j a u) : Coupled (Post C C' g (.sums j a u) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.sums j a u) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.sums j a u) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  simp only [Firm.move, lawR, host]
  by_cases e : G.front.Audits j a ∧ (j, a) ∉ G.front.summed
  swap
  · rw [if_neg e, if_neg (show ¬ (Front.Audits { G.front with formed := φ } j a ∧ (j, a) ∉ G.front.summed) from e), run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  rw [if_pos e,
    if_pos (show Front.Audits { G.front with formed := φ } j a ∧ (j, a) ∉ G.front.summed from e), run_map, run_sums, PMF.pure_map, PMF.pure_map, ev_seq, ev_keys, PMF.pure_bind, ev_seq, ev_ask, PMF.pure_bind]
  exact Coupled.pure (.tell (fun _ _ => nofun) rfl rfl rfl rfl ⟨named_of C C' g F i e.1, rfl⟩)
theorem post_single (F : X.Fine C C' ε) (i : Inv C C' g φ (G, W, V, t)) (j a) : Coupled (Post C C' g (.single j a) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.single j a) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.single j a) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  simp only [Firm.move, lawR, host]
  by_cases e : G.front.Audits j a
  swap
  · rw [if_neg e, if_neg (show ¬ (Front.Audits { G.front with formed := φ } j a) from e), run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  rw [if_pos e,
    if_pos (show Front.Audits { G.front with formed := φ } j a from e), run_map, run_keys, PMF.pure_map, PMF.pure_map, ev_map, ev_keys, PMF.pure_map]
  exact Coupled.pure (.tell (fun _ _ => nofun) rfl rfl rfl rfl ⟨named_of C C' g F i e, rfl⟩)
theorem post_judge (F : X.Fine C C' ε) (i : Inv C C' g φ (G, W, V, t)) (j c) : Coupled (Post C C' g (.judge j c) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.judge j c) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.judge j c) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  simp only [Firm.move, lawR, host]
  rw [run_map, run_holds, PMF.pure_map, PMF.pure_map]
  by_cases e : j ∈ C
  · rw [if_pos e]
    cases c with
    | sums a K u y =>
      rw [ev_map, ev_ask, PMF.pure_map]
      refine Coupled.pure (.plain (fun _ _ => nofun) ?_ rfl rfl rfl)
      simp only [HoldsAt, e, true_or, and_true]
      rw [sums_known C' (F.sub e)]; rfl
    | keys a y =>
      refine Coupled.pure (.plain (fun _ _ => nofun) ?_ rfl rfl rfl)
      simp only [HoldsAt, e, true_or, and_true]
      rw [keyPoints_known C' (F.sub e)]
  · rw [if_neg e]
    refine Coupled.pure (.plain (fun _ _ => nofun) (propext ⟨fun u => u.2.resolve_left e, fun u => ⟨?_, .inr u⟩⟩) rfl rfl rfl)
    have := (i.told j c u).2
    cases c <;> exact this
theorem post_late (x : X.Step) : Coupled (Post C C' g (.late x) φ (G, W, V, t)) 1 0
    (lawL C C' Q h g key (.late x) (back φ (G, W, V, t))) (lawR ν C C' Q h g key (.late x) (G, W, V, t)) := by
  rw [lawL_eq]
  swap
  · exact fun _ _ => nofun
  by_cases e : ∃ j y n, x = .call (.hold j y) n
  · obtain ⟨j, y, n, rfl⟩ := e
    simp only [Firm.move, lawR, host]
    rw [run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  have a (F : X.Front) : Firm.move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
    cases x with
    | call y n => cases y <;> first | rfl | exact (e ⟨_, _, _, rfl⟩).elim
    | _ => rfl
  have b : host C C' Q h .real key (.late x) (G, W, V, t) = (fun r => (r.1.1, { G with front := G.front.note ∅ (.late x) }, r.1.2.1, r.1.2.2, r.2)) <$>
      rear h (step C C' Q key x (W, V)) t := by
    cases x with
    | call y n => cases y <;> first | rfl | exact (e ⟨_, _, _, rfl⟩).elim
    | _ => rfl
  rw [a, lawR, b, run_map, run_lift ν C, ev_map, PMF.map_comp]
  refine coupled_maps _ fun r _ => .plain (fun _ _ => nofun) rfl ?_ rfl (note_formed G.front φ ∅ _).2
  simp only [comp_def, back, (note_formed G.front φ ∅ _).1]

/-- Each move is coupled. -/
theorem post_move (F : X.Fine C C' ε) {s : St X τ} (i : Inv C C' g φ s) (x : X.Move) :
    Coupled (Post C C' g x φ s) 1 0 (lawL C C' Q h g key x (back φ s)) (lawR ν C C' Q h g key x s) := by
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | lock j b => exact post_lock ν C C' Q h g key F j b
  | commit j a => exact post_commit ν C C' Q h g key i j a
  | audit j a => exact post_audit ν C C' Q h g key i j a
  | sums j a u => exact post_sums ν C C' Q h g key F i j a u
  | single j a => exact post_single ν C C' Q h g key F i j a
  | judge j c => exact post_judge ν C C' Q h g key F i j c
  | late x => exact post_late ν C C' Q h g key x
  | ask z =>
    rw [lawL_eq]
    swap
    · exact fun _ _ => nofun
    have e : G.set = fun _ => none := i.set
    simp only [Firm.move, lawR, host, e, Option.elim]
    rw [run_map, run_early, PMF.pure_map, PMF.pure_map, ev_map, ev_ask, PMF.pure_map]
    exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  | keys a =>
    rw [lawL_eq]
    swap
    · exact fun _ _ => nofun
    simp only [Firm.move, lawR, host]
    rw [run_map, run_keys, PMF.pure_map, PMF.pure_map, ev_map, ev_known, PMF.pure_map]
    exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  | shown y => exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  | hold j y =>
    rw [lawL_eq]
    swap
    · exact fun _ _ => nofun
    simp only [Firm.move, lawR, host]
    by_cases e : G.front.MayHold j y
    · rw [if_pos e,
    if_pos (show Front.MayHold { G.front with formed := φ } j y from e), run_map, run_lift ν C, ev_map, PMF.map_comp]
      exact coupled_maps _ fun r _ => .plain (fun _ _ => nofun) rfl rfl rfl rfl
    · rw [if_neg e, if_neg (show ¬ (Front.MayHold { G.front with formed := φ } j y) from e), run_pure, PMF.pure_map]; exact Coupled.pure (.plain (fun _ _ => nofun) rfl rfl rfl rfl)
  | name y m n => exact Coupled.pure (.plain (fun _ _ => nofun) rfl (by simp only [back, (note_formed G.front φ _ _).1]) rfl (note_formed G.front φ _ _).2)
  | spoil | ready | pass | dismiss =>
    exact Coupled.pure (.plain (fun _ _ => nofun) rfl (by simp only [back, (note_formed G.front φ _ _).1]) rfl (note_formed G.front φ _ _).2)

end RobustTables.Ahead.RealGame
