import Graupel.Turns.Crew.Proof.OpenersInv
/-! # Graupel by turns: each move of the game with masks drawn first is a move of the caller on the box -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Threshold Common.Hop
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
  {g : (c : Sealed.Cell (box F Z C)) → c.Ans _} {guard : Bool} {ω : (box F Z C).Ω} {b : List Name}
  {p held} {s : Party → State E} {u : Hid} {i : Party} {r : ℕ}

theorem late_open (nm) : (u.late nm).Open C = u.Open C := rfl
theorem fill_secrets (nm) (s : State E) : (fill nm s).secrets = s.secrets := rfl
theorem tied_answer (h : Inv C p held s u b) (z) :
    Tied (fun a y => a.1 = y.1.1 ∧ a.2 = y.1.2.late (names g) ∧ Inv C p held s y.1.2 y.2)
      (fixed (pull g) (Late.answer F C z (fun j => fill (names g) (s j)) (u.late (names g)))) (run g guard ω (answer F Z C z s u) b) := by
  have plain {β : Type} {q : Here β} (k : Quiet q) : Tied (fun a y => a.1 = y.1.1 ∧ a.2 = y.1.2.late (names g) ∧ Inv C p held s y.1.2 y.2)
      (fixed (pull g) ((·, u.late (names g)) <$> q)) (run g guard ω ((·, u) <$> up q) b) := by
    rw [fixed_map, k.left, run_map, k.right, PMF.pure_map, PMF.pure_map]; exact .pure ⟨rfl, rfl, h⟩
  rcases z with z | q
  · exact plain (quiet_ora z)
  rw [Late.answer, answer]
  dsimp only [late_open, fill_secrets]
  by_cases ok : q.session.party ∉ C ∧ u.Open C (s q.session.party).secrets.handle q.session
  swap; · rw [if_neg ok]; erw [if_neg ok]; exact plain (quiet_own _)
  rw [if_pos ok]; erw [if_pos ok]
  rw [fixed_next (quiet_keys ..).left, run_next (quiet_keys ..).right]
  split_ifs
  rotate_right; · exact plain (quiet_own _)
  all_goals rw [fixed_map, (quiet_own _).left, PMF.pure_map, run_next (quiet_own _).right]
  all_goals have opened := h.secrets _ ▸ ok.2
  all_goals have more {b'} (k : Inv C p held s u b') : Inv C p held s { u with touched := (q.session, q.attempt) :: u.touched } b' :=
    { k with touched := fun x a m => (List.mem_cons.1 m).elim (fun e => by cases e; exact .inl opened) (k.touched x a) }
  · next f =>
    rw [run_next (run_piece _)]
    exact .pure ⟨congrArg (xor _) (if_pos f), rfl, more (h.shows fun n m => (List.mem_cons.1 m).symm.imp_right fun e =>
      by subst e; exact ⟨_, h.flips _ _ f, opened⟩)⟩
  · next f => exact .pure ⟨congrArg (xor _) (if_neg f), rfl, more h⟩

/-- The message is the same, the state is the filled one, and the invariant holds. -/
def After (g : (c : Sealed.Cell (box F Z C)) → c.Ans _) (p : Party → Secrets) (s : Party → State E) (i : Party)
    (a : (Output × State E) × Late) (y : ((Output × State E) × Hid) × List Name) : Prop :=
  a.1.1 = y.1.1.1 ∧ a.1.2 = fill (names g) y.1.1.2 ∧ a.2 = y.1.2.late (names g) ∧ ∃ held, Inv C p held (update s i y.1.1.2) y.1.2 y.2
theorem Inv.stay (h : Inv C p held s u b) (y : Output) :
    After g p s i ((y, fill (names g) (s i)), u.late (names g)) (((y, s i), u), b) := ⟨rfl, rfl, rfl, held, h.keeps .refl⟩

theorem tied_approval (h : Inv C p held s u b) (S rid D msg) : Tied (After g p s i)
    (fixed (pull g) (Late.act F Z C guard r (.approval S rid D msg) (fill (names g) (s i)) (u.late (names g))))
    (run g guard ω (act F Z C r (.approval S rid D msg) (s i) u) b) := by
  rw [Late.act, act, Late.approval, Late.approval]
  dsimp only [fill_secrets]
  by_cases ok : Z.Approves (s i).secrets.id S D
  swap; · rw [if_neg ok]; erw [if_neg ok]; exact .pure (h.stay _)
  have q (μ) := quiet_among (F := F) (C := C) (p := (s i).secrets) D fun j => quiet_approval (s i).secrets rid S μ j j
  rw [if_pos ok]; erw [if_pos ok]
  rw [fixed_map, run_map, ((quiet_digest ..).bind fun μ => (q μ).bind fun _ => .pure _).right,
    Quiet.left ((quiet_digest ..).bind fun μ => (q μ).bind fun _ => .pure _), PMF.pure_map, PMF.pure_map]
  simp only [eval_bind, eval_pure]
  exact .pure ⟨rfl, rfl, rfl, held, (h.keeps .refl).sends (List.subset_append_right ..)⟩

theorem fillRun_idle {nm} {y : Run E} (h : fillRun nm i y = .idle) : y = .idle := by cases y <;> first | rfl | cases h
theorem tied_opening (h : Inv C p held s u b) {s₀ : State E} (hs : s s₀.secrets.id = s₀) (S rid I msg) : Tied (After g p s s₀.secrets.id)
    (fixed (pull g) (Late.act F Z C guard r (.opening S rid I msg) (fill (names g) s₀) (u.late (names g))))
    (run g guard ω (act F Z C r (.opening S rid I msg) s₀ u) b) := by
  have stay (y) : After g p s s₀.secrets.id ((y, fill (names g) s₀), u.late (names g)) (((y, s₀), u), b) := by
    have := h.stay (g := g) (i := s₀.secrets.id) y; rwa [hs] at this
  rw [Late.act, act]
  by_cases ready : ∃ t view x kept, s₀.run r = .idle ∧ s₀.batch rid = some (.ready t view x kept)
  swap
  · have e : Late.opening F Z C r S rid I msg (fill (names g) s₀) (u.late (names g)) =
        pure ((.other .refused, fill (names g) s₀), u.late (names g), none) := by
      unfold Late.opening; split
      · next h1 h2 =>
        refine (ready ?_).elim
        obtain ⟨y, e, e'⟩ := Option.map_eq_some_iff.1 h2
        cases y <;> cases e'
        exact ⟨_, _, _, _, fillRun_idle h1, e⟩
      · rfl
    have e' : opens F Z C r S rid I msg s₀ u = pure ((.other .refused, s₀), u) := by
      unfold opens; split
      · next h1 h2 => exact (ready ⟨_, _, _, _, h1, h2⟩).elim
      · rfl
    rw [e, e']; exact .pure (stay _)
  obtain ⟨t, view, x, kept, idle, batch⟩ := ready
  have idle' : (fill (names g) s₀).run r = .idle := congrArg (fillRun _ _) idle
  have batch' : (fill (names g) s₀).batch rid = some (.ready t view x fun a => (kept a).map (named (names g) s₀.secrets.id rid a)) := by
    exact congrArg (Option.map _) batch
  simp only [Late.opening, opens, idle, batch, idle', batch']
  dsimp only [fill_secrets]
  have same : Z.Opens S t.signers I (fun a => (kept a).map (named (names g) s₀.secrets.id rid a)) ↔ Z.Opens S t.signers I kept := by
    simp only [Sizes.Opens, Option.isSome_map]
  by_cases ok : Z.Opens S t.signers I kept
  swap; · rw [if_neg ok, if_neg (mt same.1 ok)]; exact .pure (stay _)
  rw [if_pos ok, if_pos (same.2 ok), fixed_map, fixed_next (quiet_digest ..).left, run_next (quiet_digest ..).right,
    fixed_next (quiet_among _ fun _ => quiet_gate ..).left, run_next (quiet_among _ fun _ => quiet_gate ..).right]
  generalize Hop.eval (pull g) (digest _ _ msg) = μ
  generalize Hop.eval (pull g) ((among (t.signers.erase s₀.secrets.id) _).via _) = others
  set session : Session := ⟨F.hash (.request view I (code S ++ μ)), s₀.secrets.id, rid, t.signers, S, μ⟩
  obtain ⟨f, b', e, val, mem⟩ := run_reveal (g := g) (guard := guard) (ω := ω)
    ((I.filter fun a => (session, a) ∈ u.touched).toList.map (s₀.secrets.id, rid, ·)) b
  have quiet {β : Type} (L : Attempt → Option β) (φ : Attempt → β → Opener → Option Opener) :
      Quiet (each 56 fun a => (L a).elim (pure none) fun k => φ a k <$> ownCell (.own session a)) :=
    .each fun a => by cases L a; exacts [.pure _, (quiet_own _).map _]
  rw [run_next e, run_next (quiet _ _).right, fixed_next (quiet _ _).left, fixed_pure, PMF.pure_map, run_pure]
  refine .pure ⟨?_, ?_, congrArg (Late.mk _ _ _) (late_flips _ session I ok.2.2.2), _, h.opens hs batch ok.2.2.1 ok.2.2.2
    (List.subset_append_right ..) rfl fun n m => ((mem n).1 m).symm.imp_right fun m => ?_⟩
  rotate_right
  · obtain ⟨a, k, e⟩ := List.mem_map.1 m
    exact ⟨a, (mem_filter.1 (mem_toList.1 k)).1, (mem_filter.1 (mem_toList.1 k)).2, e⟩
  · refine congrArg (Output.openers _ _ · _) ?_
    rw [eval_each, eval_each]
    funext a
    by_cases m : a ∈ I
    swap; · simp only [m, if_false]; rfl
    obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 (ok.2.2.2 a m)
    simp only [m, if_true, ek, Option.map_some, Option.elim_some, eval_map]
    refine congrArg some (ite_congr rfl (fun v => ?_) fun _ => rfl)
    rw [val _ (List.mem_map.2 ⟨a, mem_toList.2 (mem_filter.2 ⟨m, v⟩), rfl⟩)]; rfl
  · rw [fill_store, fill_put]
    refine congrArg₂ (fun y z => State.store (State.put _ r (.opened t rid _ μ x y)) rid (.ready t view x z)) (funext fun a => ?_)
      (funext fun a => ?_) <;> beta_reduce <;> split_ifs <;> simp [State.put]

theorem tied_plain {s₁ : State E} {x} (k : Keeps (s i) s₁) (fl : fill (names g) s₁ = fill (names g) (s i))
    (pl : Plain s₁ r x) (same : fillRun (names g) s₁.secrets.id (s₁.run r) = s₁.run r) {b'} (h' : Inv C p held s u b') : Tied (After g p s i)
    (fixed (pull g) ((·, u.late (names g)) <$> (step Z (fill (names g) (s i)) r (.other x)).via (answers F C true (s i).secrets)))
    ((run g guard ω (usual F Z C false r x s₁) b').map fun y => ((y.1, u), y.2)) := by
  have no : ∀ S rid I m, x ≠ .sign S rid I m := by rintro _ _ _ _ rfl; exact pl
  rw [fixed_map, fixed_other, ← fl, step_fill pl same, fixed_map, run_usual, only_same (only_step pl) fun c n => olds_same false _ c n nofun,
    k.secrets]
  refine ⟨fun y => ((y.1.1.1, fill (names g) y.1.1.2), u.late (names g)), by simp only [PMF.map_comp]; rfl, fun y m => ?_⟩
  rw [PMF.map_comp] at m
  obtain ⟨z, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  have k' := mem_fixed (keeps_step no) _ z m'
  exact ⟨rfl, rfl, rfl, held, h'.keeps (k.trans k')⟩
theorem tied_commit (h : Inv C p held s u b) (hi : i ∉ C) {t string tid own L} (e : (s i).run r = .coinOpened t string tid own L) (o) :
    Tied (After g p s i) (fixed (pull g) ((·, u.late (names g)) <$>
      (step Z (fill (names g) (s i)) r (.other (.coinOpeners o))).via (answers F C true (s i).secrets)))
    ((run g guard ω (usual F Z C true r (.coinOpeners o) (s i)) b).map fun y => ((y.1, u), y.2)) := by
  have id : (s i).secrets.id ∉ C := by rwa [h.secrets, h.ids]
  have k := mem_fixed (keeps_step (s := s i) (r := r) (x := .coinOpeners o) nofun) (olds F C (seen g true) (s i).secrets) _
    (by rw [fixed_eval _ (noDraw_commit e o)]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  rw [fixed_map, fixed_other, run_usual, fixed_eval _ (noDraw_commit e o),
    fixed_eval _ (noDraw_commit (s := fill _ _) (congrArg (fillRun _ _) e) o), (commits id).step e o]
  simp only [PMF.pure_map]
  exact .pure ⟨rfl, rfl, rfl, held, h.keeps k⟩
/-- A list that lacks one of the party's own openers fails like the empty list. -/
theorem step_fails {s : State E} {t rid v μ x kept a k} {o : Attempt → ByParty Opener} (e : s.run r = .opened t rid v μ x kept)
    (m : kept a = some k) (no : o a s.secrets.id ≠ some k.opener) :
    Graupel.step s r (.openers o) = if s.Alive rid then pure (.dropped, (s.put r .idle).store rid .dropped) else pure (.refused, s) := by
  unfold Graupel.step
  simp only [e]
  by_cases al : s.Alive rid
  · rw [if_neg (not_not.2 al), if_pos fun w => no ((w a).2 k m), if_pos al]
  · rw [if_pos al, if_neg al]
theorem tied_empty (h : Inv C p held s u b) {t rid v μ x kept} (e : (s i).run r = .opened t rid v μ x kept) {o a b'}
    (m : (kept a).isSome) (no : o a i ≠ some (names g (i, rid, a))) (h' : Inv C p held s u b') : Tied (After g p s i)
    (fixed (pull g) ((·, u.late (names g)) <$> (step Z (fill (names g) (s i)) r (.other (.openers o))).via (answers F C true (s i).secrets)))
    ((run g guard ω (usual F Z C false r (.openers fun _ _ => none) (s i)) b').map fun y => ((y.1, u), y.2)) := by
  have id : (s i).secrets.id = i := by rw [h.secrets, h.ids]
  obtain ⟨k, m⟩ := Option.isSome_iff_exists.1 m
  rw [fixed_map, fixed_other, run_usual, step_fails e m (by simp), step_fails (s := fill _ _) (congrArg (fillRun _ _) e)
    (congrArg (Option.map _) m) (by rwa [fill_secrets, id]), fill_alive]
  split_ifs <;> simp only [fixed_pure, PMF.pure_map]
  · exact .pure ⟨rfl, by rw [fill_store, fill_put]; rfl, rfl, held, h'.keeps (.drop _)⟩
  · exact .pure ⟨rfl, rfl, rfl, held, h'.keeps .refl⟩
theorem tied_dressed (h : Inv C p held s u b) {t rid v μ x kept} (e : (s i).run r = .opened t rid v μ x kept) {o b'}
    (ok : ∀ a, (kept a).isSome → (o a i).getD 0 = names g (i, rid, a)) (h' : Inv C p held s u b') : Tied (After g p s i)
    (fixed (pull g) ((·, u.late (names g)) <$> (step Z (fill (names g) (s i)) r (.other (.openers o))).via (answers F C true (s i).secrets)))
    ((run g guard ω (usual F Z C false r (.openers o) (dressed (s i) r none (.openers o))) b').map fun y => ((y.1, u), y.2)) := by
  have id : (s i).secrets.id = i := by rw [h.secrets, h.ids]
  have d : dressed (s i) r none (.openers o) = (s i).put r (fillRun (names g) (s i).secrets.id ((s i).run r)) := by
    simp only [dressed, e, fillRun, id, Option.getD_none]
    refine congrArg (fun k => State.put _ r (.opened t rid v μ x k)) (funext fun a => ?_)
    cases w : kept a
    · rfl
    · exact congrArg some (by rw [ok a (by rw [w]; rfl)]; rfl)
  have twice : fillRun (names g) (s i).secrets.id (fillRun (names g) (s i).secrets.id ((s i).run r)) =
      fillRun (names g) (s i).secrets.id ((s i).run r) := by
    rw [e]; refine congrArg (Run.opened t rid v μ x) (funext fun a => ?_)
    beta_reduce; cases kept a <;> rfl
  rw [d]
  refine tied_plain (s₁ := (s i).put r _) (x := .openers o) ⟨rfl, fun _ _ => _root_.id, fun r' _ _ _ _ _ _ w => ?_⟩ ?_ trivial ?_ h'
  · by_cases c : r' = r
    · subst c
      have w := (update_self r' _ (s i).run).symm.trans w
      rw [e] at w; cases w
      exact ⟨_, e, fun a => (Option.isSome_map ..).symm⟩
    · exact ⟨_, (update_of_ne c ..).symm.trans w, fun _ => rfl⟩
  · rw [fill_put, twice]; exact congrArg (State.mk _ · _) (update_eq_self r _)
  · rw [show (State.put (s i) r _).run r = _ from update_self ..]; exact twice
theorem tied_other (h : Inv C p held s u b) (hi : i ∉ C) {x} (no : NoSign x) : Tied (After g p s i)
    (fixed (pull g) (Late.act F Z C guard r (.other x) (fill (names g) (s i)) (u.late (names g))))
    (run g guard ω (act F Z C r (.other x) (s i) u) b) := by
  have id : (s i).secrets.id = i := by rw [h.secrets, h.ids]
  unfold act
  dsimp only
  rw [Late.act, run_map, fill_secrets]
  generalize hx : (if guard = true then (u.late (names g)).guarded C (fill (names g) (s i)) r x else x) = x'
  split
  · next t rid v μ y kept o e =>
    obtain ⟨⟨a, some⟩, hold⟩ := h.runs i r _ _ _ _ _ _ e
    have e' : (fill (names g) (s i)).run r = _ := congrArg (fillRun _ _) e
    have wrong {b'} (h' : Inv C p held s u b') (w : ¬ ∀ a, (kept a).isSome → (o a i).getD 0 = names g (i, rid, a)) :=
      let ⟨a, w⟩ := not_forall.1 w
      tied_empty (g := g) (guard := guard) (ω := ω) h e (o := o) (Classical.not_imp.1 w).1
        (fun c => (Classical.not_imp.1 w).2 (by rw [c]; rfl)) h'
    simp only [Late.guarded, e', fillRun, fill_secrets, id] at hx
    simp only [id]
    by_cases op : u.Open C (s i).secrets.handle ⟨v, i, rid, t.signers, u.signers i r, μ⟩
    · obtain ⟨f, b', run, val, mem⟩ := run_reveal (g := g) (guard := guard) (ω := ω)
        ((univ.filter fun a => (kept a).isSome).toList.map (i, rid, ·)) b
      have h' : Inv C p held s u b' := h.shows fun n m => ((mem n).1 m).symm.imp_right fun m => by
        obtain ⟨a, k, rfl⟩ := List.mem_map.1 m
        exact ⟨_, hold a (mem_filter.1 (mem_toList.1 k)).2, h.secrets i ▸ op⟩
      have same : (∀ a, (kept a).isSome → (o a i).getD 0 = f (i, rid, a)) ↔ ∀ a, (kept a).isSome → (o a i).getD 0 = names g (i, rid, a) :=
        forall₂_congr fun a m => by rw [val _ (List.mem_map.2 ⟨a, mem_toList.2 (mem_filter.2 ⟨mem_univ _, m⟩), rfl⟩)]
      erw [if_pos op, ite_self] at hx
      subst hx
      rw [if_pos op, run_next ((run_map ..).trans (by rw [run, PMF.pure_map]))]
      split_ifs with ok
      exacts [tied_dressed h e (same.1 ok) h', wrong h' (mt same.2 ok)]
    · erw [if_neg op] at hx
      subst hx
      rw [if_neg op, run_next (run_tests ..)]
      cases guard
      · simp only [Bool.false_eq_true, false_imp_iff, true_and, if_false]
        split_ifs with ok
        exacts [tied_dressed h e ok h, wrong h ok]
      · rw [if_pos rfl, if_neg fun ok => op ?_]
        · exact tied_empty h e some (by simp) h
        obtain ⟨z, c, w⟩ := h.shown _ ((ok a some).1 rfl)
        cases (hold a some).symm.trans c
        exact h.secrets i ▸ w
  · next t string tid own L o e =>
    have e' : (fill (names g) (s i)).run r = _ := congrArg (fillRun _ _) e
    simp only [Late.guarded, e', fillRun, ite_self] at hx
    subst hx
    exact tied_commit h hi e o
  · next x _ _ n₁ n₂ =>
    have gd : (u.late (names g)).guarded C (fill (names g) (s i)) r x = x := by
      unfold Late.guarded; split
      · next e =>
        have : ∃ t rid v μ y kept, (s i).run r = .opened t rid v μ y kept := by
          change fillRun _ _ _ = _ at e
          cases w : (s i).run r <;> rw [w] at e <;> cases e
          exact ⟨_, _, _, _, _, _, rfl⟩
        obtain ⟨_, _, _, _, _, _, w⟩ := this
        exact (n₁ _ _ _ _ _ _ _ w rfl).elim
      · rfl
    rw [gd, ite_self] at hx
    subst hx
    have pl : Plain (s i) r x := by
      cases x <;> first | trivial | exact no | exact fun _ _ _ _ _ e => n₂ _ _ _ _ _ _ e rfl
    by_cases same : fillRun (names g) (s i).secrets.id ((s i).run r) = (s i).run r
    · exact tied_plain .refl rfl pl same h
    · have : ∃ t rid v μ y kept, (s i).run r = .opened t rid v μ y kept := by
        cases w : (s i).run r <;> rw [w] at same <;> first | exact (same rfl).elim | exact ⟨_, _, _, _, _, _, rfl⟩
      obtain ⟨t, rid, v, μ, y, kept, e⟩ := this
      have refuse {s' : State E} {k} (e' : s'.run r = .opened t rid v μ y k) : Graupel.step s' r x = pure (.refused, s') := by
        unfold Graupel.step
        simp only [e']
        cases x <;> first | rfl | exact (n₁ _ _ _ _ _ _ _ e rfl).elim
      rw [fixed_map, fixed_other, run_usual, refuse e, refuse (s' := fill _ _) (congrArg (fillRun _ _) e)]
      simp only [fixed_pure, PMF.pure_map]
      exact .pure (h.stay _)
end Graupel.Turns.Crew.Hidden
