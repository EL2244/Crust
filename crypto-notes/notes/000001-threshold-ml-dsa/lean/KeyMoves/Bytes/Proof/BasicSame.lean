import KeyMoves.Bytes.Proof.BasicKit

/-! # Bytes and symbols: the acts that call no oracle -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
set_option linter.unusedVariables false
open Case hiding str bits value run Key Word Run
variable {T : Sorts} {F : Frame T} (X : Case F) (C : Picks (On T)) (i : Bool)

theorem degree_eq {X : Case F} {b} {g g' : Birth (On T)} (h : X.Stays b (·.birth X.G g) g') (f : X.Fine b) : g'.degree X.G.D = g.degree F.design := by
  obtain ⟨a, c, d, e, -⟩ := birth_fields h f
  simp only [Birth.degree, a, c, d, e, Scene.com_forest, Scene.com_f]
theorem step_bear (g b key) : X.StepOk C i (.bear g b key) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base kept => by
  have e := kept.birth
  simp only [KeyMoves.step, bear, Book.act, val_bind, val_guard, val_pure]
  refine rel_guard (by rw [rel_isNone (base.rel.births g), degree_eq e base.fine]; rfl) fun _ _ => .some ⟨rfl, ?_, rfl, rfl⟩
  exact { base.rel with births := rel_update base.rel.births (.some e) }
theorem step_takeGenesis (p) : X.StepOk C i (.takeGenesis p) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base _ => by
  have l := base.rel.place p
  simp only [KeyMoves.step, takeGenesis, Book.act, val_bind, val_guard, val_pure, val_some?, val_ite]
  refine rel_bind (base.rel.gens _) fun G G' _ _ e => ?_
  obtain ⟨key, profile, first, kid⟩ := genesis_fields e base.fine
  have held := l.firsts.rel _ _ kid
  refine rel_guard (by rw [rel_isNone l.gen, profile]; rfl) fun _ _ => ?_
  have c : ((s'.place p).seat.map (·.1) = some G'.first ∨ (X.G.D.home p).2 = 0 ∨ ((s'.place p).firsts G'.kid).isSome = true) ↔
      ((s.place p).seat.map (·.1) = some G.first ∨ (F.design.home p).2 = 0 ∨ ((s.place p).firsts G.kid).isSome = true) := by
    rw [rel_isSome held, l.seat, first]
    refine or_congr_left ?_
    cases (s.place p).seat <;> simp [X.G.com_inj.eq_iff]
  by_cases a : (s.place p).seat.map (·.1) = some G.first ∨ (F.design.home p).2 = 0 ∨ ((s.place p).firsts G.kid).isSome = true
  · rw [if_pos a, if_pos (c.2 a)]
    have seat : Option.Rel (fun a c => c = (X.G.com a.1, a.2)) (s.place p).seat (s'.place p).seat := by
      rw [l.seat]; cases (s.place p).seat; exacts [.none, .some rfl]
    refine rel_bind seat fun ⟨K, j⟩ _ _ _ q => rel_bind held fun y y' _ _ q' => ?_
    subst q q'
    refine rel_guard (by rw [first, key, X.G.com_inj.eq_iff]) fun _ _ => .some ⟨rfl, ?_, rfl, rfl⟩
    refine { base.rel with place := (base.rel.put ?_).place }
    exact { l with gen := .some e, firsts := .none, rows := .cons ⟨kid, rfl, .none⟩ .nil }
  · rw [if_neg a, if_neg (mt c.1 a)]
    exact .some ⟨rfl, base.rel.put { l with gen := .some e, firsts := .none }, rfl, rfl⟩
theorem step_dropSetup (p d) : X.StepOk C i (.dropSetup p d) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base kept => by
  have l := base.rel.place p; have e := kept.name; have f := base.fine
  simp only [KeyMoves.step, dropSetup, Book.act, val_bind, val_pure]
  refine rel_bind (seat_rel base.rel) fun _ _ _ _ _ => .some ⟨rfl, base.rel.put { l with
    setups := l.setups.update f e .none, works := l.works.filter fun _ _ _ q => by simp [q.1.iff e f], salt := ?_
    loads := l.loads.filter fun _ _ _ q => by simp [Name.iff (fun c a g => congrArg (·.su) (q.1 c a g)) e f] }, rfl, rfl⟩
  have := l.salt
  generalize (s.place p).salt = x, (s'.place p).salt = y at this
  cases this with
  | none => exact .none
  | some q => simp only [Option.filter_some, ne_eq, q.2.2.iff e f]; split; exacts [.some q, .none]
theorem step_grow (σ x) : X.StepOk C i (.grow σ x) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base _ =>
  .some ⟨rfl, { base.rel with
    chain := fun τ => by
      by_cases e : τ = σ
      · subst e; simp [base.rel.chain]
      · simp [e, base.rel.chain] }, rfl, rfl⟩
theorem step_see (p n) : X.StepOk C i (.see p n) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base _ => by
  have l := base.rel.place p
  simp only [KeyMoves.step, see, Book.act, val_bind, val_guard, val_pure]
  exact rel_guard (by rw [l.view, base.rel.chain, List.length_map]; rfl) fun _ _ => .some ⟨rfl, base.rel.put { l with view := rfl }, rfl, rfl⟩
theorem voters_com (G : Scene F) (K : Com (On T)) (l : List (Block (On T))) : voters (G.com K) (l.map G.block) = (voters K l).map G.com := by
  induction l generalizing K with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, voters, ← ih]; cases x <;> rfl
theorem idxOf_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (h : Injective f) (a : α) (l : List α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases e : x = a <;> simp [e, h.eq_iff, ih]
theorem claim_iff {X : Case F} {b : Book F} {l l' : List (Com (On T) × ℕ × ℕ × ℕ)} (h : List.Forall₂ (fun y y' => y'.1 = X.G.com y.1 ∧ y'.2.1 = y.2.1 ∧
    X.Name b y.2.2.1 y'.2.2.1 ∧ y'.2.2.2 = y.2.2.2) l l') (f : X.Fine b) {K j d n g} (e : X.Name b d n) : (K, j, d, g) ∈ l ↔ (X.G.com K, j, n, g) ∈ l' := by
  induction h with
  | nil => simp
  | @cons y y' _ _ r _ ih =>
    obtain ⟨K₁, j₁, d₁, g₁⟩ := y; obtain ⟨K₂, j₂, n₂, g₂⟩ := y'
    dsimp only at r
    obtain ⟨rfl, rfl, a, rfl⟩ := r
    simp only [List.mem_cons, ih, Prod.mk.injEq, X.G.com_inj.eq_iff, e.iff a f]
theorem step_erase (p K R Q) : X.StepOk C i (.erase p K R Q) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base kept => by
  have l := base.rel.place p; have e := kept.name; have f := base.fine
  simp only [KeyMoves.step, KeyMoves.erase, Book.act, val_bind, val_guard, val_pure]
  refine rel_bind (member_rel base.rel) fun ⟨K₁, j, G⟩ ⟨K₂, j', G'⟩ _ _ q => ?_
  obtain ⟨rfl, -, -, q⟩ := q
  obtain ⟨key, -, first, -⟩ := genesis_fields q f
  refine rel_guard ?_ fun _ _ => .some ⟨rfl, ?_, rfl, rfl⟩
  · dsimp only at key first ⊢
    simp only [After, first, key, base.rel.chain, Scene.com_setting, l.view, ← List.map_take, voters_com, idxOf_map X.G.com_inj, List.mem_map_of_injective X.G.com_inj,
      X.G.com_ok, Scene.com_threshold, claim_iff l.claims f e]
  · refine { base.rel with place := (base.rel.put ?_).place, triggers := by simp [base.rel.triggers] }
    exact ⟨l.seat, l.gen, rfl, l.count, l.view, fun _ _ => rfl, fun _ => .none, .none, .nil, .none, .none, .none, .none, fun _ => .none, .nil, fun _ => .none, nofun⟩
theorem step_restart (p) : X.StepOk C i (.restart p) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base _ =>
  .some ⟨rfl, base.rel.put { base.rel.place p with
    kept := fun _ _ => rfl, runs := fun _ => .none, salt := .none, loads := .none, asked := fun _ => .none, cells := fun _ => .none, caps := nofun }, rfl, rfl⟩
theorem step_lose (p R) : X.StepOk C i (.lose p R) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base kept => by
  have l := base.rel.place p; have e := kept.name; have f := base.fine
  simp only [KeyMoves.step, lose, Book.act, val_bind, val_guard, val_pure]
  refine rel_guard (by rw [l.gone, rel_isSome (lookup_rel l.rows f e), rel_isSome (l.firsts.rel _ _ e)]) fun _ _ =>
    .some ⟨rfl, { base.rel with place := (base.rel.put ?_).place, lost := congrArg (p :: ·) base.rel.lost }, rfl, rfl⟩
  exact { l with rows := forall₂_filter l.rows fun _ _ q => by simp [q.1.iff e f], firsts := l.firsts.update f e .none }
theorem step_point (p R) : X.StepOk C i (.point p R) := .same rfl rfl (fun _ _ _ => rfl) fun k u s s' tr b₀ base kept => by
  simp only [KeyMoves.step, Book.act, val_bind, val_pure, val_some?]
  exact rel_bind (member_rel base.rel) fun _ _ _ _ _ => rel_bind (lookup_rel (base.rel.place p).rows base.fine kept.name) fun _ _ _ _ q =>
    .some ⟨by rw [q.1], base.rel, rfl, rfl⟩

end KeyMoves.Bytes
