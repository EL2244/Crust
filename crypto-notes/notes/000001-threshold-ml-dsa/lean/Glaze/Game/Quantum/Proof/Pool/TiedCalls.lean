import Glaze.Game.Quantum.Proof.Pool.TiedEval
/-! # Steps of parties on both sides, and what all steps of a pool share -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (Stays coin sec toss oracle mid pooling completing)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}

/-! ## Logs -/
theorem Agree.refl (w : Log (scheme₂ Γ)) : Agree w w := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Agree.trans {w w' w'' : Log (scheme₂ Γ)} (a : Agree w w') (b : Agree w' w'') : Agree w w'' :=
  ⟨b.pub.trans a.pub, b.started.trans a.started, b.corrupt.trans a.corrupt, b.noted.trans a.noted, b.joins.trans a.joins, b.answers.trans a.answers⟩
theorem Agree.symm {w w' : Log (scheme₂ Γ)} (a : Agree w w') : Agree w' w :=
  ⟨a.pub.symm, a.started.symm, a.corrupt.symm, a.noted.symm, a.joins.symm, a.answers.symm⟩
theorem noted_add (w : Log (scheme₂ Γ)) (x y) : (w.add (.step i run x y [])).Noted = w.Noted := by
  funext j r n
  simp only [Log.Noted, Log.add, List.mem_cons, eq_iff_iff]
  refine ⟨fun ⟨x, o, m, h, e⟩ => ⟨x, o, m, h.resolve_left fun h => ?_, e⟩, fun ⟨x, o, m, h, e⟩ => ⟨x, o, m, .inr h, e⟩⟩
  cases h; cases e
theorem corrupt_add (w : Log (scheme₂ Γ)) (x y n) : (w.add (.step i run x y n)).Corrupt = w.Corrupt := by
  funext j; simp [Log.Corrupt, Log.add]
/-- Steps 2 to 7 of a pool leave no trace that the rules read. -/
theorem Agree.pool (w : Log (scheme₂ Γ)) {x : In₂ Γ} (e : poolOf x = some id) (y) : Agree w (w.add (.step i run (.inr x) y [])) :=
  ⟨rfl, by funext j r t; simp [Log.Started, Log.add], corrupt_add .., noted_add .., (by cases x <;> first | rfl | cases e), (by cases x <;> first | rfl | cases e)⟩
/-- One step on both sides, where both answers are responses or equal. -/
theorem Agree.step {w w' : Log (scheme₂ Γ)} (a : Agree w w') (x) {y y' : Said₂ Γ} (e : y' = y ∨ ∃ z z', y = .inner (.response z) ∧ y' = .inner (.response z')) :
    Agree (w.add (.step i run x y [])) (w'.add (.step i run x y' [])) := by
  refine ⟨a.pub, ?_, by rw [corrupt_add, corrupt_add, a.corrupt], by rw [noted_add, noted_add, a.noted], ?_, ?_⟩
  · funext j r t
    have := congrFun (congrFun (congrFun a.started j) r) t
    simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq, eq_iff_iff] at this ⊢
    simp [this]
  · have := a.joins
    unfold joinsOf at this ⊢
    rcases x with t | x
    · exact this
    · cases x <;> first | exact this | exact congrArg (List.cons _) this
  · have := a.answers
    unfold answersOf at this ⊢
    simp only [Log.add, List.filterMap_cons, this]
    rcases e with rfl | ⟨z, z', rfl, rfl⟩
    · rfl
    · rcases x with t | x
      · rfl
      · cases x <;> rfl
theorem Agree.allows {w w' : Log (scheme₂ Γ)} (a : Agree w w') (x) : (model₂ Γ Qa Qs Qr).allows w' i run x ↔ (model₂ Γ Qa Qs Qr).allows w i run x := by
  rcases x with t | x
  · rfl
  · cases x
    case pool1 id S B => show (∑ p ∈ insert (id, B) (joinsOf w').toFinset, _ ≤ _ ∧ (joinsOf w').length < _) ↔ _; rw [a.joins]; rfl
    case answer id b r => show #(insert (id, b) (answersOf w').toFinset) ≤ _ ↔ _; rw [a.answers]; rfl
    all_goals rfl
variable (C Qa Qs Qr) in
/-- The game takes the step. -/
def Takes (w : Log (scheme₂ Γ)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) : Prop :=
  i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)
theorem Agree.takes {w w' : Log (scheme₂ Γ)} (a : Agree w w') (x) : Takes C Qa Qs Qr w' i run x ↔ Takes C Qa Qs Qr w i run x := by
  rw [Takes, Takes, a.allows, a.started]
theorem takes_pool {w : Log (scheme₂ Γ)} {x : In₂ Γ} (e : poolOf x = some id) : Takes C Qa Qs Qr w i run (.inr x) ↔ i ∉ C :=
  ⟨(·.1), fun h => ⟨h, (by cases x <;> first | trivial | cases e), by simp⟩⟩

/-! ## Steps -/
theorem law_stepL {σ : Type} (h : Host (Mid Γ ⊕ Bytes) (Two Mid.Ans fun _ => Out) σ) (x) (w) (s : σ) :
    lawWith h (calling C Qa Qs Qr k (.step i run x) w) s = if Takes C Qa Qs Qr w.1 i run x then (lawWith h (Hybrid.stepping k i run x (w.2 i)) s).map fun r =>
      ((some (r.1.1, []), w.1.add (.step i run x r.1.1 []), update w.2 i r.1.2), r.2) else .pure ((none, w), s) := by
  rw [calling]; unfold Takes
  split_ifs
  exacts [lawWith_map .., rfl]
theorem law_stepR (x) (s : Hall Γ) : lawWith (deskR g C K k D Qa Qs Qr) (outside (.step i run x)) (d, s, ()) =
    if Takes C Qa Qs Qr s.1.1 i run x then (lawWith (topR g C K Qa Qr) (Hybrid.stepping k i run x (s.1.2 i)) (s.2, ())).map fun r =>
      (some (r.1.1, []), d, ((s.1.1.add (.step i run x r.1.1 []), update s.1.2 i r.1.2), r.2.1), ()) else .pure (none, d, s, ()) := by
  rw [law_outside, law_stepL]
  split_ifs
  exacts [PMF.map_comp .., PMF.pure_map ..]
/-- The part of a step that calls the pool. -/
def poolPart (k : Public) (i : Party Γ.ρ) (id : B32) (x : In₂ Γ) (s : Hybrid.Own Γ) : Hybrid.Top Γ (Said₂ Γ × Hybrid.Own Γ) := do
  if (← mid (.look i id)) = none then pure (.inner .refused, s) else
    (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← Hybrid.hash k.pk.encode)) id x)
theorem stepping_pool {x : In₂ Γ} (e : poolOf x = some id) (n7 : ∀ y, x ≠ .pool7 id y) (s) : Hybrid.stepping k i run (.inr x) s = poolPart k i id x s := by
  cases x <;> cases e <;> first | rfl | exact (n7 _ rfl).elim
theorem stepping_pool7 (y s) : Hybrid.stepping k i run (.inr (.pool7 id y)) s = poolPart k i id (.pool7 id y) s >>= fun _ =>
    (fun r => (Said₂.inner r.1, r.2)) <$> Hybrid.within k i run (fun _ => none) (.inr (.ready id)) s := rfl
/-- Calls that the left side passes to the upper layer as they are. -/
theorem law_plainL {x : Mid Γ} (e : ∀ s, (kit₂ (V := V) C).middle C Qa Qr (.inl x) s = (kit₂ C).through C Qa Qr 0 x s) (s : Under Γ) :
    lawWith (topL g C D Qa Qr) (mid x) (s, d, ()) = (lawWith (lowL g C D 0) (upper C Qa Qr x s.1) (s.2.1, s.2.2, d, ())).map fun r =>
      (r.1.1, (r.1.2, r.2.1, r.2.2.1), r.2.2.2) := by rw [law_midL, e, law_through, PMF.map_comp]; rfl
theorem law_seatL (s : Under Γ) : lawWith (topL g C D Qa Qr) (mid (.look i id)) (s, d, ()) =
    .pure ((s.1.seats i id).map fun p => (p.set, p.own), s, d, ()) := by rw [law_plainL fun _ => rfl, upper, lawWith_pure, PMF.pure_map]
theorem law_seatR (t : Over Γ) : lawWith (topR g C K Qa Qr) (mid (.look i id)) (t, ()) = .pure ((t.1.seats i id).map fun p => (p.set, p.own), t, ()) := by
  rw [law_midR, upper, lawWith_pure, PMF.pure_map]
theorem law_poolL (x o) (s : Under Γ) : lawWith (topL g C D Qa Qr) (poolPart k i id x o) (s, d, ()) =
    (lawWith (deskL g D) ((kit₂ C).middle C Qa Qr (.inl (.pool i (g.tr k) id x)) s) (d, ())).map fun r => ((r.1.1.getD (.inner .refused), o), r.1.2, r.2) := by
  rw [poolPart, lawWith_seq, law_seatL, PMF.pure_bind]
  rcases e : s.1.seats i id with _ | p
  · simp only [Option.map_none, if_true, Kit.middle, e, Option.elim_none, lawWith_pure, PMF.pure_map]; rfl
  · simp only [Option.map_some, reduceCtorEq, if_false]
    rw [lawWith_seq, law_hashL, PMF.pure_bind, lawWith_map, law_midL, PMF.map_comp]; rfl
theorem law_poolR (x o) {t : Over Γ} {p'} (hi : i ∉ C) (e : t.1.seats i id = some p') (tr : t.1.tr.getD (g.tr k) = g.tr k) :
    lawWith (topR g C K Qa Qr) (poolPart k i id x o) (t, ()) =
      (lawWith (lowR g C K) (pooling C i (g.tr k) id p' { t.1 with tr := some (g.tr k) } x) (t.2.1, t.2.2, ())).map fun r =>
        ((r.1.1.getD (.inner .refused), o), (r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [poolPart, lawWith_seq, law_seatR, PMF.pure_bind]
  simp only [e, Option.map_some, reduceCtorEq, if_false]
  rw [lawWith_seq, law_hashR, PMF.pure_bind, lawWith_map, law_midR, PMF.map_comp, upper, if_pos hi, e, Option.elim_some]
  erw [tr]; rfl
/-- A step of a pool on the left, below the lists and seeds. -/
theorem law_throughPool (σ x) {s : Under Γ} {p} (hi : i ∉ C) (e : s.1.seats i id = some p) (tr : s.1.tr.getD (g.tr k) = g.tr k) :
    lawWith (deskL g D) ((kit₂ C).through C Qa Qr σ (.pool i (g.tr k) id x) s) (d, ()) =
      (lawWith (lowL g C D σ) (pooling C i (g.tr k) id p { s.1 with tr := some (g.tr k) } x) (s.2.1, s.2.2, d, ())).map fun r =>
        ((r.1.1, r.1.2, r.2.1, r.2.2.1), r.2.2.2) := by rw [law_through, upper, if_pos hi, e, Option.elim_some, tr]
/-- The log and the ledgers after a step of a pool. -/
def logged (w : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) (i : Party Γ.ρ) (run : ℕ) (x : In₂ Γ) (y : Said₂ Γ) :
    Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ) := (w.1.add (.step i run (.inr x) y []), w.2)
/-- The logs agree, and the ledgers are equal. -/
def Quiet (w w' : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) : Prop := Agree w.1 w'.1 ∧ w'.2 = w.2
theorem Quiet.refl (w : Log (scheme₂ Γ) × (Party Γ.ρ → Hybrid.Own Γ)) : Quiet w w := ⟨.refl _, rfl⟩
theorem Quiet.logged (w) {x : In₂ Γ} (e : poolOf x = some id) (y) : Quiet w (logged w i run x y) := ⟨.pool _ e _, rfl⟩
/-- **The clerk passes one of the steps 2 to 6 on.** -/
theorem law_passed {x : In₂ Γ} (hx : poolOf x = some id) (n7 : ∀ y, x ≠ .pool7 id y) {s : Hall Γ} {p'} (hi : i ∉ C) (e : s.2.1.seats i id = some p')
    (tr : s.2.1.tr.getD (g.tr k) = g.tr k) : lawWith (deskR g C K k D Qa Qs Qr) (outside (.step i run (.inr x))) (d, s, ()) =
      (lawWith (lowR g C K) (pooling C i (g.tr k) id p' { s.2.1 with tr := some (g.tr k) } x) (s.2.2.1, s.2.2.2, ())).map fun r =>
        (some (r.1.1.getD (.inner .refused), []), d, (logged s.1 i run x (r.1.1.getD (.inner .refused)), r.1.2, r.2.1, r.2.2.1), ()) := by
  rw [law_stepR, if_pos ((takes_pool hx).2 hi), stepping_pool hx n7, law_poolR x _ hi e tr, PMF.map_comp]
  simp only [comp_def, update_eq_self]; rfl
variable (C) in
/-- The clerk at one of the steps 2 to 7, for a party that has a chair. -/
def clerkPool (s : Clerk Γ) (i : Party Γ.ρ) (run : ℕ) (id : B32) (p : Chair Γ) (x : In₂ Γ) :
    OnDesk V Γ ((Move.step (S := scheme₂ Γ) i run (.inr x)).Reply × Clerk Γ) := do
  let (some x', s) ← s.before i id p x | pure (some (.inner .refused, []), s)
  let some y ← outside (.step i run (.inr x')) | pure (none, s)
  (fun r => (some (r.1, y.2), r.2)) <$> s.after C i id ((s.chair i id).getD p) x y.1
theorem clerking_pool {x : In₂ Γ} (hx : poolOf x = some id) (c : Clerk Γ) : clerking (V := V) C (.inl (.step i run (.inr x))) c =
    if i ∈ C then pure (none, c) else (c.chair i id).elim (pure (some (.inner .refused, []), c)) fun q => clerkPool C c i run id q x := by
  rw [clerking, hx, Option.elim_some]
  split_ifs
  · rfl
  · cases c.chair i id <;> rfl
theorem middle_empty {s : Under Γ} (x tr) (e : ∀ p, s.1.seats i id = some p → p.step = 0) :
    (kit₂ (V := V) C).middle C Qa Qr (.inl (.pool i tr id x)) s = pure (none, s) := by
  rw [Kit.middle]
  rcases u : s.1.seats i id with _ | p
  · rfl
  · have := e p u
    cases x <;> simp only [Option.elim_some] <;> rw [if_neg (by omega)]
/-- The ledgers stay fit when a seat moves on short of step 7. -/
theorem Owed.sit {o seats seats'} {c c' : Clerk Γ} (a : Owed o seats c) (bl : c'.block = c.block) {p p₂ : Seat Γ} (e : seats i id = some p)
    (e₂ : seats' i id = some p₂) (others : ∀ j id', ¬ (j = i ∧ id' = id) → seats' j id' = seats j id') (set : p₂.set = p.set) (size : p₂.size = p.size)
    (one : 1 ≤ p₂.step) (seven : p₂.step ≠ 7) : Owed o seats' c' := fun j id' P h => by
  obtain ⟨p₀, x, y⟩ := a j id' P h
  by_cases u : j = i ∧ id' = id
  · obtain ⟨rfl, rfl⟩ := u
    obtain rfl := Option.some.inj (e.symm.trans x)
    exact ⟨p₂, e₂, set.trans y.1, size.trans y.2.1, one, fun z => (seven z).elim, y.2.2.2.2.1, bl ▸ y.2.2.2.2.2⟩
  · exact ⟨p₀, (others j id' u).trans x, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, bl ▸ y.2.2.2.2.2⟩
theorem Owed.self {o seats} {c : Clerk Γ} (a : Owed o seats c) (i) : Owed (update o i (o i)) seats c := by rwa [update_eq_self]
variable (g C K k D Qa Qs Qr) in
/-- The call of the pool on the left against the clerk's work, from related states in which the party has a chair. -/
def Pooled (i : Party Γ.ρ) (run : ℕ) (id : B32) (x : In₂ Γ) : Prop := ∀ (w : Room Γ) c (s : Hall Γ) d q p p', Knit g C K k w c s →
  w.2.1.seats i id = some p → s.2.1.seats i id = some p' → Sits g C K c w.2.2.2.value w.2.2.1 i id p p' → 1 ≤ p.step → c.chair i id = some q → Faces C q p p' →
  Until (·.1.2.2.2.bad) (fun r r' => r'.1.1 = some (r.1.1.getD (.inner .refused), []) ∧ r.2.1 = r'.2.1 ∧ Quiet s.1 r'.2.2.1.1 ∧
      Core g C K k r.1.2 r'.1.2 r'.2.2.1.2 ∧ Owed w.1.2 r.1.2.1.seats r'.1.2)
    (lawWith (deskL g D) ((kit₂ C).middle C Qa Qr (.inl (.pool i (g.tr k) id x)) w.2) (d, ()))
    (lawWith (deskR g C K k D Qa Qs Qr) (clerkPool C c i run id q x) (d, s, ()))
/-- **Steps 2 to 6.** -/
theorem stepped_pool {x : In₂ Γ} (hx : poolOf x = some id) (n7 : ∀ y, x ≠ .pool7 id y) (H : Pooled g C K k D Qa Qs Qr i run id x) :
    Stepped g C K k D Qa Qs Qr (.step i run (.inr x)) := fun w c s d a => by
  rw [law_stepL, clerking_pool hx]
  by_cases hi : i ∈ C
  · rw [if_neg fun h => h.1 hi, if_pos hi]; exact .pure fun _ => ⟨rfl, rfl, a⟩
  rw [if_pos ((takes_pool hx).2 hi), if_neg hi, stepping_pool hx n7, law_poolL, PMF.map_comp]
  rcases e : c.chair i id with _ | q
  · rw [middle_empty _ _ fun p u => ?_]
    · refine (congrArg (Until _ _ · _) (PMF.pure_map ..)).mpr (.pure fun _ => ⟨rfl, rfl, (Agree.pool _ hx _).symm.trans a.log, ?_, ?_, a.core⟩)
      · exact a.own.trans (update_eq_self ..).symm
      · exact a.owed.self i
    · obtain ⟨p', -, z⟩ := a.core.seat u
      by_contra n
      simpa [e] using z.chair (by omega)
  · obtain ⟨p, p', e₁, e₂, z, one, f⟩ := a.core.ofChair e
    refine Until.map_left ((H w c s d q p p' a e₁ e₂ z one e f).mono fun r r' _ y => ?_)
    exact ⟨y.1.symm, y.2.1, (Agree.pool _ hx _).symm.trans (a.log.trans y.2.2.1.1), y.2.2.1.2.trans (a.own.trans (update_eq_self ..).symm),
      y.2.2.2.2.self i, y.2.2.2.1⟩

/-! ## Look-ups and complete lists -/
variable {σ : Ext} {co : CoinSt Γ} {b : Bureau Γ} {T : Tab (Ora₂.Ans (Γ := Γ))}
/-- The look-ups of a party against those of the clerk. -/
theorem looks {c : Clerk Γ} (lists : c.toLists = b.toLists) (kind : Fin 3) (S : Finset (Party Γ.ρ)) (x : Party Γ.ρ → Ext × B32) (cms) (s : Hall Γ) :
    Until (·.2.2.1.bad) (fun r r' => NearL co b r'.2.1 r.2 ∧ r'.2.2 = (s, ()) ∧ (r'.1 ↔ ∀ l ∈ S, r.1 l = cms l) ∧
        ∀ l ∈ S, Fine b.toLists (kind, id, l) (x l).1 (x l).2 (r.1 l))
      (lawWith (lowL g C D σ) (forMembers S 0 fun l => sec (.ask ((kind, id, l), x l))) (co, b, d, ()))
      (lawWith (deskR g C K k D Qa Qs Qr) (c.fits kind id S cms x) (d, s, ())) := by
  have loop (n) (e : Fin n → Party Γ.ρ) (b' : Bureau Γ) (d) (m : Kin b b') : Until (·.2.2.1.bad)
      (fun r r' => NearL co b r'.2.1 r.2 ∧ r'.2.2 = (s, ()) ∧ r'.1 = r.1 ∧ ∀ j, e j ∈ S → Fine b.toLists (kind, id, e j) (x (e j)).1 (x (e j)).2 (r.1 j))
      (lawWith (lowL g C D σ) (each n fun j => if e j ∈ S then sec (.ask ((kind, id, e j), x (e j))) else pure 0) (co, b', d, ()))
      (lawWith (deskR g C K k D Qa Qs Qr) (each n fun j => if e j ∈ S then inside (c.commitment (kind, id, e j) (x (e j)).1 (x (e j)).2) else pure 0)
        (d, s, ())) := by
    induction n generalizing b' d with
    | zero => exact .pure fun _ => ⟨⟨rfl, m, rfl⟩, rfl, rfl, fun j => j.elim0⟩
    | succ n ih =>
      rw [each_succ, each_succ, lawWith_seq, lawWith_seq]
      refine Until.bind (Bad := (·.2.2.1.bad)) (Post := fun r r' => NearL co b r'.2.1 r.2 ∧ r'.2.2 = (s, ()) ∧ r'.1 = r.1 ∧
        (e 0 ∈ S → Fine b.toLists (kind, id, e 0) (x (e 0)).1 (x (e 0)).2 r.1)) ?_ (fun r h => lawWith_inv (stays_low σ) _ h) ?_
      · split_ifs with u
        · rw [law_lookL, law_inside, lists, ← m.1]
          exact .maps _ fun r _ n => ⟨⟨rfl, m, rfl⟩, rfl, rfl, fun _ => by_contra fun y => n (.inr y)⟩
        · exact .pure fun _ => ⟨⟨rfl, m, rfl⟩, rfl, rfl, fun h => (u h).elim⟩
      · rintro ⟨v, _, b₁, _⟩ ⟨_, d₁, _⟩ - ⟨⟨rfl, m₁, rfl⟩, rfl, rfl, f⟩
        rw [lawWith_seq, lawWith_seq]
        refine (ih (fun j => e j.succ) b₁ d₁ m₁).bind (fun r h => lawWith_inv (stays_low σ) _ h) fun r r' _ y => .pure fun _ => ?_
        exact ⟨y.1, y.2.1, by rw [y.2.2.1], fun j => Fin.cases f (fun j => y.2.2.2 j) j⟩
  rw [Clerk.fits, lawWith_map]
  exact ((loop _ (fun l => l) b d (.refl _)).mono fun r r' _ y => ⟨y.1, y.2.1, by rw [y.2.2.1], y.2.2.2⟩).map_right
theorem completing_none {σ : Type} {h : Host _ (Two CoinOp.Ans (Rest.Ans (Γ := Γ))) σ} {N} (e : Gives h N (sec .seen) fun _ => none) {p : Seat Γ}
    (hi : i ∈ p.set) (tr u) : Gives h N (completing C tr id p u) u :=
  e.seq (by rw [dif_neg fun x => by obtain ⟨_, x⟩ := x.2.2; cases x i hi]; exact .pure _)
/-- A look-up with no flag gives the secret. -/
theorem Fine.secret {c : Clerk Γ} {h cm x} (f : Fine c.toLists h 0 x cm) (e : c.made h = some cm ∨ c.found (h, cm) ≠ none) : c.secret h cm = some x := by
  unfold Lists.secret
  by_cases u : c.made h = some cm
  · rw [if_pos u, not_not.1 fun y => f (.inl ⟨u, y⟩)]; rfl
  · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (e.resolve_left u)
    rw [if_neg u, hy, not_not.1 fun z => f (.inr ⟨u, y, hy, z⟩)]
    split_ifs with v
    · obtain ⟨o, ho, rfl⟩ := v
      simp [show c.opened h = some o from ho]
    · rfl
end Glaze.Game.Quantum.Pool
