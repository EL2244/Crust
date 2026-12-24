import Refine.Nunatak.Proof.Keygen.HonestOpen
/-! # The rounds of an honest run, from the dealing on -/
noncomputable section
namespace Refine.Nunatak.Keygen.Honest.Session
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen

variable (H : Hashes) (W : Session)
/-- The input of the party in role b after round r. -/
def inb (r : ℕ) (b : Role) : Outbox field (kem H) := fun i => W.box H r (W.ρ.symm i) (W.ρ b)
def share (b : Role) : Share :=
  ⟨update (update 0 (W.ρ b + 1) (W.piece H (W.ρ b + 1))) (W.ρ b + 2) (W.piece H (W.ρ b + 2)),
    ((W.rho H, expandA (W.rho H)), W.t H)⟩
/-- The step at stage s of the party in role b. -/
def Steps (own : Bytes) (s : ℕ) (b : Role) (st : State H) (prog : Program H (Outbox field (kem H) × State H)) : Prop :=
  ∃ st', run H own prog = some (W.box H s b, st') ∧ W.Knows H b s st' ∧ st'.stage = s + 1 ∧ (s = 9 → st'.kept = some (W.share H b))
variable {H W} {b : Role} {k : ℕ} {st : State H} {own : Bytes}
theorem inb_at {r a x} (e : W.body H r a b = some x) : W.inb H r b (W.ρ a) = some (.body (W.heads H r a b) x) := by
  simp [inb, box, e]
theorem keep_got (r j x j') : (st.keep r j x).got r j' = if j' = j then some x else st.got r j' := by
  simp [PState.keep, update_apply]
theorem Knows.expect (h : W.Knows H b k st) (l : List Party)
    (hl : ∀ a ≠ b, (W.body H k a b).isSome ↔ W.ρ a ∈ l) : run H own (st.expect (W.inb H k b) l) = some () := by
  unfold PState.expect
  rw [run_need, if_pos]
  intro j e
  obtain ⟨a, rfl⟩ := W.ρ.surjective j
  simpa [inb, box] using hl a fun x => e (by rw [h.me, x])
theorem Knows.take' (h : W.Knows H b k st) {a x} (e : W.body H k a b = some x) :
    run H own (st.take k (W.ρ a) (W.inb H k b)) = some (x, st.keep k (W.ρ a) x) := h.take e (inb_at e)
theorem box_none {r} (e : ∀ c, W.body H r b c = none) : (fun _ => none) = W.box H r b := by funext j; simp [box, e]
/-- A list of bodies by role. -/
theorem Knows.sendRoles (h : W.Knows H b k st) (ms : List (Role × Body field))
    (e : ∀ c, W.body H k b c = (ms.find? (·.1 = c)).map (·.2)) (all : ∀ m ∈ ms, W.body H k b m.1 = some m.2) :
    run H own (st.sendWith k (ms.map fun m => (W.ρ m.1, m.2))) = some (W.box H k b) := by
  refine h.sendWith _ (fun j => ?_) fun m hm => ?_
  · obtain ⟨c, rfl⟩ := W.ρ.surjective j
    rw [Equiv.symm_apply_apply, e, List.find?_map, Option.map_map]
    simp only [comp_def, EmbeddingLike.apply_eq_iff_eq]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    rw [Equiv.symm_apply_apply]; exact all y hy
theorem find_others (me j : Party) {β : Type} (f : Party → β) :
    ((((List.finRange 3).filter (· ≠ me)).map fun i => (i, f i)).find? (·.1 = j)).map (·.2) = if j = me then none else some (f j) := by
  rcases three_cases me with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;> rfl
/-- A body for each other party. -/
theorem Knows.sendOthers (h : W.Knows H b k st) {f : Party → Program H (Party × Body field)} (y : Party → Body field)
    (hf : ∀ j ≠ W.ρ b, run H own (f j) = some (j, y j)) (e : ∀ c ≠ b, W.body H k b c = some (y (W.ρ c))) :
    (run H own (st.others.mapM f)).bind (fun ms => run H own (st.sendWith k ms)) = some (W.box H k b) := by
  have m (l : List Party) (hl : ∀ j ∈ l, j ≠ W.ρ b) : run H own (l.mapM f) = some (l.map fun j => (j, y j)) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [run_mapM_cons, hf j (hl j (by simp)), ih fun i hi => hl i (by simp [hi])]; rfl
  unfold PState.others
  rw [h.me, m _ fun j hj => by simpa using (List.mem_filter.1 hj).2, Option.bind_some]
  refine h.sendWith _ (fun j => ?_) fun m hm => ?_
  · obtain ⟨c, rfl⟩ := W.ρ.surjective j
    rw [find_others, Equiv.symm_apply_apply]
    by_cases x : c = b
    · simp [x, body]
    · rw [if_neg (W.ρ.injective.ne x), e c x]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hm
    obtain ⟨c, rfl⟩ := W.ρ.surjective j
    rw [Equiv.symm_apply_apply]
    exact e c fun x => by simp [x] at hj
theorem mem_others (h : W.Knows H b k st) {a} (e : a ≠ b) : W.ρ a ∈ st.others := by simp [PState.others, h.me, e]
/-- One or two bodies taken make the round known. -/
theorem Knows.one (h : W.Knows H b k st) {a x} (e : W.body H k a b = some x) (rest : ∀ c ≠ a, W.body H k c b = none) :
    W.Knows H b (k + 1) (st.keep k (W.ρ a) x) := (h.keep _ _).succ fun c y hy => by
  by_cases z : c = a
  · subst z; rw [keep_got, if_pos rfl, ← e]; exact hy
  · rw [rest c z] at hy; cases hy
theorem Knows.two (h : W.Knows H b k st) {a a' x x'} (e : W.body H k a b = some x) (e' : W.body H k a' b = some x')
    (rest : ∀ c ≠ a, c ≠ a' → c = b) : W.Knows H b (k + 1) ((st.keep k (W.ρ a) x).keep k (W.ρ a') x') :=
  ((h.keep _ _).keep _ _).succ fun c y hy => by
    rw [keep_got, keep_got]
    by_cases z' : c = a'
    · subst z'; rw [if_pos rfl, ← e']; exact hy
    by_cases z : c = a
    · subst z; rw [if_neg (W.ρ.injective.ne z'), if_pos rfl, ← e]; exact hy
    · rw [rest c z z'] at hy; simp [body] at hy
theorem Knows.none (h : W.Knows H b k st) (rest : ∀ c, W.body H k c b = none) : W.Knows H b (k + 1) st :=
  h.succ fun c y hy => by rw [rest c] at hy; cases hy

theorem Knows.next (h : W.Knows H b k st) (s) : W.Knows H b k { st with stage := s } := h.stage s st.kept
theorem round₃ (h : W.Knows H b 2 st) : W.Steps H own 3 b st (st.round₃ (W.inb H 2 b)) := by
  unfold PState.round₃
  simp only [h.roles, h.role]
  rcases three_cases b with rfl | rfl | rfl
  · have h' := h.one (a := 1) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 4, rfl, fun x => absurd x (by decide)⟩
    simp only [if_true, run_bind, h.expect [W.ρ 1] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 1) rfl, Option.bind_some, h'.dealerFinal₁ (by omega)]
    erw [h'.sendRoles [(2, .final (W.f₁ H 1))] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · have h' := h.one (a := 0) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 4, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, if_true, run_bind,
      h.expect [W.ρ 0] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 0) rfl, Option.bind_some, h'.firstFinal₀ (by omega)]
    erw [h'.sendRoles [(2, .final (W.f₁ H 0))] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · have h' := h.two (a := 0) (a' := 1) rfl rfl (by decide)
    refine ⟨_, ?_, h'.next 4, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, run_bind,
      h.expect [W.ρ 0, W.ρ 1] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 0) rfl, (h.keep _ _).take' (a := 1) rfl, Option.bind_some, h'.secondFinal₀ (by omega),
      h'.secondFinal₁ (by omega), h'.dealtTwoAtE₂ (by omega), h'.digits (K := 2) (by decide), h'.seedPiece (K := 1) (by decide),
      h'.held (K := 1) (by decide)]
    erw [h'.prove, Option.bind_some, h'.sendRoles [(0, .digestsFinal (W.g H 2) (W.f₂ H 1)),
      (1, .signerFinal (W.δ H 2) (W.d₂ H) (W.lv H 2) (W.f₂ H 0))]
      (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
theorem round₄ (h : W.Knows H b 3 st) : W.Steps H own 4 b st (st.round₄ (W.inb H 3 b)) := by
  unfold PState.round₄
  simp only [h.roles, h.role]
  rcases three_cases b with rfl | rfl | rfl
  · have h' := h.one (a := 2) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 5, rfl, fun x => absurd x (by decide)⟩
    simp only [if_true, run_bind, h.expect [W.ρ 2] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 2) rfl, Option.bind_some, run_pure, h'.dealerFinal₁ (by omega), h'.dealerFinal₂ (by omega), run_need,
      if_pos (W.passes H 1)]
    erw [h'.sendRoles [(1, .final (W.f₁ H 2))] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · have h' := h.one (a := 2) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 5, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, if_true, run_bind,
      h.expect [W.ρ 2] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 2) rfl, Option.bind_some, run_pure, h'.firstFinal₀ (by omega), h'.firstFinal₂ (by omega), run_need,
      if_pos (W.passes H 0)]
    erw [h'.sendRoles [(0, .final (W.f₂ H 2))] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · have h' := h.two (a := 0) (a' := 1) (x := .final (W.f₁ H 1)) (x' := .final (W.f₁ H 0)) rfl rfl (by decide)
    refine ⟨_, ?_, h'.next 5, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, if_true, run_bind,
      h.expect [W.ρ 0, W.ρ 1] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 0) (x := .final (W.f₁ H 1)) rfl, (h.keep _ _).take' (a := 1) (x := .final (W.f₁ H 0)) rfl, Option.bind_some, run_pure, h'.secondFinal₀ (by omega),
      h'.secondFinal₁ (by omega), run_need, if_pos (W.passes H 0), if_pos (W.passes H 1)]
    rw [box_none (W := W) (r := 4) (b := 2) (by simp [body])]
theorem round₅ (h : W.Knows H b 4 st) : W.Steps H own 5 b st (st.round₅ noExt (W.inb H 4 b)) := by
  unfold PState.round₅
  simp only [h.roles, h.role]
  have send {st b} (h : W.Knows H b 5 st) (z : b ≠ 0) := h.sendOthers (own := own)
    (f := fun j => do pure (j, Body.rho (← st.rhoOpening noExt j))) (fun j => .rho (W.rhoOp H (W.ρ b) j))
    (fun j e => by simp [h.rhoOpening e]) fun c e => by simp [body, z, Ne.symm e]
  rcases three_cases b with rfl | rfl | rfl
  · have h' := h.one (a := 1) (x := .final (W.f₂ H 2)) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 6, rfl, fun x => absurd x (by decide)⟩
    simp only [if_true, run_bind, h.expect [W.ρ 1] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 1) (x := .final (W.f₂ H 2)) rfl, Option.bind_some, run_pure, h'.dealerFinal₂ (by omega), run_need, Fin.reduceEq, if_false,
      if_pos (W.passes H 2)]
    rw [box_none (W := W) (r := 5) (b := 0) (by simp [body])]
  · have h' := h.one (a := 0) (x := .final (W.f₁ H 2)) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    obtain ⟨ms, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (send h' (by decide))
    refine ⟨_, ?_, h'.next 6, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, if_true, run_bind,
      h.expect [W.ρ 0] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 0) (x := .final (W.f₁ H 2)) rfl, Option.bind_some, run_pure, h'.firstFinal₂ (by omega), run_need,
      if_pos (W.passes H 2), e₁, e₂]
  · have h' := h.none (by simp [body])
    obtain ⟨ms, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (send h' (by decide))
    refine ⟨_, ?_, h'.next 6, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, run_bind, h.expect [] (by simp [body]), Option.bind_some, run_pure, e₁, e₂, h.roles]
theorem round₆ (h : W.Knows H b 5 st) : W.Steps H own 6 b st (st.round₆ noExt expandA (W.inb H 5 b)) := by
  unfold PState.round₆
  simp only [h.roles, h.role]
  rcases three_cases b with rfl | rfl | rfl
  · have h' := h.two (a := 1) (a' := 2) rfl rfl (by decide)
    refine ⟨_, ?_, h'.next 7, rfl, fun x => absurd x (by decide)⟩
    simp only [if_true, run_bind,
      h.expect [W.ρ 1, W.ρ 2] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 1) rfl, (h.keep _ _).take' (a := 2) rfl, Option.bind_some, run_pure, h'.rhoNow (by simp), run_mapM_cons,
      run_mapM_nil, h'.rhoOpening (W.ρ.injective.ne (show (1 : Role) ≠ 0 by decide)),
      h'.rhoOpening (W.ρ.injective.ne (show (2 : Role) ≠ 0 by decide)),
      h'.tOpening (by omega) (W.ρ.injective.ne (show (1 : Role) ≠ 0 by decide)),
      h'.tOpening (by omega) (W.ρ.injective.ne (show (2 : Role) ≠ 0 by decide)), Option.map_some]
    erw [h'.sendRoles [(1, .rhoT (W.rhoOp H (W.ρ 0) (W.ρ 1)) (W.tOp H (W.ρ 0) (W.ρ 1))),
      (2, .rhoT (W.rhoOp H (W.ρ 0) (W.ρ 2)) (W.tOp H (W.ρ 0) (W.ρ 2)))]
      (by intro c; rcases three_cases c with rfl | rfl | rfl <;> rfl) (by simp [body])]
    rfl
  · have h' := h.one (a := 2) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 7, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, if_true, run_bind,
      h.expect [W.ρ 2] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 2) rfl, Option.bind_some, run_pure]
    rw [box_none (W := W) (r := 6) (b := 1) (by simp [body])]
  · have h' := h.one (a := 1) rfl (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 7, rfl, fun x => absurd x (by decide)⟩
    simp only [Fin.reduceEq, if_false, run_bind,
      h.expect [W.ρ 1] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      h.take' (a := 1) rfl, Option.bind_some, run_pure]
    rw [box_none (W := W) (r := 6) (b := 2) (by simp [body])]
theorem round₇ (h : W.Knows H b 6 st) : W.Steps H own 7 b st (st.round₇ noExt expandA (W.inb H 6 b)) := by
  unfold PState.round₇
  simp only [h.roles, h.role]
  by_cases z : b = 0
  · subst z
    have h' := h.none (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body])
    refine ⟨_, ?_, h'.next 8, rfl, fun x => absurd x (by decide)⟩
    simp only [if_true, run_bind, h.expect [] (by intro c; rcases three_cases c with rfl | rfl | rfl <;> simp [body]),
      Option.bind_some, run_pure]
    rw [box_none (W := W) (r := 7) (b := 0) (by simp [body]), h.roles]
  · have e : W.body H 6 0 b = some (.rhoT (W.rhoOp H (W.ρ 0) (W.ρ b)) (W.tOp H (W.ρ 0) (W.ρ b))) := by simp [body, Ne.symm z]
    have h' := h.one e (by intro c x; simp [body, x])
    obtain ⟨ms, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (h'.sendOthers (own := own)
      (f := fun j => do pure (j, Body.t (← (st.keep 6 (W.ρ 0) (.rhoT (W.rhoOp H (W.ρ 0) (W.ρ b)) (W.tOp H (W.ρ 0) (W.ρ b)))).tOpening noExt (expandA (W.rho H)) j)))
      (fun j => .t (W.tOp H (W.ρ b) j)) (fun j e => by simp [h'.tOpening (by omega) e]) fun c e => by simp [body, z, Ne.symm e])
    refine ⟨_, ?_, h'.next 8, rfl, fun x => absurd x (by decide)⟩
    simp only [if_neg z, run_bind, h.expect [W.ρ 0] (by intro c x; by_cases y : c = 0 <;> simp [body, x, y, Ne.symm z]),
      h.take' e, Option.bind_some, run_pure, h'.rhoNow (by simp [z]), e₁, e₂]

/-- Bodies taken from a list of senders. -/
theorem Knows.takeAll (h : W.Knows H b k st) (l : List Party) (hl : ∀ j ∈ l, (W.body H k (W.ρ.symm j) b).isSome) :
    ∃ st', run H own (l.foldlM (fun st j => do pure (← st.take k j (W.inb H k b)).2) st) = some st' ∧ W.Knows H b k st' ∧
      st'.others = st.others ∧ ∀ a, ∀ x ∈ W.body H k a b, W.ρ a ∈ l ∨ st.got k (W.ρ a) = some x → st'.got k (W.ρ a) = some x := by
  induction l generalizing st with
  | nil => exact ⟨st, rfl, h, rfl, fun a x _ o => o.resolve_left (by simp)⟩
  | cons j l ih =>
    obtain ⟨c, rfl⟩ := W.ρ.surjective j
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (hl (W.ρ c) (by simp))
    rw [Equiv.symm_apply_apply] at e
    obtain ⟨st', a₁, a₂, a₃, a₄⟩ := ih (h.keep (W.ρ c) y) fun j hj => hl j (by simp [hj])
    refine ⟨st', by rw [List.foldlM_cons, run_bind, run_bind, h.take' e]; exact a₁, a₂, a₃, fun a x hx o => a₄ a x hx ?_⟩
    rw [keep_got]
    by_cases z : a = c
    · subst z; exact .inr (by rw [if_pos rfl, ← e]; exact hx)
    · rw [if_neg (W.ρ.injective.ne z)]
      exact o.imp_left fun o => (List.mem_cons.1 o).resolve_left (W.ρ.injective.ne z)
theorem round₈ (h : W.Knows H b 7 st) : W.Steps H own 8 b st (st.round₈ noExt expandA (W.inb H 7 b)) := by
  unfold PState.round₈
  simp only [h.roles, h.me]
  have mem (a : Role) : W.ρ a ∈ [W.ρ 1, W.ρ 2].filter (· ≠ W.ρ b) ↔ (W.body H 7 a b).isSome := by
    rcases three_cases a with rfl | rfl | rfl <;> rcases three_cases b with rfl | rfl | rfl <;> simp [body]
  obtain ⟨s₁, e₀, h₁, o, got⟩ := h.takeAll (own := own) ([W.ρ 1, W.ρ 2].filter (· ≠ W.ρ b)) fun j hj => by
    obtain ⟨a, rfl⟩ := W.ρ.surjective j; rw [Equiv.symm_apply_apply]; exact (mem a).1 hj
  have h' := h₁.succ fun a x hx => got a x hx (.inl ((mem a).2 (Option.isSome_iff_exists.2 ⟨x, hx⟩)))
  obtain ⟨ms, e₁, e₂⟩ := Option.bind_eq_some_iff.1 (h'.sendOthers (own := own)
    (f := fun j => do pure (j, Body.echo (← s₁.echoTo (W.rho H) (W.t H) s₁.me j) (← s₁.pieceHashOf j)))
    (fun j => .echo (W.echo H (W.ρ b) j) (W.hash H j))
    (fun j e => by simp [h'.me, h'.echoTo (by omega) (third_facts _ _ e.symm).1, h'.pieceHashOf (by omega) e])
    fun c e => by simp [body, Ne.symm e])
  refine ⟨_, ?_, h'.next 9, rfl, fun x => absurd x (by decide)⟩
  rw [run_bind, h.expect _ fun a _ => (mem a).symm, Option.bind_some, run_bind, e₀]
  simp only [run_bind, Option.bind_some, h'.rhoNow (by split <;> omega), h'.tReceived (by omega), h'.takeT (by omega), e₁, e₂,
    run_pure]
theorem last (h : W.Knows H b 8 st) : W.Steps H own 9 b st (st.last noExt expandA (W.inb H 8 b)) := by
  unfold PState.last
  have mem (a : Role) : W.ρ a ∈ st.others ↔ (W.body H 8 a b).isSome := by
    by_cases z : a = b <;> simp [body, PState.others, h.me, z]
  obtain ⟨s₁, e₀, h₁, o, got⟩ := h.takeAll (own := own) st.others fun j hj => by
    obtain ⟨a, rfl⟩ := W.ρ.surjective j; rw [Equiv.symm_apply_apply]; exact (mem a).1 hj
  have h' := h₁.succ fun a x hx => got a x hx (.inl ((mem a).2 (Option.isSome_iff_exists.2 ⟨x, hx⟩)))
  obtain ⟨n₁, n₂, n₃⟩ := near (W.ρ b)
  have seen {j} (e : j ≠ W.ρ b) : s₁.got 8 j = some (.echo (W.echo H j (W.ρ b)) (W.hash H (W.ρ b))) := by
    obtain ⟨a, rfl⟩ := W.ρ.surjective j
    exact h'.got 8 (by omega) a _ (by simp [body, show a ≠ b from fun x => e (congrArg _ x)])
  refine ⟨_, ?_, h'.stage 10 _, rfl, fun _ => rfl⟩
  rw [run_bind, h.expect _ fun a _ => (mem a).symm, Option.bind_some, run_bind, e₀]
  simp only [run_bind, Option.bind_some, h'.rhoNow (by split <;> omega), h'.tReceived (by omega), h'.takeT (by omega), run_pure,
    h'.me, run_body, seen n₁, seen n₂, h'.echoTo (by omega) (third_facts _ _ n₁).2, h'.echoTo (by omega) (third_facts _ _ n₂).2,
    run_need, if_true, h'.piece (by omega) n₁, h'.piece (by omega) n₂]
  rw [box_none (W := W) (r := 9) (b := b) (by simp [body])]
  rfl

end Refine.Nunatak.Keygen.Honest.Session
