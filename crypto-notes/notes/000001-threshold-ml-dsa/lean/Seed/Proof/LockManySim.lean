import Seed.Proof.LockManyMirror
/-! # With the pick i and the guess g, the reduction answers as the game with many messages until g is out of reach -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Many
open Classical Common Finset Seed.Keys Seed.Timelock Late
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) {keyed : V → Prop} {Q : ℕ}

/-- The draws that the reduction plays under the lock's draws d and its own e. -/
def merge (i : Fin Q) (g : S × V) (d : p.LockDraws K Y Lb C) (e : OwnDraws p Y Q) : p.ManyDraws K Y Lb C Q where
  game := { d.1 with seed := e.2.1 }
  rows := d.2.1
  coins := Function.update e.1 i d.2.2.1
  tag := d.2.2.2.2.1
  mask := d.2.2.2.2.2.1
  reject s v := if (s, v) = g then d.2.2.2.2.2.2 else e.2.2 s v
/-- Challenges before i seal the second message, challenge i the one that β names, and later ones the first. -/
def sideAt (i : Fin Q) (β : Bool) : Fin Q → Bool := fun j => if j = i then β else decide (j.val < i.val)

variable {i : Fin Q} {g : S × V} (d : p.LockDraws K Y Lb C) (e : OwnDraws p Y Q) {σ : p.ManyState K Lb C}
  {t : p.LockState K Lb}

variable (keyed i g) in
structure Rel (σ : p.ManyState K Lb C) (t : p.LockState K Lb) : Prop where
  inv : Inv keyed σ
  mirror : Mirror g σ.game t
  named : g ∈ σ.game.tailTests → t.named = some g
  reach : σ.sent.length ≤ i ∨ Hit i g σ
  fresh : σ.sent.length ≤ i → t.held = none ∨ rowKey k d g.1 g.2 = none
  held : ∀ c ∈ t.held, ∀ y ∈ rowKey k d g.1 g.2,
    (g, c.1, sealMsg d.2.2.2.2 (k.encaps y.1 d.2.2.1) c.1 (if d.2.2.2.1 then c.2.2 else c.2.1)) ∈ σ.sent

variable {k d} in
theorem Rel.keep (h : Rel k keyed i g d σ t) {γ : p.State K} {t' : p.LockState K Lb}
    (hn : Next keyed σ { σ with game := γ }) (hk : Kept g γ t t')
    (ht : g ∈ γ.tailTests → g ∈ σ.game.tailTests ∨ t'.named = some g) :
    Rel k keyed i g d { σ with game := γ } t' :=
  ⟨h.inv.next hn, hk.1, fun m => (ht m).elim (fun m => hk.2.2 (h.named m)) id, h.reach, hk.2.1 ▸ h.fresh,
    hk.2.1 ▸ h.held⟩
variable {k d} in
theorem Rel.still (h : Rel k keyed i g d σ t) {t' : p.LockState K Lb} (hk : Kept g σ.game t t') :
    Rel k keyed i g d σ t' := h.keep (.same σ) hk .inl
variable {k d} in
/-- A row that is not named has no challenge. -/
theorem Rel.not_hit (h : Rel k keyed i g d σ t) (hg : g ∉ σ.game.tailTests) : ¬ Hit i g σ := fun m => by
  obtain ⟨z, hz, e⟩ := Option.map_eq_some_iff.1 m
  exact hg (e ▸ h.inv.rows z (List.mem_of_getElem? hz))

/-- The calls that change no count of Safe are taken. -/
theorem taken (h : Inv keyed σ) {y : p.Call K} (hy : Plain y) (h1 : ∀ a, y ≠ .corrupt a) (h2 : ∀ s v j, y ≠ .vote s v j) :
    step σ.game Safe y = move σ.game y := by
  have hm := move_plain σ.game hy
  refine step_take _ _ (hm.2.2.trans h.seeds) fun z hz => ?_
  have := (h.tests z (hm.2.1 ▸ hz)).2
  cases y <;> first
    | exact hy.elim
    | exact absurd rfl (h1 _)
    | exact absurd rfl (h2 _ _ _)
    | (simp only [move]; (try split_ifs) <;> exact this)

theorem sim_pass (h : Rel k keyed i g d σ t) {y : p.Call K} (hy : Plain y) :
    Dead i g ({ σ with game := step σ.game Safe y } : p.ManyState K Lb C) ∨ ∃ t',
      lawWith (lockHost k keyed d) (passOn σ.game y) t = .pure (reply (step σ.game Safe y) true d.1 y, t') ∧
        Rel k keyed i g d { σ with game := step σ.game Safe y } t' := by
  have hn : Next keyed σ { σ with game := step σ.game Safe y } := .game σ (by cases y <;> first | exact hy.elim | trivial)
  have hm := move_plain σ.game hy
  by_cases ht : step σ.game Safe y = move σ.game y
  · have ask : passOn (Y := Y) (Lb := Lb) (C := C) σ.game y = askLock (.game y) := by
      cases y <;> first | exact hy.elim | exact if_pos ht | rfl
    by_cases hs : Safe (move σ.game y) g.1 g.2 true
    · obtain ⟨t', e1, e2⟩ := plain_lock k (keyed := keyed) d h.mirror hy hs
      refine .inr ⟨t', by rw [ask, law_ask, e1, ht], h.keep hn (ht ▸ e2) fun m => .inl ?_⟩
      rwa [ht, hm.2.1] at m
    · have hg : g ∉ σ.game.tailTests := fun m => hs <| by
        have := ((h.inv.next hn).tests g (Lk.step_tests _ y m)).2
        rwa [ht] at this
      exact .inl ⟨h.not_hit hg, .inr ⟨by rwa [ht, hm.2.1], .inr (by rwa [ht])⟩⟩
  · have hs : step σ.game Safe y = σ.game := (Lk.step_cases _ y).resolve_left ht
    refine .inr ⟨t, ?_, by rw [hs]; exact h⟩
    cases y with
    | corrupt a => simp only [passOn, ht, if_false]; rfl
    | vote s v j =>
      have hv : (s, v, j) ∉ σ.game.votes := fun m => ht <| by
        rw [hs]; simp only [move]; split_ifs
        · rw [@insert_eq_of_mem _ (_) _ _ m]
        · rfl
      simp only [passOn, ht, if_false, lawWith_pure]
      simp only [hs, reply, hv, false_and, if_false]
      congr 2
      funext h
      cases σ.game.deal s <;> cases σ.game.fix s <;> rfl
    | _ => exact absurd (taken h.inv hy (fun _ => nofun) fun _ _ _ => nofun) ht

theorem sim_tail (h : Rel k keyed i g d σ t) (s : S) (v : V) :
    Dead i g ({ σ with game := step σ.game Safe (.tail s v) } : p.ManyState K Lb C) ∨ ∃ t',
      lawWith (lockHost k keyed d) (passOn σ.game (.tail s v)) t =
        .pure (reply (step σ.game Safe (.tail s v)) true d.1 (.tail s v), t') ∧
        Rel k keyed i g d { σ with game := step σ.game Safe (.tail s v) } t' := by
  have hn : Next keyed σ { σ with game := step σ.game Safe (.tail s v) } := .game σ trivial
  have cases : step σ.game Safe (.tail s v) = σ.game ∨ (σ.game.deal s ≠ none ∧ (s, v) ∉ σ.game.tailTests ∧
      step σ.game Safe (.tail s v) = retail σ.game (insert (s, v) σ.game.tails) σ.game.tailTests) := by
    by_cases hc : σ.game.deal s ≠ none ∧ (s, v) ∉ σ.game.tailTests
    · exact .inr ⟨hc.1, hc.2, tail_take (a := σ.game.tails) hc.1 hc.2 h.inv.seeds fun z hz => (h.inv.tests z hz).2⟩
    · exact .inl (tail_idle (a := σ.game.tails) (by tauto))
  have hg : g ∉ σ.game.tails := by
    obtain ⟨a, b, -, hsub, hg, -⟩ := h.mirror
    exact fun m => hg (hsub m)
  by_cases hm : (s, v) ∈ (step σ.game Safe (.tail s v)).tails
  · by_cases he : (s, v) = g
    · subst he
      rcases cases with e | ⟨-, h2, e⟩
      · rw [e] at hm; exact absurd hm hg
      · exact .inl ⟨h.not_hit h2, .inr ⟨by rw [e]; exact h2, .inl hm⟩⟩
    · obtain ⟨t', e1, e2, e3⟩ := tail_lock k (keyed := keyed) d h.mirror he
      refine .inr ⟨t', ?_, h.keep hn ?_ fun m => .inl ?_⟩
      · simp only [passOn, hm, if_true, reply]
        rw [law_ask, e1]
        rcases cases with e | ⟨-, -, e⟩ <;> rw [e]
        · cases σ.game.deal s <;> rfl
        · simp only [retail]; cases σ.game.deal s <;> rfl
      · rcases cases with e | ⟨hd, -, e⟩ <;> rw [e]
        · exact e2
        · obtain ⟨⟨a, b, q0, q1, q⟩, q'⟩ := e2
          exact ⟨⟨a, b, q0, insert_subset (by simpa [q0, retail] using e3 hd) q1, q⟩, q'⟩
      · rcases cases with e | ⟨-, -, e⟩ <;> rwa [e] at m
  · rcases cases with e | ⟨-, -, e⟩
    · refine .inr ⟨t, ?_, by rw [e]; exact h⟩
      simp only [passOn, hm, if_false, lawWith_pure, reply]
      cases (step σ.game Safe (.tail s v)).deal s <;> rfl
    · rw [e] at hm; exact absurd (mem_insert_self _ _) hm

theorem mirror_test {γ : p.State K} (h : Mirror g γ t) (s : S) (v : V) : Mirror g (step γ Safe (.testTail s v)) t := by
  rcases Lk.step_cases γ (.testTail s v) with e | e <;> rw [e]
  · simp only [move]; split_ifs <;> exact h
  · exact h

variable (keyed i g) in
/-- What a call must give: both games leave g out of reach, or one answer and related states. -/
def Step (x : p.ManyCall K Lb C) (σ : p.ManyState K Lb C) (t : p.LockState K Lb) : Prop :=
  let m := manyHost k keyed (sideAt i d.2.2.2.1) (merge i g d e) x σ
  ((∀ r ∈ (lawWith (lockHost k keyed d) (oneHost k keyed i g e x σ) t).support, Dead i g r.1.2) ∧ Dead i g m.2) ∨
    ∃ t', lawWith (lockHost k keyed d) (oneHost k keyed i g e x σ) t = .pure (m, t') ∧ Rel k keyed i g d m.2 t'

theorem step_game (h : Rel k keyed i g d σ t) (y : p.Call K) : Step k keyed i g d e (.game y) σ t := by
  have wrap : ∀ y : p.Call K,
      oneHost k keyed i g e (.game y) σ = (·, { σ with game := step σ.game Safe y }) <$> passOn σ.game y →
      manyHost k keyed (sideAt i d.2.2.2.1) (merge i g d e) (.game y) σ =
        (reply (step σ.game Safe y) true d.1 y, { σ with game := step σ.game Safe y }) →
      (Dead i g ({ σ with game := step σ.game Safe y } : p.ManyState K Lb C) ∨ ∃ t',
        lawWith (lockHost k keyed d) (passOn σ.game y) t = .pure (reply (step σ.game Safe y) true d.1 y, t') ∧
          Rel k keyed i g d { σ with game := step σ.game Safe y } t') → Step k keyed i g d e (.game y) σ t :=
    fun y e1 e2 hs => by
      unfold Step
      rw [e1, e2]
      rcases hs with hd | ⟨t', q1, q2⟩
      · refine .inl ⟨fun r hr => ?_, hd⟩
        obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
        exact hd
      · exact .inr ⟨t', by rw [lawWith_map, q1, PMF.pure_map], q2⟩
  cases y with
  | testSeed => exact .inr ⟨t, rfl, h⟩
  | testTail => exact .inr ⟨t, rfl, h⟩
  | hashSeed s u y =>
    have : step σ.game Safe (.hashSeed s u y) = σ.game := by unfold step; split_ifs <;> rfl
    refine .inr ⟨t, ?_, ?_⟩ <;> simp only [manyHost, this]
    exacts [rfl, h]
  | tail s v => exact wrap _ rfl rfl (sim_tail k d h s v)
  | _ => exact wrap _ rfl rfl (sim_pass k d h trivial)

theorem step_name (hk : keyed g.2) (h : Rel k keyed i g d σ t) (s : S) (v : V) : Step k keyed i g d e (.name s v) σ t := by
  have rel : ∀ t', Kept g σ.game t t' → ((s, v) = g → σ.game.deal s ≠ none → t'.named = some g) →
      Rel k keyed i g d (nameRow keyed s v σ).2 t' := fun t' kp hn => by
    have nx := next_name (keyed := keyed) s v σ
    unfold nameRow at nx ⊢
    split_ifs at nx ⊢
    · refine h.keep nx ⟨mirror_test kp.1 s v, kp.2⟩ fun m => ?_
      rcases Lk.step_cases σ.game (.testTail s v) with e | e <;> rw [e] at m
      · simp only [move] at m
        split_ifs at m with hc
        · exact (mem_insert.1 m).elim (fun e => .inr (hn e.symm hc.1)) .inl
        · exact .inl m
      · exact .inl m
    · exact h.still kp
  by_cases he : (s, v) = g
  · subst he
    obtain ⟨h1, h2⟩ := name_guess (C := C) hk h.mirror
    refine .inr ⟨_, ?_, rel _ h1 fun _ => h2⟩
    simp only [oneHost, if_true]
    rw [lawWith_map, law_ask, lockHost, PMF.pure_map]
    rfl
  · refine .inr ⟨t, ?_, rel t (.refl h.mirror) fun e => absurd e he⟩
    simp only [oneHost, he, if_false]
    rfl

theorem step_verdict (hk : keyed g.2) (h : Rel k keyed i g d σ t) (s : S) (v : V) (l : Lb) (b : Sent C) :
    Step k keyed i g d e (.verdict s v l b) σ t := by
  by_cases hc : keyed v ∧ σ.game.deal s ≠ none ∧ ((s, v), l, b) ∉ σ.sent
  · by_cases he : (s, v) = g
    · subst he
      obtain ⟨t', e1, kp, hn⟩ := law_askOn k d hk h.mirror s v (.seal (.verdict l b))
      have h' := h.still kp
      refine .inr ⟨t', ?_, h'⟩
      simp only [oneHost, manyHost, hc, and_self, if_true, ne_eq, not_false_iff]
      rw [lawWith_map, e1, law_verdict k d (hn rfl hc.2.1), PMF.pure_map]
      have hh := h'.held
      have e2 : (merge i (s, v) d e).tables s v = d.2.2.2.2 := by simp only [ManyDraws.tables, merge, if_true]
      rw [e2, show (merge i (s, v) d e).key k s v = rowKey k d s v from rfl]
      dsimp only at hh ⊢
      generalize rowKey k d s v = o at hh
      cases o with
      | none => rfl
      | some y =>
        rw [Option.bind_some, Option.bind_some, if_pos fun c hc' e => hc.2.2 ?_]
        have := hh c hc' _ rfl
        rwa [← e] at this
    · obtain ⟨t', e1, kp⟩ := law_judge k (keyed := keyed) d h.mirror he hc.1 hc.2.1 (e.2.2 s v) l b
      refine .inr ⟨t', ?_, h.still kp⟩
      simp only [oneHost, manyHost, hc, and_self, if_true, ne_eq, not_false_iff, he, if_false]
      rw [lawWith_map, e1, PMF.pure_map]
      simp only [ManyDraws.key, ManyDraws.tables, merge, he, if_false, rowKey]
  · refine .inr ⟨t, ?_, h⟩
    simp only [oneHost, manyHost, hc, if_false]
    rfl

theorem step_challenge (hk : keyed g.2) (h : Rel k keyed i g d σ t) (s : S) (v : V) (l : Lb) (M₀ M₁ : Word) :
    Step k keyed i g d e (.challenge s v l M₀ M₁) σ t := by
  by_cases hc : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests
  swap
  · refine .inr ⟨t, ?_, ?_⟩ <;> simp only [oneHost, manyHost, dif_neg hc]
    exacts [rfl, h]
  have nx : ∀ b : Sent C, Next keyed σ { σ with sent := σ.sent ++ [((s, v), l, b)] } := fun b => .inr ⟨rfl, _, hc.2, rfl⟩
  have key : (merge i g d e).key k s v = rowKey k d s v := rfl
  unfold Step
  simp only [oneHost, manyHost, dif_pos hc, key]
  by_cases hi : σ.sent.length = i ∧ (s, v) = g
  · obtain ⟨hi, rfl⟩ := hi
    have ei : (⟨σ.sent.length, hc.1⟩ : Fin Q) = i := Fin.ext hi
    rw [if_pos ⟨hi, rfl⟩, lawWith_map, law_ask, law_challenge k d (h.named hc.2), PMF.pure_map, ei]
    refine .inr ⟨{ t with held := (Timelock.Call.challenge (C := C) l M₀ M₁).step t.held }, ?_⟩
    have fr := h.fresh hi.le
    cases hr : rowKey k d s v with
    | none =>
      exact ⟨by simp, h.inv, h.mirror, h.named, h.reach, fun _ => .inr hr, fun c _ y hy => by simp [hr] at hy⟩
    | some y =>
      have hη : t.held = none := fr.resolve_right (by simp [hr])
      refine ⟨?_, h.inv.next (nx _), h.mirror, h.named, .inr (hit_append.2 (.inr ⟨hi, rfl⟩)),
        fun m => absurd m (by simp [hi]), fun c hc' z hz => ?_⟩
      · simp only [hη, Option.bind_some, if_true, merge, sideAt, Function.update_self]
        rfl
      · rw [hη] at hc'
        cases hc'
        rw [hr] at hz
        cases hz
        simp only [merge, sideAt, Function.update_self, if_true]
        exact List.mem_append_right _ (List.mem_singleton_self _)
  · obtain ⟨t', e1, kp⟩ := law_sealOn k (keyed := keyed) d hk h.mirror (h.inv.tests _ hc.2).1 (h.inv.dealt _ hc.2).1
      (e.1 ⟨_, hc.1⟩) l (if σ.sent.length < i then M₁ else M₀)
    rw [if_neg hi, lawWith_map, e1, PMF.pure_map]
    cases rowKey k d s v with
    | none => exact .inr ⟨t', by simp, h.still kp⟩
    | some y =>
      by_cases hl : σ.sent.length = i
      · have dead : ∀ b : Sent C, Dead i g ({ σ with sent := σ.sent ++ [((s, v), l, b)] } : p.ManyState K Lb C) :=
          fun b => ⟨fun m => (hit_append.1 m).elim (fun m => by simp [Hit, hl.symm ▸ List.getElem?_eq_none le_rfl] at m)
            fun m => hi m, .inl (by simp [hl])⟩
        refine .inl ⟨fun r hr => ?_, dead _⟩
        rw [(PMF.mem_support_pure_iff _ _).1 hr]
        exact dead _
      · have ne : (⟨σ.sent.length, hc.1⟩ : Fin Q) ≠ i := fun e => hl (congrArg Fin.val e)
        refine .inr ⟨t', ?_, h.inv.next (nx _), kp.1, fun m => kp.2.2 (h.named m), ?_, fun m => ?_, fun c hc' z hz => ?_⟩
        · simp only [merge, sideAt, ne, if_false, Function.update_of_ne ne, decide_eq_true_eq]
          rfl
        · exact h.reach.imp (fun m => by simp; omega) fun m => hit_append.2 (.inl m)
        · rw [kp.2.1]; exact h.fresh (by simp at m; omega)
        · exact List.mem_append_left _ (h.held c (kp.2.1 ▸ hc') z hz)

theorem sim_step (hk : keyed g.2) (h : Rel k keyed i g d σ t) (x : p.ManyCall K Lb C) : Step k keyed i g d e x σ t := by
  cases x with
  | game y => exact step_game k d e h y
  | keys s v =>
    obtain ⟨t', e1, kp⟩ := law_keys k d hk h.mirror s v
    refine .inr ⟨t', ?_, h.still kp⟩
    simp only [oneHost]
    rw [lawWith_map, e1, PMF.pure_map]
    rfl
  | name s v => exact step_name k d e hk h s v
  | challenge s v l M₀ M₁ => exact step_challenge k d e hk h s v l M₀ M₁
  | verdict s v l b => exact step_verdict k d e hk h s v l b
  | tag x => exact .inr ⟨t, by simp only [oneHost]; rw [lawWith_map, law_ask, law_tag, PMF.pure_map]; rfl, h⟩
  | mask x => exact .inr ⟨t, by simp only [oneHost]; rw [lawWith_map, law_ask, law_mask, PMF.pure_map]; rfl, h⟩
  | reject s v u =>
    refine .inr ⟨t, ?_, h⟩
    by_cases he : (s, v) = g
    · simp only [oneHost, manyHost, merge, he, if_true]
      rw [lawWith_map, law_ask, law_reject, PMF.pure_map]
    · simp only [oneHost, manyHost, merge, he, if_false]
      rfl

/-- Whatever the lock answers, the reduction's state moves as this game's states do. -/
theorem next_one (x : p.ManyCall K Lb C) (σ : p.ManyState K Lb C) (t : p.LockState K Lb) :
    ∀ r ∈ (lawWith (lockHost k keyed d) (oneHost k keyed i g e x σ) t).support, Next keyed σ r.1.2 := by
  have ofMap : ∀ {α : Type} (f : α → x.Reply Y × p.ManyState K Lb C) (q : LockProg p K Y Lb C α),
      (∀ a, Next keyed σ (f a).2) → ∀ r ∈ (lawWith (lockHost k keyed d) (f <$> q) t).support, Next keyed σ r.1.2 :=
    fun f q hf r hr => by
      obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 hr
      exact hf _
  have ofPure : ∀ a : x.Reply Y × p.ManyState K Lb C, Next keyed σ a.2 →
      ∀ r ∈ (lawWith (lockHost k keyed d) (pure a) t).support, Next keyed σ r.1.2 := fun a ha r hr => by
    rw [mem_lawWith_pure.1 hr]; exact ha
  cases x with
  | game y =>
    cases y with
    | testSeed => exact ofPure (none, σ) (.same σ)
    | testTail => exact ofPure (none, σ) (.same σ)
    | hashSeed s u y => exact ofPure (e.2.1 s u y, σ) (.same σ)
    | _ => simp only [oneHost]; exact ofMap _ _ fun _ => Next.game σ trivial
  | name s v =>
    simp only [oneHost]
    split_ifs
    exacts [ofMap _ _ fun _ => next_name s v σ, ofPure _ (next_name s v σ)]
  | challenge s v l M₀ M₁ =>
    simp only [oneHost]
    by_cases hc : σ.sent.length < Q ∧ (s, v) ∈ σ.game.tailTests
    · rw [dif_pos hc]
      refine ofMap _ _ fun a => ?_
      cases a with
      | none => exact .inl ⟨List.append_nil _, .inl rfl⟩
      | some b => exact .inr ⟨rfl, ((s, v), l, b), hc.2, rfl⟩
    · rw [dif_neg hc]; exact ofPure _ (.same σ)
  | _ => exact ofMap _ _ fun _ => .same σ
end Seed.Setup.Many
