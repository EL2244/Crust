import KeyMoves.Bytes.Proof.PlanAhead

/-! # A move with an act keeps the relation -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}
namespace Case
variable {X : Case F} {C : Picks (On T)} {i : Bool} {x : Act (On T)}

theorem trace_step {D : Design (On T)} {s s₁ : State (On T)} {tr y o} {k : ℕ → T.V} (h : ∀ k', Agree s.births (if i then 0 else k) k' → Trace D C k' (s :: tr))
    (c : Can (KeyMoves.step D C (if i then 0 else k) y s) (o, s₁)) (k') (e : Agree s₁.births (if i then 0 else y.handed k) k') :
    Trace D C k' (s₁ :: s :: tr) := by
  have w := (step_enrol (T := On T) k).1 (o, s₁) c
  have keep {g} (hg : (s.births g).isSome) : s₁.births g = s.births g ∧ y.handed k g = k g := by
    have := enrol_keeps (D := D) (s.births, k) y hg
    rwa [← w] at this
  have a : Agree s.births (if i then 0 else k) k' := fun g hg => Eq.trans (by cases i; exacts [(keep hg).2.symm, rfl]) (e g ((keep hg).1 ▸ hg))
  exact .step (x := y) (o := o) (h k' a) (step_keys (.inr a) ▸ c)
theorem mid_handed (k ev z) : (∀ P, midB (F := F) C i P (x.handed k) x ev z = midB C i P k x ev z) ∧ ∀ D, midT C i D (x.handed k) x z = midT C i D k x z := by
  cases hx : x.bears
  · rw [(handed_of (D := F.design) hx).1]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · cases x <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem mid_step (h : i = false ∨ readsKey x = false) (k ev z) :
    (∀ P, midB (F := F) C i P k x ev z = (fun r => (r.1, r.2.1, r.2.2, z.2)) <$> step P C (if i then 0 else k) x ev z.1) ∧
    ∀ D, midT C i D k x z = (fun r => (r.1, r.2, z.2)) <$> KeyMoves.step D C (if i then 0 else k) x z.1 := by
  cases i
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · replace h := h.resolve_left nofun
    cases x <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | cases h

variable (X C i) in
/-- The parts of a move, with the step of either world. -/
def MidOk (x : Act (On T)) : Prop := ∀ k u s s' m m' tr b₀ ev, X.Start C (if i then 0 else k) u s s' tr b₀ x → X.Named u.book m m' → let y := b₀.act X.G s'.veil x
  ∃ (o : Option (List (Need T))) (P : Term T → Prop) (A : Book F → Prop) (M : Book F → Act (On T) → Desk F → Prop),
    X.Sim (X.Calm s' tr) u (needs X.G.P s x) o (fun v => List.Forall₂ (X.Tied v.book)) ∧ (o.getD []).length ≤ 256 + x.strings.length ∧
    (∀ b e (v : View T), v.state = s'.veil → u.book ≤ b → X.Fine b → (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
      X.Says C i b s' e (Tr.needs X.G v y) fun l _ => l = o.getD []) ∧
    (∀ σ, P σ → X.Sound s' tr σ ∧ ∀ k, σ ≠ .cap k) ∧
    (∀ u₁, X.Next (X.Calm s' tr) u u₁ → X.Tries (fun σ => X.Calm s' tr σ ∨ P σ) u₁ (pads' X.G.P s x) A) ∧
    (∀ b e (v : View T), v.state = s'.veil → u.book ≤ b → X.Fine b → A b → (∀ σ, u.book.Has σ → Prompt σ → e.book.Has σ) →
      X.Says C i b s' e (Tr.mend X.G v x y) fun y' e' => M b y' e' ∧ ∀ σ, P σ → b.Has σ → Prompt σ → e'.book.Has σ) ∧
    (∀ b y' e, M b y' e → y'.handed = x.handed) ∧
    ∀ u₁ y' e, X.Base C (if i then 0 else k) u₁ s s' tr → u.book ≤ u₁.book → u₁.mode = modeOf X.G s x u₁.book → A u₁.book → M u₁.book y' e → X.Pub u₁.book e s' →
      ((∀ n ∈ o.getD [], X.Pass u₁.signed ev n) → ∀ n ∈ o.getD [], X.Proved s' n) → ∃ S, X.Done (X.Calm s' tr) (fun c => S (c.1, c.2.1)) u₁ (midB C i X.G.P k x ev (s, m))
        (if (∀ n ∈ o.getD [], X.Pass u₁.signed ev n) ∧ ¬ Tr.Capped (F := F) s'.veil y then val X.t (midT (X.G.picks C) i X.G.D k y' (s', m')) else none)
        fun v a c => X.Post C i u₁ s' tr y' S v (a.1, a.2.1, a.2.2.1) (c.1, c.2.1) ∧ (X.Fine v.book → u₁.book ≤ v.book → X.Named v.book a.2.2.2 c.2.2) ∧
          (c.2.1 = s' ∧ y'.handed k = k ∨ Can (KeyMoves.step X.G.D (X.G.picks C) (if i then 0 else k) y' s') (c.1, c.2.1))
theorem Done.some {α β : Type} {S₀ S u c o} {R R' : Store F → α → β → Prop} (h : X.Done S₀ S u c o R) (k : ∀ v a b, o = some b → R v a b → R' v a b) :
    X.Done S₀ S u c o R' := fun w g => by
  obtain ⟨w', m⟩ := h w g
  refine ⟨w', ?_⟩
  revert m; rcases (X.run c u).1 with _ | a <;> rcases o with _ | b <;> intro m
  exacts [m, m, m, ⟨m.1, k _ _ _ rfl m.2⟩]
theorem StepOk.mid (h : X.StepOk C i x) (hx : i = false ∨ readsKey x = false) : X.MidOk C i x := fun k u s s' m m' tr b₀ ev st nm => by
  obtain ⟨o, P, A, M, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h _ u s s' tr b₀ ev st
  refine ⟨o, P, A, M, h1, h2, h3, h4, h5, h6, fun b y e c => (h7 b y e c).1, fun u₁ y' e b le md a c pub pr => ?_⟩
  obtain ⟨S, d⟩ := h8 u₁ y' e b le md a c pub pr
  refine ⟨S, ?_⟩
  rw [(mid_step hx k ev _).1, (mid_step (F := F) (hx.imp_right (h7 _ _ _ c).2.trans) k ev _).2, val_map, ← Option.map_none (fun r : _ × State (On T) => (r.1, r.2, m')),
    ← apply_ite (Option.map _)]
  refine (d.some (R' := fun v a c => X.Post C i u₁ s' tr y' S v a c ∧ Can (KeyMoves.step X.G.D (X.G.picks C) (if i then 0 else k) y' s') c) fun v a c e p => ⟨p, ?_⟩).map
    (fun _ _ => id) fun v a c p => ⟨p.1, fun f l => nm.up f (le.trans l), .inr p.2⟩
  split at e
  exacts [.of_val e, nomatch e]
theorem ReadOk.mid (h : X.ReadOk C x) (hx : readsKey x = true) : X.MidOk C true x := fun k u s s' m m' tr b₀ ev st nm => by
  have e : needs (F := F) X.G.P s x = pure [] ∧ pads' (F := F) X.G.P s x = pure () ∧ ¬ Tr.Capped (F := F) s'.veil (b₀.act X.G s'.veil x) ∧
      tagsOnly (b₀.act X.G s'.veil x) = true ∧ (b₀.act X.G s'.veil x).handed k = k ∧ (∀ b, modeOf X.G s x b = {}) ∧ ∀ v : View T,
        Tr.needs X.G v (b₀.act X.G s'.veil x) = pure [] ∧ Tr.mend X.G v x (b₀.act X.G s'.veil x) = pure (b₀.act X.G s'.veil x) := by
    cases x <;> first | exact ⟨rfl, rfl, id, rfl, rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩ | cases hx
  refine ⟨some [], fun _ => False, fun _ => True, fun _ y' _ => y' = b₀.act X.G s'.veil x, e.1 ▸ Sim.pure .nil, Nat.zero_le _, fun b e' v _ _ _ _ => ?_, nofun,
    fun u₁ _ => e.2.1 ▸ Tries.pure, fun b e' v _ _ _ _ _ => ?_, fun _ _ _ e => e ▸ (act_shape ..).1, fun u₁ y' _ b le md _ c pub _ => ⟨fun _ _ => False, ?_⟩⟩
  · rw [(e.2.2.2.2.2.2 v).1]; exact .pure fun _ _ => rfl
  · rw [(e.2.2.2.2.2.2 v).2]; exact .pure fun _ _ => ⟨rfl, nofun⟩
  subst c
  rw [if_pos ⟨nofun, e.2.2.1⟩]
  refine .of (Sim.ends (h k u₁ s s' m m' tr b₀ ev ⟨b, md.trans (e.2.2.2.2.2.1 _), st.kept.up le, st.le.trans le, st.open, st.wire⟩ (nm.up b.fine le))
    fun v a c _ n r => ⟨?_, fun _ _ => r.2.2.2.2, .inl ⟨r.2.2.2.1, e.2.2.2.2.1⟩⟩)
  obtain ⟨r₁, r₂, r₃, r₄, -⟩ := r
  exact Post.tags (t := []) (l := []) e.2.2.2.1 b n.wf n.fine n.le r₁ (r₃ ▸ r₄ ▸ b.rel.up n.fine n.le) (by rw [r₄]) (by simp [r₄]) nofun (by simp [r₄]) nofun n.signed r₂
end Case

end KeyMoves.Bytes
