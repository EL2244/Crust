import LargeTables.Proof.Engine.Facts.Upto

/-! Facts on runs that hold with or without a clash. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' : Pub G} {τ τ' : Log G}

variable (C X) in
structure RunBase (z : Pub G) (j : G.H) (n : ℕ) (p : Past G) (a : Status) : Prop where
  honest : j ∉ C
  known : z.known.isSome
  shaped : Shaped j p
  tabled : Tabled z p
  stage : p.L.taken ≤ p.L.levels + 4 ∧ (a = .passed ↔ p.L.taken = p.L.levels + 4)
  said : (z.said j n).length = min (p.L.taken + 1) (p.L.levels + 4)
  count : n ≤ z.salts.count j ∧ (n = z.salts.count j → z.salts.newest j = none)
  named : ∃ x y, X x = some y ∧ y.prog = p.L.prog ∧ z.tab (.name x) = some p.L.rid ∧ y.salt j ∈ z.drawn ∧ (¬ z.clash → z.salts.newest j ≠ some (y.salt j))
variable (C X) in
structure Base (z : Pub G) : Prop where
  runs : ∀ j n p a, z.runs j n = some (p, a) → RunBase C X z j n p a
  newest : ∀ j g, z.salts.newest j = some g → j ∉ C ∧ z.known.isSome ∧ g ∈ z.drawn
  run : ∀ rid j n, z.run rid j = some n → ∃ p a, z.runs j n = some (p, a) ∧ p.L.rid = rid
/-- Runs go on, and what was said stays. -/
structure Goes (s s' : Pub G) : Prop where
  runs : ∀ j n p a, s.runs j n = some (p, a) → ∃ p' a', s'.runs j n = some (p', a') ∧ p.Le p' ∧ (a ≠ .live → p' = p ∧ a' = a) ∧ s.said j n <+: s'.said j n
  results : ∀ j n p, s.runs j n = some (p, .passed) → s'.results j n = s.results j n

theorem RunBase.mono {j n p a} (h : RunBase C X s j n p a) (k : Later s s') (e₁ : s'.salts = s.salts) (e₂ : s'.said j n = s.said j n) : RunBase C X s' j n p a :=
  ⟨h.honest, by rw [k.known h.known]; exact h.known, h.shaped, h.tabled.mono k, h.stage, e₂ ▸ h.said, e₁ ▸ h.count,
    let ⟨x, y, a, b, c, d, e⟩ := h.named; ⟨x, y, a, b, k.tab _ _ c, k.drawn d, fun w => e₁ ▸ e fun v => w (k.clash v)⟩⟩
/-- A step that leaves runs, salts and messages. -/
theorem Base.same (h : Base C X s) (k : Later s s') (e₁ : s'.salts = s.salts) (e₂ : s'.said = s.said) (e₃ : s'.runs = s.runs) (e₄ : s'.run = s.run)
    (e₅ : s'.results = s.results) : Base C X s' ∧ Goes s s' :=
  ⟨⟨fun j n p a e => (h.runs j n p a (e₃ ▸ e)).mono k e₁ (by rw [e₂]),
    fun j g e => let ⟨a, b, c⟩ := h.newest j g (e₁ ▸ e); ⟨a, by rw [k.known b]; exact b, k.drawn c⟩, by rw [e₃, e₄]; exact h.run⟩,
    fun j n p a e => ⟨p, a, e₃ ▸ e, (h.runs j n p a e).shaped.le, fun _ => ⟨rfl, rfl⟩, by rw [e₂]⟩, fun _ _ _ _ => by rw [e₅]⟩
/-- A step that moves one live run. -/
theorem Base.move (h : Base C X s) (k : Later s s') {i n p p' a} (hp : s.runs i n = some (p, .live)) (e₁ : s'.salts = s.salts)
    (e₂ : ∀ j m, ¬ (j = i ∧ m = n) → s'.said j m = s.said j m ∧ s'.results j m = s.results j m) (e₃ : s'.runs = put s.runs i n (some (p', a))) (e₄ : s'.run = s.run)
    (le : p.Le p') (sh : Shaped i p') (tb : Tabled s' p') (st : p'.L.taken ≤ p'.L.levels + 4 ∧ (a = .passed ↔ p'.L.taken = p'.L.levels + 4))
    (sd : (s'.said i n).length = min (p'.L.taken + 1) (p'.L.levels + 4)) (pre : s.said i n <+: s'.said i n) : Base C X s' ∧ Goes s s' := by
  have b := h.runs i n p _ hp
  refine ⟨⟨fun j m q c e => ?_, fun j g e => let ⟨a, b, c⟩ := h.newest j g (e₁ ▸ e); ⟨a, by rw [k.known b]; exact b, k.drawn c⟩, fun rid j m e => ?_⟩,
    fun j m q c e => ?_, fun j m q e => ?_⟩
  · rw [e₃] at e
    rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, w⟩ | ⟨w, w'⟩
    · cases w.symm.trans e
      obtain ⟨x, y, a, b', c, d, e⟩ := b.named
      exact ⟨b.honest, by rw [k.known b.known]; exact b.known, sh, tb, st, sd, e₁ ▸ b.count,
        x, y, a, b'.trans le.prog, le.rid ▸ k.tab _ _ c, k.drawn d, fun w => e₁ ▸ e fun v => w (k.clash v)⟩
    · exact (h.runs j m q c (w' ▸ e)).mono k e₁ (e₂ j m w).1
  · obtain ⟨q, c, w, r⟩ := h.run rid j m (e₄ ▸ e)
    rw [e₃]
    rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, v⟩ | ⟨v, v'⟩
    · cases hp.symm.trans w; exact ⟨_, _, v, le.rid ▸ r⟩
    · exact ⟨q, c, v' ▸ w, r⟩
  · rw [e₃]
    rcases put_cases s.runs i n (some (p', a)) j m with ⟨rfl, rfl, v⟩ | ⟨v, v'⟩
    · cases hp.symm.trans e; exact ⟨_, _, v, le, fun w => absurd rfl w, pre⟩
    · exact ⟨q, c, v' ▸ e, (h.runs j m q c e).shaped.le, fun _ => ⟨rfl, rfl⟩, by rw [(e₂ j m v).1]⟩
  · exact (e₂ j m (by rintro ⟨rfl, rfl⟩; cases hp.symm.trans e)).2
theorem Base.free (h : Base C X s) {i g} (e : s.salts.newest i = some g) : s.runs i (s.salts.count i) = none := by
  rcases w : s.runs i (s.salts.count i) with _ | ⟨p, a⟩
  · rfl
  · cases e.symm.trans ((h.runs _ _ _ _ w).count.2 rfl)

theorem Step.base {c r} (k : Step C C' X s τ c r s' τ') (h : Base C X s) : Base C X s' ∧ Goes s s' := by
  have g := k.grows
  cases k with
  | draw i a hi hk =>
    refine ⟨⟨fun j n p b e => ?_, fun j u e => ?_, h.run⟩, fun j n p a e => ⟨p, a, e, (h.runs j n p a e).shaped.le, fun _ => ⟨rfl, rfl⟩, List.prefix_rfl⟩,
      fun _ _ _ _ => rfl⟩
    · have b := h.runs j n p b e
      obtain ⟨x, y, a₁, a₂, a₃, a₄, a₅⟩ := b.named
      refine ⟨b.honest, b.known, b.shaped, b.tabled.mono g, b.stage, b.said, ?_, x, y, a₁, a₂, a₃, g.drawn a₄, fun w => ?_⟩
      · have := b.count
        by_cases u : j = i
        · subst u; simp only [Pub.drew, Salts.draw, update_self]; omega
        · simpa only [Pub.drew, Salts.draw, update_of_ne u]
      · by_cases u : j = i
        · subst u; simp only [Pub.drew, Salts.draw, update_self]
          intro v; cases v; exact w (.inr (.inl a₄))
        · simp only [Pub.drew, Salts.draw, update_of_ne u]; exact a₅ fun v => w (.inl v)
    · by_cases w : j = i
      · subst w; simp only [Pub.drew, Salts.draw, update_self] at e; cases e; exact ⟨hi, hk, .inl rfl⟩
      · simp only [Pub.drew, Salts.draw, update_of_ne w] at e
        obtain ⟨a, b, c⟩ := h.newest j u e; exact ⟨a, b, .inr c⟩
  | start i x priv y rid m p s₁ hx hs _ ha hp e =>
    subst e
    have fr := h.free hs
    obtain ⟨n₁, n₂, n₃⟩ := h.newest i _ hs
    have ne {j n q a} (e : s.runs j n = some (q, a)) : ¬ (j = i ∧ n = s.salts.count i) := by rintro ⟨rfl, rfl⟩; cases fr.symm.trans e
    have sd {j n} (w : ¬ (j = i ∧ n = s.salts.count i)) : (((s.hashed X (.name x) rid).begun i p).say i (s.salts.count i) m).said j n = s.said j n :=
      (put_ne _ _ w).trans (put_ne _ _ w)
    have rd : p.L.rid = rid := by rw [hp]; rfl
    refine ⟨⟨fun j n q a e => ?_, fun j u e => ?_, fun r j n e => ?_⟩, fun j n q a e => ⟨q, a, (put_ne _ _ (ne e)).trans e,
      (h.runs j n q a e).shaped.le, fun _ => ⟨rfl, rfl⟩, by rw [sd (ne e)]⟩, fun _ _ _ _ => rfl⟩
    · rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j n with ⟨rfl, rfl, w⟩ | ⟨w, w'⟩
      · cases w.symm.trans e
        subst hp
        refine ⟨n₁, n₂, (shaped_born (s' := s)).1, shaped_born.2, by simp [Pub.born], ?_, ⟨le_rfl, fun _ => update_self ..⟩,
          x, y, hx, rfl, by simp [Pub.say, Pub.begun, Pub.set, Pub.hashed, Pub.born], n₃, fun _ => ?_⟩
        · simp [Pub.say, Pub.begun, Pub.born, Pub.hashed]
        · change update s.salts.newest j none j ≠ _; simp
      · have b := h.runs j n q a (w' ▸ e)
        obtain ⟨x', y', a₁, a₂, a₃, a₄, a₅⟩ := b.named
        have nw : ∀ u, update s.salts.newest i none j = some u → s.salts.newest j = some u := fun u v => by
          by_cases t : j = i
          · subst t; simp at v
          · rwa [update_of_ne t] at v
        refine ⟨b.honest, b.known, b.shaped, b.tabled.mono g, b.stage, sd w ▸ b.said, ⟨b.count.1, fun v => ?_⟩, x', y', a₁, a₂, g.tab _ _ a₃, a₄,
          fun v t => a₅ (fun u => v (g.clash u)) (nw _ t)⟩
        rcases t : update s.salts.newest i none j with _ | u
        · exact t
        · cases (b.count.2 v).symm.trans (nw u t)
    · have : s.salts.newest j = some u := by
        change update s.salts.newest i none j = _ at e
        by_cases t : j = i
        · subst t; simp at e
        · rwa [update_of_ne t] at e
      exact h.newest j u this
    · change update s.run p.L.rid (update (s.run p.L.rid) i (some (s.salts.count i))) r j = _ at e
      by_cases t : r = p.L.rid ∧ j = i
      · obtain ⟨rfl, rfl⟩ := t
        simp only [update_self] at e; cases e; exact ⟨p, .live, put_self .., rfl⟩
      · have : s.run r j = some n := by
          by_cases u : r = p.L.rid
          · subst u; rwa [update_self, update_of_ne fun v => t ⟨rfl, v⟩] at e
          · rwa [update_of_ne u] at e
        obtain ⟨q, a, w, v⟩ := h.run r j n this
        exact ⟨q, a, (put_ne _ _ (ne w)).trans w, v⟩
  | undue i n e p hp | failed i n e p _ hp =>
    have b := h.runs i n p _ hp
    exact h.move g hp rfl (fun _ _ _ => ⟨rfl, rfl⟩) rfl rfl b.shaped.le b.shaped (b.tabled.mono g) (by simpa using b.stage) b.said List.prefix_rfl
  | stopped i n e p _ s₁ hp _ _ k =>
    have b := h.runs i n p _ hp
    rw [k.frame] at g ⊢
    exact h.move g hp rfl (fun _ _ _ => ⟨rfl, rfl⟩) rfl rfl b.shaped.le b.shaped (b.tabled.mono g) (by simpa using b.stage) b.said List.prefix_rfl
  | sent i n e p _ L s₁ m s₂ hp d _ k w e' =>
    subst e'
    have b := h.runs i n p _ hp
    obtain ⟨a₁, a₂, a₃, a₄⟩ := k.shaped d b.shaped (b.tabled.mono later_tested)
    have t := k.next.2.2.2.2; have lv : L.levels = p.L.levels := a₂.levels.symm
    replace a₃ := a₃.mono ((later_went (C := C) (i := i) (n := n) (p := p.next L)).trans (later_say (i := i) (n := n) (m := m)))
    rw [k.frame] at g a₃ ⊢
    refine h.move g hp rfl (fun _ _ v => ⟨put_ne _ _ v, rfl⟩) rfl rfl a₂ a₁ a₃ ⟨?_, ?_⟩ ?_ ?_
    · change L.taken ≤ L.levels + 4; omega
    · exact ⟨fun v => (by cases v), fun v => absurd v w⟩
    · change (put s.said i n (s.said i n ++ [m]) i n).length = min (L.taken + 1) (L.levels + 4)
      have := b.said; simp only [put_self, List.length_append, List.length_singleton]; omega
    · change _ <+: put s.said i n (s.said i n ++ [m]) i n; simp
  | first i n e p _ L s₁ s₂ m r hp d _ k w e' f | later i n e p _ L s₁ s₂ r hp d _ k w e' f =>
    subst e'
    have b := h.runs i n p _ hp
    obtain ⟨a₁, a₂, a₃, a₄⟩ := k.shaped d b.shaped (b.tabled.mono later_tested)
    have t := k.next.2.2.2.2; have lv : L.levels = p.L.levels := a₂.levels.symm
    rw [k.frame] at g a₃ ⊢
    refine h.move g hp rfl (fun _ _ v => ⟨rfl, put_ne _ _ v⟩) rfl rfl a₂ a₁ ⟨a₃.1, a₃.2⟩ ⟨w.le, fun _ => w, fun _ => rfl⟩ ?_ List.prefix_rfl
    change (s.said i n).length = min (L.taken + 1) (L.levels + 4)
    have := b.said; omega
  | _ => exact h.same g rfl rfl rfl rfl rfl
theorem Reach.base {z τ} (h : Reach C C' X z τ) : Base C X z :=
  h.steps (I := fun z _ => Base C X z) ⟨by simp, by simp, by simp⟩ fun _ _ _ _ _ _ _ b k => (k.base b).1

end LargeTables.Engine
