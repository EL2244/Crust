import Common.Threshold.Proof.Rounds.Keys.Net
/-! # The toy of keys: what the moves of the cheaters leave, and one round of the coordinator -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ} {Φ : Setting F G N} {g : Hash G → F}
variable {s : ℕ} {M : Model (scheme Φ .none)} {c c' c'' : State Φ} {j : Fin N}

/-- What all moves leave. -/
structure Grow (c c' : State Φ) : Prop where
  log : c.log.events <:+ c'.log.events
  arrived : ∀ d j m, ¬ c'.log.Corrupt j → Arrived c d j m → Arrived c' d j m
  around : ∀ d j m, ¬ c'.log.Corrupt j → Around c d j m → Around c' d j m
  job : ∀ j r t, (c.state j).job r = some t → (c'.state j).job r = some t
  view : ∀ j r C, (c.state j).view r = some C → (c'.state j).view r = some C
theorem Grow.refl : Grow c c := ⟨List.suffix_rfl, fun _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ => id⟩
theorem Grow.honest (h : Grow c c') (n : ¬ c'.log.Corrupt j) : ¬ c.log.Corrupt j := fun q => n (h.log.subset q)
theorem Grow.trans (a : Grow c c') (b : Grow c' c'') : Grow c c'' :=
  ⟨a.log.trans b.log, fun d j m n q => b.arrived d j m n (a.arrived d j m (b.honest n) q),
    fun d j m n q => b.around d j m n (a.around d j m (b.honest n) q), fun j r t q => b.job j r t (a.job j r t q),
    fun j r t q => b.view j r t (a.view j r t q)⟩
/-- Erased in a run of another coordinator. -/
abbrev Gone (s : ℕ) (c : State Φ) (j : Fin N) (h : Holding (types F G N)) : Prop := Erased c.log (·.unpair.1 ≠ s) j h
/-- What is left of machine `j` while it takes no step in a run of the coordinator. -/
structure Drift (s : ℕ) (j : Fin N) (c c' : State Φ) : Prop where
  log : c.log.events <:+ c'.log.events
  own : ∀ r, r.unpair.1 = s → (c'.state j).job r = (c.state j).job r ∧ (c'.state j).view r = (c.state j).view r ∧
    (c'.state j).nonce r = (c.state j).nonce r ∧
    ((c.state j).held r = none → (c'.state j).held r = none ∧ (c'.state j).value r = (c.state j).value r)
  keep : ∀ r h, (c.state j).held r = some h → (c'.state j).held r = some h ∨ Gone s c' j h
  started : ∀ r t, r.unpair.1 = s → c'.log.Started j r t → c.log.Started j r t
  noted : ∀ r t, r.unpair.1 = s → c'.log.Noted j r t → c.log.Noted j r t
theorem Drift.refl : Drift s j c c :=
  ⟨List.suffix_rfl, fun _ _ => ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩⟩, fun _ _ => .inl, fun _ _ _ => id, fun _ _ _ => id⟩
theorem Drift.trans (a : Drift s j c c') (b : Drift s j c' c'') : Drift s j c c'' := by
  refine ⟨a.log.trans b.log, fun r e => ?_, fun r h q => ?_, fun r t e q => a.started r t e (b.started r t e q),
    fun r t e q => a.noted r t e (b.noted r t e q)⟩
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := a.own r e
    obtain ⟨b₁, b₂, b₃, b₄⟩ := b.own r e
    exact ⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, fun q => ⟨(b₄ (a₄ q).1).1, (b₄ (a₄ q).1).2.trans (a₄ q).2⟩⟩
  · exact (a.keep r h q).elim (b.keep r h) fun e => .inr (e.suffix b.log fun _ => id)
theorem Drift.holds (a : Drift s j c c') {r h} (q : (c.state j).held r = some h ∨ Gone s c j h) :
    (c'.state j).held r = some h ∨ Gone s c' j h := q.elim (a.keep r h) fun e => .inr (e.suffix a.log fun _ => id)

section
variable {i : Fin N} {run : ℕ} {x : Command (types F G N) ⊕ In G N} {y : Result F G N}
theorem Net.nojob (h : Net c) (hi : ¬ c.log.Corrupt i) (fresh : x.isLeft → ∀ t, ¬ c.log.Started i run t) (l : x.isLeft) :
    (c.state i).job run = none := by
  cases q : (c.state i).job run with
  | none => rfl
  | some t => exact absurd ((h.sound i hi).job _ _ q) (fresh l t)
theorem grow_step (h : Net c) (hi : ¬ c.log.Corrupt i) (fresh : x.isLeft → ∀ t, ¬ c.log.Started i run t)
    (e : Effect Φ i run (reading c i) x y) : Grow c (stepped c i run x y) := by
  have K := e.keeps (h.nojob hi fresh)
  refine ⟨stepped_suffix, fun d j m _ => (stepped_arrived e).2, fun d j m _ q => (stepped_around e).2 (.inl q),
    fun j r t q => ?_, fun j r t q => ?_⟩ <;> by_cases hj : j = i
  · subst hj; rw [stepped_self]; exact (K r).1 _ q
  · rwa [stepped_ne hj]
  · subst hj; rw [stepped_self]; exact (K r).2.1 _ q
  · rwa [stepped_ne hj]
/-- A step keeps a share, or erases it on receipts. -/
theorem step_held (h : Net c) (hi : ¬ c.log.Corrupt i) (e : Effect Φ i run (reading c i) x y) {r t}
    (q : (c.state i).held r = some t) : y.2.1.held r = some t ∨ x = .inr .erase ∧ (∃ a v, (c.state i).job run = some (.reshare t a v) ∧
      v.1 = r) ∧ Erased (stepped c i run x y).log (· = run) i t := by
  have S := h.sound i hi
  cases e with
  | finish q₁ q₂ q₃ =>
    left
    by_cases hr : r = run
    · subst hr
      obtain ⟨_, _, _, _, _, p₁, p₂, v, v', -⟩ := S.held _ _ q
      obtain rfl := Option.some.inj (p₁.symm.trans q₁)
      obtain ⟨-, rfl, -⟩ : _ ∧ _ ∧ _ := by simpa only [Option.some.injEq, Prod.mk.injEq] using p₂.symm.trans q₂
      obtain rfl := Option.some.inj (v.symm.trans q₃)
      simp only [update_self]; rw [v']
    · simpa only [update_of_ne hr] using q
  | @erase h' a' v q₁ q₂ q₃ =>
    by_cases hr : r = v.1
    · subst hr
      obtain rfl := Option.some.inj (q₂.symm.trans q)
      exact .inr ⟨rfl, ⟨a', v, q₁, rfl⟩, run, a', v, rfl, started_suffix' stepped_suffix (S.job _ _ q₁),
        stepped_noted.2 (.inl ⟨rfl, rfl, by simp⟩), ⟨S.member q, q₃.1⟩, q₃.2.trans (card_le_card
        (monotone_filter_right _ fun d _ m cl => got_suffix stepped_suffix ((h.sound d fun z =>
          (clean_iff _ _).1 cl (stepped_corrupt.2 z)).receipt i _ _ _ (.inr (mem_reading.1 m))) fun _ _ _ => id))⟩
    · exact .inl (by simpa only [Store.erase, update_of_ne hr] using q)
  | _ => exact .inl q
theorem drift_step (h : Net c) (hi : ¬ c.log.Corrupt i) (fresh : x.isLeft → ∀ t, ¬ c.log.Started i run t)
    (e : Effect Φ i run (reading c i) x y) (far : j ≠ i ∨ run.unpair.1 ≠ s) : Drift s j c (stepped c i run x y) := by
  have ne : ∀ r, r.unpair.1 = s → ¬ (i = j ∧ run = r) := by
    rintro r a ⟨rfl, rfl⟩; exact far.elim (fun q => q rfl) fun q => q a
  refine ⟨stepped_suffix, fun r a => ?_, fun r t q => ?_,
    fun r t a q => (stepped_started.1 q).resolve_left fun p => ne r a ⟨p.1, p.2.1⟩,
    fun r t a q => (stepped_noted.1 q).resolve_left fun p => ne r a ⟨p.1, p.2.1⟩⟩ <;> by_cases hj : j = i
  · subst hj
    have hr : r ≠ run := fun q => ne r a ⟨rfl, q.symm⟩
    obtain ⟨k₁, k₂, k₃⟩ := (e.keeps (h.nojob hi fresh) r).2.2 hr
    rw [stepped_self]
    refine ⟨k₁, k₂, k₃, fun q => ?_⟩
    cases e with
    | accept => exact ⟨q, update_of_ne hr ..⟩
    | finish => exact ⟨(update_of_ne hr ..).trans q, rfl⟩
    | @erase _ _ v _ p =>
      have : r ≠ v.1 := by rintro rfl; exact absurd (q.symm.trans p) nofun
      exact ⟨(update_of_ne this ..).trans q, update_of_ne this ..⟩
    | _ => exact ⟨q, rfl⟩
  · rw [stepped_ne hj]; exact ⟨rfl, rfl, rfl, fun q => ⟨q, rfl⟩⟩
  · subst hj
    rw [stepped_self]
    exact (step_held h hi e q).imp_right fun p => p.2.2.suffix List.suffix_rfl fun _ z => z ▸ far.resolve_left fun q => q rfl
  · rw [stepped_ne hj]; exact .inl q
end

abbrev Lead (Φ : Setting F G N) := coordinator Φ .none
abbrev Post (Φ : Setting F G N) := Mail (scheme Φ .none)
/-- The kinds of move, for this scheme. -/
theorem moves_cases {a b : Post Φ × State Φ} (m : Moves g (Lead Φ) s M a b) :
    (∃ i run x k, let y := result Φ .none g i run x k (a.2.state i) a.2.shared.2
      ¬ a.2.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ a.2.log.Started i run t) ∧ b.2 = stepped a.2 i run x y ∧
      (run.unpair.1 ≠ s ∧ b.1 = a.1 ∨ run.unpair.1 = s ∧ a.1 i = some ((run, x), none) ∧ b.1 i = some ((run, x), some (some y.1)) ∧
        ∀ j ≠ i, b.1 j = a.1 j)) ∨
    (∃ i x, b.2 = a.2 ∧ x.1.unpair.1 = s ∧ a.1 i = some (x, none) ∧ b.1 i = some (x, some none) ∧ (∀ j ≠ i, b.1 j = a.1 j) ∧
      ¬ (¬ a.2.log.Corrupt i ∧ M.allows a.2.log i x.1 x.2 ∧ (x.2.isLeft → ∀ t, ¬ a.2.log.Started i x.1 t))) ∨
    b.1 = a.1 ∧ b.2.state = a.2.state ∧ (Net a.2 → Net b.2) ∧ Grow a.2 b.2 ∧ ∀ j, Drift s j a.2 b.2 := by
  cases m with
  | foreign l _ st =>
    obtain ⟨a, b, k, -, e⟩ := steps_result st
    exact .inl ⟨_, _, _, k, a, b, e, .inl ⟨l, rfl⟩⟩
  | carry l u _ st =>
    obtain ⟨a, b, k, e', e⟩ := steps_result st
    exact .inl ⟨_, _, _, k, a, b, e, .inr ⟨l, u, by simp [e'], fun j hj => by simp [hj]⟩⟩
  | refused l u n => exact .inr (.inl ⟨_, (_, _), rfl, l, u, by simp, fun j hj => by simp [hj], n⟩)
  | replay n => exact absurd trivial n
  | @corrupt u c i =>
    have suf : c.log.events <:+ (c.log.add (.corrupt i)).events := List.suffix_cons _ _
    exact .inr (.inr ⟨rfl, rfl, fun h => h.corrupt i, ⟨suf, fun _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ _ => id, fun _ _ _ => id⟩,
      fun j => ⟨suf, fun _ _ => ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩⟩, fun _ _ => .inl, fun _ _ _ q => (started_corrupt ..).1 q,
        fun _ _ _ => by simp [Log.Noted, Log.add]⟩⟩)
  | ideal w r =>
    obtain ⟨p, q⟩ := ideal_cases w r
    exact .inr (.inr ⟨rfl, rfl, fun h => h.shared p, ⟨List.suffix_rfl, fun d j m n => Or.imp_left (q (d, j, m) n).2,
      fun d j m n z => z.elim (fun z => ((q (d, j, m) n).1 z).imp_right .inl) fun z => .inr (z.imp_left (q (d, j, m) n).2),
      fun _ _ _ => id, fun _ _ _ => id⟩,
      fun j => ⟨List.suffix_rfl, fun _ _ => ⟨rfl, rfl, rfl, fun h => ⟨h, rfl⟩⟩, fun _ _ => .inl, fun _ _ _ => id, fun _ _ _ => id⟩⟩)
theorem result_effect (i run x k) : Effect Φ i run (reading c i) x (result Φ .none g i run x k (c.state i) c.shared.2) := effect ..
theorem Net.moves {a b : Post Φ × State Φ} (h : Net a.2) (m : Moves g (Lead Φ) s M a b) : Net b.2 ∧ Grow a.2 b.2 := by
  rcases moves_cases m with ⟨i, run, x, k, p, q, e, -⟩ | ⟨_, _, e, -⟩ | ⟨-, -, p, q, -⟩
  · rw [e]; exact ⟨h.step p q (result_effect ..), grow_step h p q (result_effect ..)⟩
  · rw [e]; exact ⟨h, .refl⟩
  · exact ⟨p h, q⟩
theorem Net.plays {a b : Post Φ × State Φ} (h : Net a.2) (p : Plays g (Lead Φ) s M a b) : Net b.2 ∧ Grow a.2 b.2 := by
  induction p with
  | refl => exact ⟨h, .refl⟩
  | tail _ m ih => exact ⟨(ih.1.moves m).1, ih.2.trans (ih.1.moves m).2⟩
variable (g s) in
/-- Between `c` and `c'`, machine `j` took one step in the coordinator's runs, on `x` and with the result `y`. -/
def Did (j : Fin N) (x : Input (scheme Φ .none)) (c c' : State Φ) (y : Result F G N) : Prop := ∃ a k,
  Net a ∧ Grow c a ∧ Drift s j c a ∧ ¬ a.log.Corrupt j ∧ (x.2.isLeft → ∀ t, ¬ a.log.Started j x.1 t) ∧
    y = result Φ .none g j x.1 x.2 k (a.state j) a.shared.2 ∧ Grow (stepped a j x.1 x.2 y) c' ∧ Drift s j (stepped a j x.1 x.2 y) c'
/-- An open request to an honest machine waits, or is carried once. -/
theorem split (free : ∀ w i run x, run.unpair.1 = s → M.allows w i run x) {a b : Post Φ × State Φ} (h : Net a.2)
    (p : Plays g (Lead Φ) s M a b) (hj : ¬ b.2.log.Corrupt j)
    (fresh : ∀ x, a.1 j = some (x, none) → x.2.isLeft → ∀ t, ¬ a.2.log.Started j x.1 t) :
    b.1 j = a.1 j ∧ Drift s j a.2 b.2 ∨
      ∃ x y, a.1 j = some (x, none) ∧ b.1 j = some (x, some (some y.1)) ∧ Did g s j x a.2 b.2 y := by
  induction p with
  | refl => exact .inl ⟨rfl, .refl⟩
  | @tail b d p m ih =>
    obtain ⟨nb, gb⟩ := h.plays p
    obtain ⟨-, gd⟩ := nb.moves m
    have far : d.1 j = b.1 j → Drift s j b.2 d.2 → d.1 j = a.1 j ∧ Drift s j a.2 d.2 ∨
        ∃ x y, a.1 j = some (x, none) ∧ d.1 j = some (x, some (some y.1)) ∧ Did g s j x a.2 d.2 y := fun e dr =>
      (ih (gd.honest hj)).imp (fun q => ⟨e.trans q.1, q.2.trans dr⟩) fun ⟨x, y, q₁, q₂, e', k, n, r₁, r₂, r₃, r₄, r₅, r₆, r₇⟩ =>
        ⟨x, y, q₁, e.trans q₂, e', k, n, r₁, r₂, r₃, r₄, r₅, r₆.trans gd, r₇.trans dr⟩
    have first : ∀ x, b.1 j = some (x, none) → a.1 j = some (x, none) ∧ Drift s j a.2 b.2 := fun x e =>
      (ih (gd.honest hj)).elim (fun q => ⟨q.1 ▸ e, q.2⟩) fun ⟨_, _, _, q, _⟩ => by rw [e] at q; cases q
    rcases moves_cases m with ⟨i, run, x, k, p₁, p₂, e, ⟨l, u⟩ | ⟨l, u₁, u₂, u₃⟩⟩ | ⟨i, x, e, l, u₁, u₂, u₃, n⟩ | ⟨e, -, -, -, dr⟩
    · exact far (by rw [u]) (e ▸ drift_step nb p₁ p₂ (result_effect ..) (.inr l))
    · by_cases hi : j = i
      · subst hi
        obtain ⟨q, dr⟩ := first _ u₁
        exact .inr ⟨_, _, q, u₂, b.2, k, nb, gb, dr, p₁, p₂, rfl, e ▸ .refl, e ▸ .refl⟩
      · exact far (u₃ j hi) (e ▸ drift_step nb p₁ p₂ (result_effect ..) (.inl hi))
    · by_cases hi : j = i
      · subst hi
        obtain ⟨q, dr⟩ := first _ u₁
        exact absurd ⟨e ▸ hj, free _ _ _ _ l, fun z t y => fresh x q z t (dr.started _ _ l y)⟩ n
      · exact far (u₃ j hi) (e ▸ .refl)
    · exact far (by rw [e]) (dr j)

/-! ## The book, erasures and requests to erase that wait -/
abbrev Entries (F G : Type) (N : ℕ) := Holding (types F G N) → Option (ℕ × (ℕ → G) × Finset (Fin N))
/-- The party accepted the commitments of the sharing `x`, and holds its share unless another coordinator moved the key. -/
def Holder (s : ℕ) (c : State Φ) (j : Fin N) (h : Holding (types F G N)) (x : ℕ) (C : ℕ → G) : Prop :=
  (c.state j).view x = some C ∧ ((c.state j).held x = some h ∨ Gone s c j h)
/-- What holds of the parties `good`, in whose name no false reply was heard. -/
structure Core (s : ℕ) (e : Entries F G N) (moved : Holding (types F G N) → Prop) (good : Fin N → Prop) (u : Post Φ) (c : State Φ) :
    Prop where
  holder : ∀ h x C D j, e h = some (x, C, D) → j ∈ D → good j → ¬ c.log.Corrupt j → Holder s c j h x C
  erased : ∀ j run h, run.unpair.1 = s → good j → c.log.Noted j run (.erased h) → moved h
  stale : ∀ j run h a v, run.unpair.1 = s → good j → ¬ c.log.Corrupt j → u j = some ((run, .inr .erase), none) →
    (c.state j).job run = some (.reshare h a v) → moved h ∧ ∀ C D, e h = some (v.1, C, D) → j ∉ D
variable {e : Entries F G N} {moved : Holding (types F G N) → Prop} {good : Fin N → Prop}
theorem Core.moves {a b : Post Φ × State Φ} (n : Net a.2) (h : Core s e moved good a.1 a.2) (m : Moves g (Lead Φ) s M a b) :
    Core s e moved good b.1 b.2 := by
  have gr := (n.moves m).2
  have far : ∀ j, b.1 j = a.1 j → Drift s j a.2 b.2 → (∀ h x C D, e h = some (x, C, D) → j ∈ D → good j → ¬ b.2.log.Corrupt j →
      Holder s b.2 j h x C) ∧ (∀ run h, run.unpair.1 = s → good j → b.2.log.Noted j run (.erased h) → moved h) ∧
      ∀ run h a' v, run.unpair.1 = s → good j → ¬ b.2.log.Corrupt j → b.1 j = some ((run, .inr .erase), none) →
        (b.2.state j).job run = some (.reshare h a' v) → moved h ∧ ∀ C D, e h = some (v.1, C, D) → j ∉ D := fun j u d =>
    ⟨fun t x C D p q r z => have := h.holder t x C D j p q r (gr.honest z); ⟨gr.view _ _ _ this.1, d.holds this.2⟩,
      fun run t l q z => h.erased j run t l q (d.noted _ _ l z),
      fun run t a' v l q z w o => h.stale j run t a' v l q (gr.honest z) (u ▸ w) ((d.own run l).1 ▸ o)⟩
  suffices ∀ j, (∀ h x C D, e h = some (x, C, D) → j ∈ D → good j → ¬ b.2.log.Corrupt j →
      Holder s b.2 j h x C) ∧ (∀ run h, run.unpair.1 = s → good j → b.2.log.Noted j run (.erased h) → moved h) ∧
      ∀ run h a' v, run.unpair.1 = s → good j → ¬ b.2.log.Corrupt j → b.1 j = some ((run, .inr .erase), none) →
        (b.2.state j).job run = some (.reshare h a' v) → moved h ∧ ∀ C D, e h = some (v.1, C, D) → j ∉ D from
    ⟨fun t x C D j => (this j).1 t x C D, fun j => (this j).2.1, fun j => (this j).2.2⟩
  intro j
  rcases moves_cases m with ⟨i, run, x, k, p₁, p₂, e', ⟨l, u⟩ | ⟨l, u₁, u₂, u₃⟩⟩ | ⟨i, x, e', l, u₁, u₂, u₃, -⟩ | ⟨e', -, -, -, dr⟩
  · exact far j (by rw [u]) (e' ▸ drift_step n p₁ p₂ (result_effect ..) (.inr l))
  · by_cases hi : j = i
    · subst hi
      have ef := result_effect (g := g) (c := a.2) j run x k
      refine ⟨fun t x' C D p q r z => ?_, fun run' t l' q z => ?_, fun run' t a' v _ _ _ w => by rw [u₂] at w; cases w⟩
      · have := h.holder t x' C D j p q r p₁
        refine ⟨gr.view _ _ _ this.1, this.2.elim (fun o => ?_) fun o => .inr (o.suffix gr.log fun _ => id)⟩
        rw [e', stepped_self]
        refine .inl ((step_held n p₁ ef o).resolve_right ?_)
        rintro ⟨rfl, ⟨a', v, o', rfl⟩, -⟩
        exact (h.stale j run t a' v l r p₁ u₁ o').2 C D p q
      · rw [e'] at z
        rcases stepped_noted.1 z with ⟨-, rfl, z'⟩ | z'
        · generalize result Φ .none g j run x k (a.2.state j) a.2.shared.2 = y at ef z'
          cases ef with
          | erase o => obtain rfl : t = _ := by simpa using z'
                       exact (h.stale j run t _ _ l q p₁ u₁ o).1
          | _ => simp at z'
        · exact h.erased j run' t l' q z'
    · exact far j (u₃ j hi) (e' ▸ drift_step n p₁ p₂ (result_effect ..) (.inl hi))
  · by_cases hi : j = i
    · subst hi
      exact ⟨fun t x' C D p q r z => e' ▸ h.holder t x' C D j p q r (e' ▸ z), fun run' t l' q z => h.erased j run' t l' q (e' ▸ z),
        fun run' t a' v _ _ _ w => by rw [u₂] at w; cases w⟩
    · exact far j (u₃ j hi) (e' ▸ .refl)
  · exact far j (by rw [e']) (dr j)
theorem Core.plays {a b : Post Φ × State Φ} (n : Net a.2) (h : Core s e moved good a.1 a.2) (p : Plays g (Lead Φ) s M a b) :
    Core s e moved good b.1 b.2 := by
  induction p with
  | refl => exact h
  | tail p m ih => exact ih.moves (n.plays p).1 m
theorem Core.mono {u u' : Post Φ} {moved' good'} (h : Core s e moved good u c) (hm : ∀ t, moved t → moved' t) (hg : ∀ j, good' j → good j)
    (hu : ∀ j run, u' j = some ((run, .inr .erase), none) → u j = some ((run, .inr .erase), none)) : Core s e moved' good' u' c :=
  ⟨fun t x C D j p q r => h.holder t x C D j p q (hg j r), fun j run t l q z => hm _ (h.erased j run t l (hg j q) z),
    fun j run t a v l q z w o => (h.stale j run t a v l (hg j q) z (hu _ _ w) o).imp_left (hm _)⟩
end Common.Threshold.Rounds.Keys
