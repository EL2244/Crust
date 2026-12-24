import KeyMoves.Proof.Steps

/-! # Courses: earlier states, first times, seats and genesis -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' s s' s'' : State T} {tr : List (State T)} {p q n m : ℕ} {x : Act T}

/-- What never shrinks at a step. -/
structure Before (s s' : State T) : Prop where
  (sigs : s.logs.sigs ⊆ s'.logs.sigs) (tags : s.logs.tags ⊆ s'.logs.tags) (wraps : s.logs.wraps ⊆ s'.logs.wraps) (shown : s.logs.shown ⊆ s'.logs.shown)
  bound : s.bound <+: s'.bound
  seat : ∀ p x, (s.place p).seat = some x → (s'.place p).seat = some x
  gen : ∀ p x, (s.place p).gen = some x → (s'.place p).gen = some x
  gone : ∀ p, (s.place p).gone = true → (s'.place p).gone = true
  (count : ∀ p, (s.place p).count ≤ (s'.place p).count) (view : ∀ p, (s.place p).view ≤ (s'.place p).view)
  (births : ∀ g x, s.births g = some x → s'.births g = some x) (gens : ∀ σ x, s.gens σ = some x → s'.gens σ = some x)
  chain : ∀ σ, s.chain σ <+: s'.chain σ
  (admitted : s.past.admitted ⊆ s'.past.admitted) (opened : s.past.opened ⊆ s'.past.opened) (stored : s.past.stored ⊆ s'.past.stored)
  (lost : s.past.lost ⊆ s'.past.lost) (triggers : s.past.triggers ⊆ s'.past.triggers)
/-- What never shrinks. -/
structure Earlier (s s' : State T) : Prop extends Before s s' where
  accepted : ∀ su j x, s.past.accepted su j = some x → s'.past.accepted su j = some x

theorem Before.refl (s : State T) : Before s s := by
  constructor <;> intros <;> first | assumption | exact List.Subset.refl _ | exact List.prefix_refl _ | exact le_rfl
theorem Before.trans (a : Before s s') (b : Before s' s'') : Before s s'' :=
  ⟨List.Subset.trans a.sigs b.sigs, List.Subset.trans a.tags b.tags, List.Subset.trans a.wraps b.wraps, List.Subset.trans a.shown b.shown, a.bound.trans b.bound,
    fun _ _ h => b.seat _ _ (a.seat _ _ h), fun _ _ h => b.gen _ _ (a.gen _ _ h), fun _ h => b.gone _ (a.gone _ h),
    fun p => (a.count p).trans (b.count p), fun p => (a.view p).trans (b.view p), fun _ _ h => b.births _ _ (a.births _ _ h),
    fun _ _ h => b.gens _ _ (a.gens _ _ h), fun σ => (a.chain σ).trans (b.chain σ), List.Subset.trans a.admitted b.admitted, List.Subset.trans a.opened b.opened,
    List.Subset.trans a.stored b.stored, List.Subset.trans a.lost b.lost, List.Subset.trans a.triggers b.triggers⟩
theorem update_keeps {α β : Type} [DecidableEq α] {f : α → Option β} {a b : α} {v w} (free : f a = none) (h : f b = some w) : update f a v b = some w := by
  rw [update_of_ne (by rintro rfl; rw [free] at h; cases h), h]
theorem Did.before (h : Did D C k st x st') : Before st st' where
  sigs := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_append_left _ _
  tags := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_append_left _ _
  wraps := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_append_left _ _
  shown := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_append_left _ _
  bound := by cases h <;> first | exact List.prefix_refl _ | exact List.prefix_append _ _
  seat p y e := by rcases h.seat p with a | ⟨_, _, -, a, -⟩ <;> simp_all
  gen p y e := by rcases h.gen p with a | ⟨_, -, a, -⟩ <;> simp_all
  gone p e := by rcases h.gone p with a | ⟨-, a⟩ <;> simp_all
  count := h.count
  view := h.view
  births g y e := by cases h <;> first | exact e | exact update_keeps ‹_› e
  gens g y e := by cases h <;> first | exact e | exact update_keeps ‹_› e
  chain σ := by
    cases h <;> first | exact List.prefix_refl _ | skip
    rename_i σ' b
    by_cases e : σ = σ'
    · subst e; simp
    · simp [e]
  admitted := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  opened := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  stored := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  lost := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _
  triggers := by cases h <;> first | exact List.Subset.refl _ | exact List.subset_cons_self _ _

theorem knows_mono {l l' : List (Key T)} (h : l ⊆ l') {key : Key T} (hk : knows D l key = true) : knows D l' key = true := by
  induction key with
  | own | common | stray => rfl
  | kept | seed | salts => simp only [knows, decide_eq_true_eq] at hk ⊢; exact hk.imp_left (@h _)
  | prf a _ ih => simp only [knows, decide_eq_true_eq] at hk ⊢; exact hk.imp (@h _) ih
  | both a b ih ih' => simp only [knows, decide_eq_true_eq] at hk ⊢; exact hk.imp (@h _) (.imp ih ih')
theorem Before.knows (h : Before s s') {key : Key T} (hk : s.Knows D key) : s'.Knows D key := knows_mono h.shown hk
theorem Earlier.knows (h : Earlier s s') {key : Key T} (hk : s.Knows D key) : s'.Knows D key := knows_mono h.shown hk
theorem Before.signed (h : Before s s') {K j w} (e : s.Signed D K j w) : s'.Signed D K j w := by
  obtain ⟨y, hy, e⟩ := e; exact ⟨y, hy, e.imp_right (@h.sigs _)⟩
theorem Before.tagged (h : Before s s') {key w} (e : s.Tagged D key w) : s'.Tagged D key w := e.imp h.knows (@h.tags _)
theorem Before.hears (h : Before s s') {r : Run T} {i l y} (e : r.Hears D s i l y) : r.Hears D s' i l y := by
  obtain ⟨a, ha, b, hb, e⟩ := e; exact ⟨a, ha, b, hb, h.tagged e⟩

theorem Trace.suffix (h : Trace D C k tr) {tr' : List (State T)} (hs : tr' <:+ tr) (hn : tr' ≠ []) : Trace D C k tr' := by
  induction h with
  | start => rcases List.suffix_cons_iff.1 hs with rfl | e
             · exact .start
             · exact (hn (List.suffix_nil.1 e)).elim
  | step a b ih => exact (List.suffix_cons_iff.1 hs).elim (fun e => e ▸ .step a b) ih
  | stay a ih => exact (List.suffix_cons_iff.1 hs).elim (fun e => e ▸ .stay a) ih
theorem TraceOn.suffix {t} (h : TraceOn D C k t tr) {tr' : List (State T)} (hs : tr' <:+ tr) (hn : tr' ≠ []) : TraceOn D C k t tr' := by
  induction h with
  | start => rcases List.suffix_cons_iff.1 hs with rfl | e
             · exact .start
             · exact (hn (List.suffix_nil.1 e)).elim
  | step a b ih => exact (List.suffix_cons_iff.1 hs).elim (fun e => e ▸ .step a b) ih
  | stay a ih => exact (List.suffix_cons_iff.1 hs).elim (fun e => e ▸ .stay a) ih
theorem Trace.tail (h : Trace D C k (st' :: st :: tr)) : Trace D C k (st :: tr) := h.suffix (List.suffix_cons _ _) (by simp)
/-- Induction along a course, on the newest state and the states before it. -/
theorem Trace.ind {P : State T → List (State T) → Prop} (start : P {} []) (stay : ∀ st tr, Trace D C k (st :: tr) → P st tr → P st (st :: tr))
    (step : ∀ st tr x st', Trace D C k (st :: tr) → Did D C k st x st' → P st tr → P st' (st :: tr)) (h : Trace D C k (st :: tr)) : P st tr := by
  generalize e : st :: tr = l at h
  induction h generalizing st tr with
  | start => cases e; exact start
  | step a b ih => cases e; exact step _ _ _ _ a b.did (ih rfl)
  | stay a ih => cases e; exact stay _ _ a (ih rfl)
theorem suffix_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ l', a :: l' <:+ l := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h; exact ⟨v, u, rfl⟩
/-- The course up to a state of it. -/
theorem Trace.upTo (h : Trace D C k tr) (hs : s ∈ tr) : ∃ pre, s :: pre <:+ tr ∧ Trace D C k (s :: pre) := by
  obtain ⟨pre, e⟩ := suffix_of_mem hs; exact ⟨pre, e, h.suffix e (by simp)⟩
/-- A property that each step of this course keeps holds in each state. -/
theorem Trace.all (h : Trace D C k tr) {P : State T → Prop} (start : P {})
    (step : ∀ st pre x st', st' :: st :: pre <:+ tr → Trace D C k (st :: pre) → Did D C k st x st' → P st → P st') (hs : s ∈ tr) : P s := by
  obtain ⟨pre, e, h'⟩ := h.upTo hs
  exact Trace.ind (P := fun s pre => s :: pre <:+ tr → P s) (fun _ => start) (fun _ _ _ ih e => ih ((List.suffix_cons _ _).trans e))
    (fun _ _ _ _ a b ih e => step _ _ _ _ e a b (ih ((List.suffix_cons _ _).trans e))) h' e
theorem Trace.before (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) : Before s st :=
  Trace.ind (P := fun st tr => s ∈ st :: tr → Before s st) (fun e => by cases List.mem_singleton.1 e; exact .refl _)
    (fun _ _ _ ih e => (List.mem_cons.1 e).elim (fun e => e ▸ .refl _) ih)
    (fun _ _ _ _ _ b ih e => (List.mem_cons.1 e).elim (fun e => e ▸ .refl _) fun e => (ih e).trans b.before) h hs
/-- Of two states of a course one is not later than the other. -/
theorem either_first {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) : (∃ u, b :: u <:+ l ∧ a ∈ b :: u) ∨ ∃ u, a :: u <:+ l ∧ b ∈ a :: u := by
  obtain ⟨u, hu⟩ := suffix_of_mem ha; obtain ⟨v, hv⟩ := suffix_of_mem hb
  rcases List.suffix_or_suffix_of_suffix hu hv with e | e
  · exact .inl ⟨v, hv, e.subset (by simp)⟩
  · exact .inr ⟨u, hu, e.subset (by simp)⟩

/-- A property that holds at some time began at some step. -/
theorem TraceOn.began {t} (h : TraceOn D C k t tr) {P : State T → Prop} (h0 : ¬ P {}) (hs : s ∈ tr) (hP : P s) : ∃ x o s₀ s₁ pre post,
    tr = post ++ s₁ :: s₀ :: pre ∧ s ∈ post ++ [s₁] ∧ ¬ P s₀ ∧ P s₁ ∧ val t (KeyMoves.step D C k x s₀) = some (o, s₁) := by
  induction h generalizing s with
  | start => cases List.mem_singleton.1 hs; exact (h0 hP).elim
  | @step st tr x o st' a b ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · by_cases e : P st
      · obtain ⟨x, o, s₀, s₁, pre, post, e, -, r⟩ := ih (.head _) e
        exact ⟨x, o, s₀, s₁, pre, s :: post, by rw [e]; rfl, by simp, r⟩
      · exact ⟨x, o, st, s, tr, [], rfl, by simp, e, hP, b⟩
    · obtain ⟨x, o, s₀, s₁, pre, post, e, m, r⟩ := ih hs hP
      exact ⟨x, o, s₀, s₁, pre, st' :: post, by rw [e]; rfl, List.mem_cons_of_mem _ m, r⟩
  | @stay st tr a ih =>
    obtain ⟨x, o, s₀, s₁, pre, post, e, m, r⟩ := ih ((List.mem_cons.1 hs).elim (fun e => e ▸ .head _) id) hP
    exact ⟨x, o, s₀, s₁, pre, st :: post, by rw [e]; rfl, List.mem_cons_of_mem _ m, r⟩
theorem Trace.began (h : Trace D C k tr) {P : State T → Prop} (h0 : ¬ P {}) (hs : s ∈ tr) (hP : P s) : ∃ x o s₀ s₁ pre post,
    tr = post ++ s₁ :: s₀ :: pre ∧ s ∈ post ++ [s₁] ∧ ¬ P s₀ ∧ P s₁ ∧ Can (KeyMoves.step D C k x s₀) (o, s₁) := by
  induction h generalizing s with
  | start => cases List.mem_singleton.1 hs; exact (h0 hP).elim
  | @step st tr x o st' a b ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · by_cases e : P st
      · obtain ⟨x, o, s₀, s₁, pre, post, e, -, r⟩ := ih (.head _) e
        exact ⟨x, o, s₀, s₁, pre, s :: post, by rw [e]; rfl, by simp, r⟩
      · exact ⟨x, o, st, s, tr, [], rfl, by simp, e, hP, b⟩
    · obtain ⟨x, o, s₀, s₁, pre, post, e, m, r⟩ := ih hs hP
      exact ⟨x, o, s₀, s₁, pre, st' :: post, by rw [e]; rfl, List.mem_cons_of_mem _ m, r⟩
  | @stay st tr a ih =>
    obtain ⟨x, o, s₀, s₁, pre, post, e, m, r⟩ := ih ((List.mem_cons.1 hs).elim (fun e => e ▸ .head _) id) hP
    exact ⟨x, o, s₀, s₁, pre, st :: post, by rw [e]; rfl, List.mem_cons_of_mem _ m, r⟩
/-- One step of the course, from `s₀` to `s₁`, with the states `pre` before it. -/
structure StepIn (D : Design T) (C : Picks T) (k : ℕ → T.V) (tr : List (State T)) (s₀ : State T) (x : Act T) (s₁ : State T) (pre : List (State T)) : Prop where
  (suffix : s₁ :: s₀ :: pre <:+ tr) (trace : Trace D C k (s₁ :: s₀ :: pre)) (did : Did D C k s₀ x s₁)
theorem StepIn.old {s₀ s₁ pre} (h : StepIn D C k tr s₀ x s₁ pre) : s₀ ∈ tr := h.suffix.subset (by simp)
theorem StepIn.new {s₀ s₁ pre} (h : StepIn D C k tr s₀ x s₁ pre) : s₁ ∈ tr := h.suffix.subset (by simp)
/-- The same for the newest state, with the step as a listed change. -/
theorem Trace.first (h : Trace D C k tr) {P : State T → Prop} (h0 : ¬ P {}) (hs : s ∈ tr) (hP : P s) :
    ∃ x s₀ s₁ pre, StepIn D C k tr s₀ x s₁ pre ∧ ¬ P s₀ ∧ P s₁ ∧ Before s₁ s := by
  obtain ⟨u, e, h'⟩ := h.upTo hs
  obtain ⟨x, o, s₀, s₁, pre, post, e', -, a, b, c⟩ := h'.began h0 (.head _) hP
  have f : s₁ :: s₀ :: pre <:+ s :: u := ⟨post, e'.symm⟩
  exact ⟨x, s₀, s₁, pre, ⟨f.trans e, h'.suffix f (by simp), c.did⟩, a, b, h'.before (f.subset (by simp))⟩

theorem Trace.seat_ok (h : Trace D C k tr) (hs : s ∈ tr) {K j} (e : (s.place p).seat = some (K, j)) :
    D.named p = false ∧ K.line j = some (p, p) ∧ (K.setting, K.epoch) = D.home p ∧ K.Admissible D := by
  obtain ⟨x, s₀, s₁, pre, a, b, c, -⟩ := h.first (P := fun s => (s.place p).seat = some (K, j)) (by simp) hs e
  rcases a.did.seat p with f | ⟨K', j', -, -, f, g⟩
  · exact (b (f ▸ c)).elim
  · cases c.symm.trans f; exact g
theorem Trace.gen_ok (h : Trace D C k tr) (hs : s ∈ tr) {G} (e : (s.place p).gen = some G) :
    s.gens (D.home p).1 = some G ∧ G.profile = (D.home p).1.profile ∧ D.named p = false := by
  obtain ⟨x, s₀, s₁, pre, a, b, c, d⟩ := h.first (P := fun s => (s.place p).gen = some G) (by simp) hs e
  rcases a.did.gen p with f | ⟨G', -, -, f, g, g', g''⟩
  · exact (b (f ▸ c)).elim
  · cases c.symm.trans f; exact ⟨d.gens _ _ (a.did.before.gens _ _ g), g'', g'⟩

end KeyMoves
