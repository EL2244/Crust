import HelpedWhiteout.Proof.BookShareStep
/-! # The order in time of restores, nonces and Deals, in each state that the machine reaches -/
namespace HelpedWhiteout.Book.Share
open Classical Function
variable {n : ℕ} {D ι X Y : Type} {B : Board n}

/-- What the log shows by itself. -/
structure Times (l : List (Event n D ι X Y)) : Prop where
  before : ∀ t j b sv o h i, At l t (.dealt j b sv o) → At l h (.hello i (b.nonce i)) → h < t
  line : ∀ t t' j b sv o b' sv' o', At l t (.dealt j b sv o) → At l t' (.dealt j b' sv' o') → t < t' →
    (∃ r, At l r (.restore j) ∧ t < r ∧ r < t') ∨ sv <:+ sv'.tail
  newer : ∀ t' j b' sv', At l t' (.dealt j b' sv' false) → ∃ h, At l h (.hello j (b'.nonce j)) ∧
    (∀ r < t', At l r (.restore j) → r < h) ∧ ∀ t < t', ∀ b sv o, At l t (.dealt j b sv o) → t < h
  aged : ∀ t j b sv, At l t (.dealt j b sv true) → .restore j ∈ l
/-- What ties disks and processes to the log. -/
structure Timed (s : State n D ι X Y) : Prop extends Times s.log where
  disk : ∀ t j b sv o, At s.log t (.dealt j b sv o) → (∃ r, At s.log r (.restore j) ∧ t < r) ∨ sv <:+ s.disk j
  last : ∀ p a, s.procs p = some a → a.old = false → a.last.length ≤ (s.disk a.i).length
  old : ∀ p a, s.procs p = some a → a.old = true → .restore a.i ∈ s.log
  nonce : ∀ p a x, s.procs p = some a → a.old = false → a.nonce = some x → ∃ h, At s.log h (.hello a.i x) ∧
    (∀ r, At s.log r (.restore a.i) → r < h) ∧ (a.last = s.disk a.i → ∀ t b sv o, At s.log t (.dealt a.i b sv o) → t < h)

variable {l es : List (Event n D ι X Y)} {x e : Event n D ι X Y} {t : ℕ} {s : State n D ι X Y}
theorem At.tail (h : At (x :: l) t e) (hne : e ≠ x) : At l t e := (at_cons.mp h).resolve_right fun h' => hne h'.2
theorem At.early (h : At (x :: l) t e) (ht : t < l.length) : At l t e := (at_cons.mp h).resolve_right fun h' => by omega
theorem At.quiet (h : At (es ++ l) t e) (he : ∀ e ∈ es, ¬ Loud e) (hl : Loud e) : At l t e :=
  h.below.resolve_right fun h' => he _ h'.2 hl

theorem Times.cons (h : Times l) (hd : ∀ j b sv o, .dealt j b sv o ≠ x)
    (hh : ∀ i j b sv o, .dealt j b sv o ∈ l → .hello i (b.nonce i) ≠ x) : Times (x :: l) where
  before t j b sv o u i h₁ h₂ :=
    have h₁ := h₁.tail (hd _ _ _ _)
    h.before t j b sv o u i h₁ (h₂.tail (hh _ _ _ _ _ h₁.mem))
  line t t' j b sv o b' sv' o' h₁ h₂ ht :=
    (h.line t t' j b sv o b' sv' o' (h₁.tail (hd _ _ _ _)) (h₂.tail (hd _ _ _ _)) ht).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h'⟩
  newer t' j b' sv' h₁ := by
    have h₁ := h₁.tail (hd _ _ _ _)
    obtain ⟨u, hu, hr, ht⟩ := h.newer t' j b' sv' h₁
    exact ⟨u, hu.cons _, fun r h₂ h₃ => hr r h₂ (h₃.early (h₂.trans h₁.lt)),
      fun t h₂ b sv o h₃ => ht t h₂ b sv o (h₃.early (h₂.trans h₁.lt))⟩
  aged t j b sv h₁ := List.mem_cons_of_mem _ (h.aged t j b sv (h₁.tail (hd _ _ _ _)))
theorem Times.quiet (h : Times l) (he : ∀ e ∈ es, ¬ Loud e) : Times (es ++ l) := by
  induction es with
  | nil => exact h
  | cons x es ih =>
    have hx := he x List.mem_cons_self
    refine (ih fun e h => he e (List.mem_cons_of_mem _ h)).cons ?_ ?_
    · rintro j b sv o rfl
      exact hx trivial
    · rintro i j b sv o - rfl
      exact hx trivial
theorem Times.deal (h : Times l) {j : Fin n} {b : Batch n D ι} {sv : Saved n D ι} {o : Bool}
    (hl : ∀ t b₀ sv₀ o₀, At l t (.dealt j b₀ sv₀ o₀) → (∃ r, At l r (.restore j) ∧ t < r) ∨ sv₀ <:+ sv.tail)
    (hn : o = false → ∃ h, At l h (.hello j (b.nonce j)) ∧ (∀ r, At l r (.restore j) → r < h) ∧
      ∀ t b sv o, At l t (.dealt j b sv o) → t < h)
    (ho : o = true → .restore j ∈ l) : Times (.dealt j b sv o :: l) where
  before t j' b' sv' o' u i h₁ h₂ := by
    have h₂ := h₂.tail (by simp)
    rcases at_cons.mp h₁ with h₁ | ⟨rfl, -⟩
    · exact h.before t j' b' sv' o' u i h₁ h₂
    · exact h₂.lt
  line t t' j' b₀ sv₀ o₀ b' sv' o' h₁ h₂ ht := by
    rcases at_cons.mp h₂ with h₃ | ⟨rfl, h₃⟩
    · exact (h.line t t' j' b₀ sv₀ o₀ b' sv' o' (h₁.early (ht.trans h₃.lt)) h₃ ht).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h'⟩
    · cases h₃
      exact (hl t b₀ sv₀ o₀ (h₁.early ht)).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h', hr.lt⟩
  newer t' j' b' sv' h₁ := by
    rcases at_cons.mp h₁ with h₀ | ⟨rfl, h₀⟩
    · obtain ⟨u, hu, hr, ht⟩ := h.newer t' j' b' sv' h₀
      exact ⟨u, hu.cons _, fun r h₂ h₃ => hr r h₂ (h₃.early (h₂.trans h₀.lt)),
        fun t h₂ b sv o h₃ => ht t h₂ b sv o (h₃.early (h₂.trans h₀.lt))⟩
    · cases h₀
      obtain ⟨u, hu, hr, ht⟩ := hn rfl
      exact ⟨u, hu.cons _, fun r h₂ h₃ => hr r (h₃.early h₂), fun t h₂ b sv o h₃ => ht t b sv o (h₃.early h₂)⟩
  aged t j' b' sv' h₁ := by
    rcases at_cons.mp h₁ with h₁ | ⟨-, h₁⟩
    · exact List.mem_cons_of_mem _ (h.aged t j' b' sv' h₁)
    · cases h₁
      exact List.mem_cons_of_mem _ (ho rfl)

theorem Timed.start : Timed (State.start : State n D ι X Y) where
  before t j b sv o u i h := absurd h.mem (by simp [State.start])
  line t t' j b sv o b' sv' o' h := absurd h.mem (by simp [State.start])
  newer t j b sv h := absurd h.mem (by simp [State.start])
  aged t j b sv h := absurd h.mem (by simp [State.start])
  disk t j b sv o h := absurd h.mem (by simp [State.start])
  last p a h := by simp [State.start] at h
  old p a h := by simp [State.start] at h
  nonce p a x h := by simp [State.start] at h

theorem Timed.quiet (h : Timed s) {s' : State n D ι X Y} (hd : s'.disk = s.disk) (hl : s'.log = es ++ s.log)
    (he : ∀ e ∈ es, ¬ Loud e) (hp : ∀ p a', s'.procs p = some a' →
      (a'.nonce = none ∧ a'.old = false ∧ a'.last = s.disk a'.i) ∨ ∃ a, s.procs p = some a ∧ Kept a a') : Timed s' where
  toTimes := hl ▸ h.toTimes.quiet he
  disk t j b sv o h₁ := by
    rw [hl] at h₁ ⊢
    rw [hd]
    exact (h.disk t j b sv o (h₁.quiet he trivial)).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.append _, h'⟩
  last p a' h₁ h₂ := by
    rw [hd]
    rcases hp p a' h₁ with ⟨-, -, h₃⟩ | ⟨a, ha, hi, hs, ho, -⟩
    · rw [h₃]
    · rw [hi, hs]
      exact h.last p a ha (ho ▸ h₂)
  old p a' h₁ h₂ := by
    rcases hp p a' h₁ with ⟨-, h₃, -⟩ | ⟨a, ha, hi, -, ho, -⟩
    · simp [h₃] at h₂
    · rw [hl, hi]
      exact List.mem_append_right _ (h.old p a ha (ho ▸ h₂))
  nonce p a' y h₁ h₂ h₃ := by
    rcases hp p a' h₁ with ⟨h₄, -, -⟩ | ⟨a, ha, hi, hs, ho, h₄ | h₄⟩
    · simp [h₄] at h₃
    · simp [h₄] at h₃
    · obtain ⟨u, hu, hr, ht⟩ := h.nonce p a y ha (ho ▸ h₂) (h₄ ▸ h₃)
      rw [hl, hd, hi, hs]
      exact ⟨u, hu.append _, fun r h₅ => hr r (h₅.quiet he trivial), fun h₅ t b sv o h₆ => ht h₅ t b sv o (h₆.quiet he trivial)⟩

theorem Timed.restore (h : Timed s) (i : Fin n) (sv : Saved n D ι) : Timed
    ⟨fun p => (s.procs p).map fun a => { a with old := a.old || a.i = i }, update s.disk i sv, .restore i :: s.log⟩ where
  toTimes := h.toTimes.cons (by simp) (by simp)
  disk t j b sv' o h₁ := by
    have h₂ := At.tail h₁ (by simp)
    by_cases hj : j = i
    · subst hj
      exact .inl ⟨_, at_top _ _, h₂.lt⟩
    · simp only [update_of_ne hj]
      exact (h.disk t j b sv' o h₂).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h'⟩
  last p a' h₁ h₂ := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨ho, hi⟩ : a.old = false ∧ a.i ≠ i := by simpa using h₂
    simp only [update_of_ne hi]
    exact h.last p a ha ho
  old p a' h₁ h₂ := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ho | hi : a.old = true ∨ a.i = i := by simpa using h₂
    · exact List.mem_cons_of_mem _ (h.old p a ha ho)
    · exact hi ▸ List.mem_cons_self
  nonce p a' y h₁ h₂ h₃ := by
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨ho, hi⟩ : a.old = false ∧ a.i ≠ i := by simpa using h₂
    obtain ⟨u, hu, hr, ht⟩ := h.nonce p a y ha ho h₃
    simp only [update_of_ne hi]
    exact ⟨u, hu.cons _, fun r h₅ => hr r (h₅.tail (by simpa using hi)), fun h₅ t b sv o h₆ => ht h₅ t b sv o (h₆.tail (by simp))⟩

theorem Timed.hello (h : Timed s) {p : ℕ} {a : Proc n D ι X} {y : D} (ha : s.procs p = some a)
    (hy : ∀ j b sv o, .dealt j b sv o ∈ s.log → b.nonce a.i ≠ y) :
    Timed ⟨update s.procs p (some { a with nonce := y }), s.disk, .hello a.i y :: s.log⟩ where
  toTimes := h.toTimes.cons (by simp) fun i j b sv o hb e => by
    obtain ⟨rfl, e'⟩ : i = a.i ∧ b.nonce i = y := by simpa using e
    exact hy j b sv o hb e'
  disk t j b sv' o h₁ := (h.disk t j b sv' o (At.tail h₁ (by simp))).imp_left fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h'⟩
  last q a' h₁ h₂ := by
    by_cases hq : q = p
    · subst hq
      obtain rfl : { a with nonce := y } = a' := by simpa using h₁
      exact h.last q a ha h₂
    · exact h.last q a' (by simpa [hq] using h₁) h₂
  old q a' h₁ h₂ := by
    by_cases hq : q = p
    · subst hq
      obtain rfl : { a with nonce := y } = a' := by simpa using h₁
      exact List.mem_cons_of_mem _ (h.old q a ha h₂)
    · exact List.mem_cons_of_mem _ (h.old q a' (by simpa [hq] using h₁) h₂)
  nonce q a' z h₁ h₂ h₃ := by
    by_cases hq : q = p
    · subst hq
      obtain rfl : { a with nonce := y } = a' := by simpa using h₁
      obtain rfl : y = z := by simpa using h₃
      exact ⟨_, at_top _ _, fun r h₅ => (At.tail h₅ (by simp)).lt, fun _ t b sv o h₆ => (At.tail h₆ (by simp)).lt⟩
    · obtain ⟨u, hu, hr, ht⟩ := h.nonce q a' z (by simpa [hq] using h₁) h₂ h₃
      exact ⟨u, hu.cons _, fun r h₅ => hr r (At.tail h₅ (by simp)), fun h₅ t b sv o h₆ => ht h₅ t b sv o (At.tail h₆ (by simp))⟩

theorem Timed.write (h : Timed s) {p : ℕ} {a a' : Proc n D ι X} {g : Ledger n D ι} (ha : s.procs p = some a)
    (hd : s.disk a.i = a.last) (hk : Kept a a')
    (he : ¬ Loud e ∨ ∃ b, e = .dealt a.i b (g :: a.last) a.old ∧ a.nonce = some (b.nonce a.i) ∧ a'.nonce = none) :
    Timed ⟨update s.procs p (some { a' with last := g :: a.last }), update s.disk a.i (g :: a.last), e :: s.log⟩ := by
  have hre : ∀ j, .restore j ≠ e := by
    rintro j rfl
    rcases he with he | ⟨b, he, -⟩
    · exact he trivial
    · cases he
  have hde : ∀ j b sv o, .dealt j b sv o = e → j = a.i ∧ sv = g :: a.last ∧ a'.nonce = none := by
    rintro j b sv o rfl
    rcases he with he | ⟨b, he, -, hn⟩
    · exact absurd trivial he
    · cases he
      exact ⟨rfl, rfl, hn⟩
  have hgrow : ∀ j, s.disk j <:+ update s.disk a.i (g :: a.last) j := fun j => by
    by_cases hj : j = a.i
    · subst hj
      rw [update_self, hd]
      exact List.suffix_cons _ _
    · rw [update_of_ne hj]
  refine ⟨?_, fun t j b sv o h₁ => ?_, fun q c h₁ h₂ => ?_, fun q c h₁ h₂ => ?_, fun q c y h₁ h₂ h₃ => ?_⟩
  · rcases he with he | ⟨b, rfl, hn, -⟩
    · exact Times.quiet (es := [e]) h.toTimes (by simpa using he)
    · refine h.toTimes.deal (fun t b₀ sv₀ o₀ h₁ => ?_) (fun ho => ?_) (h.old p a ha)
      · have := h.disk t _ b₀ sv₀ o₀ h₁
        rwa [hd] at this
      · obtain ⟨u, hu, hr, ht⟩ := h.nonce p a _ ha ho hn
        exact ⟨u, hu, hr, ht hd.symm⟩
  · rcases at_cons.mp h₁ with h₁ | ⟨-, h₁⟩
    · exact (h.disk t j b sv o h₁).imp (fun ⟨r, hr, h'⟩ => ⟨r, hr.cons _, h'⟩) fun h' => h'.trans (hgrow j)
    · obtain ⟨rfl, rfl, -⟩ := hde _ _ _ _ h₁
      exact .inr (by simp)
  · by_cases hq : q = p
    · subst hq
      obtain rfl : { a' with last := g :: a.last } = c := by simpa using h₁
      simp [hk.1]
    · exact (h.last q c (by simpa [hq] using h₁) h₂).trans (hgrow _).length_le
  · refine List.mem_cons_of_mem _ ?_
    by_cases hq : q = p
    · subst hq
      obtain rfl : { a' with last := g :: a.last } = c := by simpa using h₁
      exact hk.1 ▸ h.old q a ha (hk.2.2.1 ▸ h₂)
    · exact h.old q c (by simpa [hq] using h₁) h₂
  · by_cases hq : q = p
    · subst hq
      obtain rfl : { a' with last := g :: a.last } = c := by simpa using h₁
      have h₃ : a'.nonce = some y := h₃
      have h₄ : a.nonce = some y := (hk.2.2.2.resolve_left (by simp [h₃])) ▸ h₃
      obtain ⟨u, hu, hr, ht⟩ := h.nonce q a y ha (hk.2.2.1 ▸ h₂) h₄
      simp only [hk.1]
      refine ⟨u, hu.cons _, fun r h₅ => hr r (h₅.tail (hre _)), fun _ t b sv o h₆ => ht hd.symm t b sv o (h₆.tail fun e' => ?_)⟩
      simpa [h₃] using (hde _ _ _ _ e').2.2
    · have hc : s.procs q = some c := by simpa [hq] using h₁
      obtain ⟨u, hu, hr, ht⟩ := h.nonce q c y hc h₂ h₃
      refine ⟨u, hu.cons _, fun r h₅ => hr r (At.tail h₅ (hre _)), fun h₅ t b sv o h₆ => ?_⟩
      by_cases hi : c.i = a.i
      · have h₇ := h.last q c hc h₂
        have h₅ : c.last = update s.disk a.i (g :: a.last) c.i := h₅
        rw [hi, update_self] at h₅
        rw [h₅, hi, hd, List.length_cons] at h₇
        omega
      · exact ht (by simpa [hi] using h₅) t b sv o (At.tail h₆ fun e' => hi (hde _ _ _ _ e').1)

theorem timed (h : Reach B all s) : Timed s := by
  induction h with
  | start => exact .start
  | step x _ ho hi ih =>
    have := shift_next x ho hi
    generalize next B all _ x = s' at this
    cases this with
    | quiet _ es hd hl he hp => exact ih.quiet hd hl he hp
    | restore i sv => exact ih.restore i sv
    | hello p a y ha hy => exact ih.hello ha hy
    | write p a a' g e ha hd hk he => exact ih.write ha hd hk he
end HelpedWhiteout.Book.Share
