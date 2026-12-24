import SeedEngine.Proof.Game.Tape
/-! Invariants of the tape, and uniqueness of the views that a table holds when no clash has come. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {T T' T'' : Tb G}

/-! ## Tables grow -/

/-- The table `T'` holds all entries of `T`. -/
def Grows (T T' : Tb G) : Prop := ∀ z a, T z = some a → T' z = some a

theorem Grows.refl (T : Tb G) : Grows T T := fun _ _ h => h
theorem Grows.trans (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z a e => h' z a (h z a e)
theorem Grows.ne_none (h : Grows T T') {z : G.Hash} (e : T z ≠ none) : T' z ≠ none := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 e
  rw [h z a ha]; exact Option.some_ne_none a
theorem grows_update {z : G.Hash} {a : Hash.Ans G z} (h : ∀ b, T z = some b → a = b) : Grows T (update T z (some a)) := by
  intro y b e
  by_cases hy : y = z
  · subst hy; rw [update_self, h b e]
  · rwa [update_of_ne hy]

theorem Grown.mono (h : Grows T T') {g j part n d z} (w : Grown T g j part n d z) : Grown T' g j part n d z := by
  induction w with
  | zero => exact .zero
  | succ _ e ih => exact .succ ih (h _ _ e)

theorem Leads.mono (h : Grows T T') {P rid v} (w : Leads X T P rid v) : Leads X T' P rid v := by
  induction w with
  | base => exact .base
  | step _ l rd e c z ih =>
    refine .step ih l rd (h _ _ e) ?_ fun j => ?_
    · split_ifs at c ⊢
      exacts [c.imp fun _ c => ⟨h _ _ c.1, c.2⟩, c.imp fun _ c => ⟨h _ _ c.1, c.2⟩, c]
    · have := z j
      split_ifs at this ⊢
      exacts [this.imp fun _ => Grown.mono h, this]

theorem Carries.mono (h : Grows T T') {t x y rid car} (w : Carries X T t x y rid car) : Carries X T' t x y rid car := by
  induction w with
  | mk x' y' car' v' p e z _ l ih =>
    exact .mk x' y' car' v' p (h _ _ e) z ih fun s c i => ⟨(l s c i).1.mono h, (l s c i).2⟩

theorem Leads.rid_eq {P rid v} (w : Leads X T P rid v) : v.rid = rid := by
  induction w with
  | base => rfl
  | step _ _ _ _ _ _ ih => exact ih

theorem Leads.len_le {P rid v} (w : Leads X T P rid v) : v.len ≤ P.last := by
  cases w with
  | base => exact Nat.zero_le _
  | step _ l => simpa [View.len] using l

theorem Carries.parse {t x y rid car} (w : Carries X T t x y rid car) : X.parse x = some y := by cases w; assumption
theorem Carries.name {t x y rid car} (w : Carries X T t x y rid car) : T (.name x) = some rid := by cases w; assumption

@[simp] theorem View.now_snoc (rid : G.Dg) (l : List (G.Step × G.Dg)) (a : G.Step × G.Dg) :
    View.now ⟨rid, l ++ [a]⟩ = a.2 := by simp [View.now]
@[simp] theorem View.len_snoc (rid : G.Dg) (l : List (G.Step × G.Dg)) (a : G.Step × G.Dg) :
    View.len ⟨rid, l ++ [a]⟩ = l.length + 1 := by simp [View.len]
@[simp] theorem View.now_nil (rid : G.Dg) : View.now (⟨rid, []⟩ : G.View) = rid := rfl
@[simp] theorem View.len_nil (rid : G.Dg) : View.len (⟨rid, []⟩ : G.View) = 0 := rfl

/-- Each first part of a view that the table holds is held too. -/
theorem Leads.upto {P rid v} (w : Leads X T P rid v) (r : ℕ) : Leads X T P rid (v.upto r) := by
  induction w with
  | base => simpa [View.upto] using Leads.base
  | @step v e m a o z w l rd c k t ih =>
    by_cases hr : r ≤ v.steps.length
    · simpa [View.upto, List.take_append_of_le_length hr] using ih
    · have := Leads.step w l rd c k t
      rwa [View.upto, List.take_of_length_le (by simp; omega)]

/-! ## One step of the tape -/

theorem mem_tape_hash {z : G.Hash} {s : Tape G} {r} (hr : r ∈ (tape X (.hash z) s).support) :
    r.2 = { s.tick z with tab := update s.tab z (some r.1), bad := s.bad ∨ Clash X s.tab z r.1 } ∧
      ∀ a, s.tab z = some a → r.1 = a := by
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨e, h⟩ := mem_ro _ hw
  exact ⟨by simp only [e], h⟩

theorem mem_tape_salt {l : G.Lass} {s : Tape G} {r} (hr : r ∈ (tape X (.salt l) s).support) : r.2 = { s with
    salts := insert r.1 s.salts, drawn := s.drawn + 1, bad := s.bad ∨ r.1 ∈ s.salts ∨ ∃ z, s.tab z ≠ none ∧ r.1 ∈ holds X z
    las := fun x => if s.tab (.name x) = none then l else s.las x } := by
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl

theorem mem_tape_mark {t : Streams G} {s : Tape G} {r} (hr : r ∈ (tape X (.mark t) s).support) :
    r.2 = if s.marked.isSome then s else { s with marked := some t, early := fun x => s.tab (.name x) ≠ none } := by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]

theorem mem_tape_seen {z : G.Hash} {s : Tape G} {r} (hr : r ∈ (tape X (.seen z) s).support) : r = (s.tab z ≠ none, s) :=
  (PMF.mem_support_pure_iff _ _).1 hr

section Tick
variable (s : Tape G) (z : G.Hash)
@[simp] theorem Tape.tick_tab : (s.tick z).tab = s.tab := by cases z <;> rfl
@[simp] theorem Tape.tick_salts : (s.tick z).salts = s.salts := by cases z <;> rfl
@[simp] theorem Tape.tick_bad : (s.tick z).bad = s.bad := by cases z <;> rfl
@[simp] theorem Tape.tick_marked : (s.tick z).marked = s.marked := by cases z <;> rfl
@[simp] theorem Tape.tick_early : (s.tick z).early = s.early := by cases z <;> rfl
@[simp] theorem Tape.tick_las : (s.tick z).las = s.las := by cases z <;> rfl
@[simp] theorem Tape.tick_drawn : (s.tick z).drawn = s.drawn := by cases z <;> rfl
/-- The number of calls of the hash. -/
def Tape.calls : ℕ := s.names + s.chains + s.links + s.coins
theorem Tape.tick_calls : (s.tick z).calls = s.calls + 1 := by cases z <;> simp only [Tape.tick, Tape.calls] <;> omega
end Tick

/-- What a later state of the tape keeps of an earlier one. -/
structure Later (X : G.Profile) (s s' : Tape G) : Prop where
  tab : Grows s.tab s'.tab
  salts : s.salts ⊆ s'.salts
  bad : s.bad → s'.bad
  marked : ∀ t, s.marked = some t → s'.marked = some t ∧ s'.early = s.early
  /-- A name that was hashed before the mark is early. -/
  early : s.marked = none → s'.marked.isSome → ∀ x, s.tab (.name x) ≠ none → s'.early x
  names : s.names ≤ s'.names
  chains : s.chains ≤ s'.chains
  links : s.links ≤ s'.links
  coins : s.coins ≤ s'.coins
  drawn : s.drawn ≤ s'.drawn
  /-- A call that holds a digest comes after the call that gives it. -/
  first : ¬ s'.bad → ∀ z a g z', s'.tab z = some a → gives z a = some g → s.tab z' ≠ none → g ∈ holds X z' → s.tab z = some a
  /-- A call that holds a salt comes after the draw of this salt. -/
  fresh : ¬ s'.bad → ∀ g ∈ s'.salts, ∀ z', s.tab z' ≠ none → g ∈ holds X z' → g ∈ s.salts
  /-- A name that was hashed keeps its lasting values. -/
  las : ∀ x, s.tab (.name x) ≠ none → s'.las x = s.las x

theorem Later.refl (s : Tape G) : Later X s s :=
  ⟨.refl _, le_rfl, id, fun _ h => ⟨h, rfl⟩, fun h h' => by simp [h] at h', le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ _ _ _ _ h _ _ _ => h, fun _ _ h _ _ _ => h, fun _ _ => rfl⟩

theorem Later.trans {s s' s'' : Tape G} (h : Later X s s') (k : Later X s' s'') : Later X s s'' where
  tab := h.tab.trans k.tab
  salts := h.salts.trans k.salts
  bad b := k.bad (h.bad b)
  marked t e := ⟨(k.marked t (h.marked t e).1).1, (k.marked t (h.marked t e).1).2.trans (h.marked t e).2⟩
  early e e' x i := by
    rcases m : s'.marked with _ | t
    · exact k.early m e' x (h.tab.ne_none i)
    · rw [(k.marked t m).2]; exact h.early e (by simp [m]) x i
  names := h.names.trans k.names
  chains := h.chains.trans k.chains
  links := h.links.trans k.links
  coins := h.coins.trans k.coins
  drawn := h.drawn.trans k.drawn
  first b z a g z' e e' i i' := h.first (fun c => b (k.bad c)) z a g z' (k.first b z a g z' e e' (h.tab.ne_none i) i') e' i i'
  fresh b g e z' i i' := h.fresh (fun c => b (k.bad c)) g (k.fresh b g e z' (h.tab.ne_none i) i') z' i i'
  las x i := (k.las x (h.tab.ne_none i)).trans (h.las x i)

theorem tape_later (c : Low G) (s : Tape G) : ∀ r ∈ (tape X c s).support, Later X s r.2 := by
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨e, h⟩ := mem_tape_hash hr
    rw [e]
    refine ⟨grows_update h, by simp, .inl, by simp, by simp +contextual, ?_, ?_, ?_, ?_, by simp, ?_, by simp +contextual, by simp⟩
    · cases z <;> simp [Tape.tick]
    · cases z <;> simp [Tape.tick]
    · cases z <;> simp [Tape.tick]
    · cases z <;> simp [Tape.tick]
    · intro b y a g z' e₁ e₂ i i'
      by_cases hy : y = z
      · subst hy
        simp only [update_self, Option.some.injEq] at e₁
        subst e₁
        rcases o : s.tab y with _ | a
        · exact absurd (.inr ⟨o, g, e₂, .inr ⟨z', .inl i, i'⟩⟩) b
        · rw [h a o]
      · simpa [update_of_ne hy] using e₁
  | salt =>
    rw [mem_tape_salt hr]
    refine ⟨.refl _, Set.subset_insert _ _, .inl, fun _ h => ⟨h, rfl⟩, fun h h' => by simp [h] at h', le_rfl, le_rfl, le_rfl,
      le_rfl, Nat.le_succ _, fun _ _ _ _ _ h _ _ _ => h, fun b g e z' i i' => ?_, fun _ i => if_neg i⟩
    rcases e with rfl | e
    exacts [absurd (.inr (.inr ⟨z', i, i'⟩)) b, e]
  | mark t =>
    rw [mem_tape_mark hr]
    split_ifs with m
    · exact .refl s
    · exact ⟨.refl _, le_rfl, id, fun _ h => by simp [h] at m, fun _ _ _ h => h, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
        fun _ _ _ _ _ h _ _ _ => h, fun _ _ h _ _ _ => h, fun _ _ => rfl⟩
  | seen z => rw [mem_tape_seen hr]; exact .refl s

theorem run_later {α : Type} (p : Prog (Low G) Low.Ans α) (s : Tape G) : ∀ r ∈ (lawWith (tape X) p s).support, Later X s r.2 :=
  lawWith_inv (Inv := Later X s) (fun c u hu r hr => hu.trans (tape_later c u r hr)) p (.refl s)

theorem Tape.Has.mono {s s' : Tape G} (h : Later X s s') {E} (w : s.Has X E) : s'.Has X E := by
  obtain ⟨t, x, y, rid, car, v, m, e, c, l, k⟩ := w
  exact ⟨t, x, y, rid, car, v, (h.marked t m).1, (h.marked t m).2 ▸ e, c.mono h.tab, l.mono h.tab,
    h.las x (c.name.trans_ne (Option.some_ne_none _)) ▸ k⟩

/-! ## Tables with no clash -/

/-- Each digest is given once, and the calls have an order in which a call that holds a digest comes after the call that gives
it. -/
structure Tidy (X : G.Profile) (T : Tb G) : Prop where
  once : ∀ z z' a a' g, T z = some a → T z' = some a' → gives z a = some g → gives z' a' = some g → z = z'
  order : ∃ (rank : G.Hash → ℕ) (N : ℕ), (∀ z, rank z ≤ N) ∧
    ∀ z a g z', T z = some a → gives z a = some g → T z' ≠ none → g ∈ holds X z' → rank z < rank z'

theorem Tidy.anti (h : Grows T T') (w : Tidy X T') : Tidy X T :=
  ⟨fun z z' a a' g e e' => w.once z z' a a' g (h _ _ e) (h _ _ e'),
    w.order.imp fun _ => Exists.imp fun _ k => ⟨k.1, fun z a g z' e e' i => k.2 z a g z' (h _ _ e) e' (h.ne_none i)⟩⟩

theorem Tidy.update (w : Tidy X T) {z : G.Hash} {a : Hash.Ans G z} (h : T z = none) (c : ¬ Clash X T z a) :
    Tidy X (update T z (some a)) := by
  refine ⟨fun y y' b b' g e e' i i' => ?_, ?_⟩
  · by_cases hy : y = z <;> by_cases hy' : y' = z
    · exact hy.trans hy'.symm
    · subst hy
      rw [update_self, Option.some.injEq] at e; subst e
      rw [update_of_ne hy'] at e'
      exact absurd ⟨h, g, i, .inl ⟨y', b', e', i'⟩⟩ c
    · subst hy'
      rw [update_self, Option.some.injEq] at e'; subst e'
      rw [update_of_ne hy] at e
      exact absurd ⟨h, g, i', .inl ⟨y, b, e, i⟩⟩ c
    · rw [update_of_ne hy] at e; rw [update_of_ne hy'] at e'
      exact w.once y y' b b' g e e' i i'
  · obtain ⟨rank, N, hN, hr⟩ := w.order
    refine ⟨Function.update rank z (N + 1), N + 1, fun y => ?_, fun y b g y' e i e' i' => ?_⟩
    · by_cases hy : y = z
      · simp [hy]
      · rw [update_of_ne hy]; exact (hN y).trans (Nat.le_succ _)
    · by_cases hy : y = z
      · subst hy
        rw [update_self, Option.some.injEq] at e; subst e
        refine absurd ⟨h, g, i, .inr ⟨y', ?_, i'⟩⟩ c
        by_cases hy' : y' = y
        exacts [.inr hy', .inl (by rwa [update_of_ne hy'] at e')]
      · rw [update_of_ne hy] at e
        by_cases hy' : y' = z
        · rw [hy', update_of_ne hy, update_self]; exact Nat.lt_succ_of_le (hN y)
        · rw [update_of_ne hy'] at e'
          rw [update_of_ne hy, update_of_ne hy']; exact hr y b g y' e i e' i'

/-- What holds at each state of a run from the first state. -/
structure Tape.Fit (X : G.Profile) (s : Tape G) : Prop where
  tidy : ¬ s.bad → Tidy X s.tab
  size : s.tab.size ≤ s.calls
  salts : s.salts.encard ≤ s.drawn
  early : ∀ x, s.early x → s.marked.isSome ∧ s.tab (.name x) ≠ none

theorem Tape.fit_first : (Tape.first : Tape G).Fit X :=
  ⟨fun _ => ⟨fun _ _ _ _ _ h => by simp [Tape.first] at h, 0, 0, fun _ => le_rfl, fun _ _ _ _ h => by simp [Tape.first] at h⟩,
    by simp [Tape.first, Tab.size, Tab.dom], by simp [Tape.first], fun _ h => h.elim⟩

theorem tape_fit (c : Low G) (s : Tape G) (hs : s.Fit X) : ∀ r ∈ (tape X c s).support, r.2.Fit X := by
  intro r hr
  cases c with
  | hash z =>
    obtain ⟨e, h⟩ := mem_tape_hash hr
    rw [e]
    refine ⟨fun b => ?_, ?_, by simpa using hs.salts, fun x i => ?_⟩
    · rcases o : s.tab z with _ | a
      · exact (hs.tidy fun c => b (.inl c)).update o fun c => b (.inr c)
      · show Tidy X (update s.tab z (some r.1))
        rw [h a o, ← o, update_eq_self]; exact hs.tidy fun c => b (.inl c)
    · show Tab.size (update s.tab z (some r.1)) ≤ ((s.tick z).calls : ℕ)
      rw [Tape.tick_calls, Nat.cast_add, Nat.cast_one]
      exact (Tab.size_update_le _ _ _).trans (by gcongr; exact hs.size)
    · have := hs.early x (by simpa using i)
      exact ⟨by simpa using this.1, (grows_update h).ne_none this.2⟩
  | salt =>
    rw [mem_tape_salt hr]
    refine ⟨fun b => hs.tidy fun c => b (.inl c), hs.size, ?_, hs.early⟩
    show (insert r.1 s.salts).encard ≤ (s.drawn + 1 : ℕ)
    rw [Nat.cast_add, Nat.cast_one]
    exact (Set.encard_insert_le _ _).trans (by gcongr; exact hs.salts)
  | mark t =>
    rw [mem_tape_mark hr]
    split_ifs with m
    exacts [hs, ⟨hs.tidy, hs.size, hs.salts, fun _ h => ⟨rfl, h⟩⟩]
  | seen z => rw [mem_tape_seen hr]; exact hs

theorem run_fit {α : Type} (p : Prog (Low G) Low.Ans α) {s : Tape G} (hs : s.Fit X) :
    ∀ r ∈ (lawWith (tape X) p s).support, r.2.Fit X := lawWith_inv tape_fit p hs

/-! ## Uniqueness -/

/-- The calls of a tree are fixed by their start and parts. -/
theorem Grown.unique {g j part part' n d d' z z'} (w : Grown T g j part n d z) (w' : Grown T g j part' n d' z')
    (h : ∀ i < n, part i = part' i) : d = d' ∧ z = z' := by
  induction w generalizing d' z' with
  | zero => cases w'; exact ⟨rfl, rfl⟩
  | succ _ e ih =>
    cases w' with
    | succ u e' =>
      obtain ⟨rfl, rfl⟩ := ih u fun i hi => h i (Nat.lt_succ_of_lt hi)
      rw [← h _ (Nat.lt_succ_self _), e, Option.some.injEq] at e'
      subst e'; exact ⟨rfl, rfl⟩

/-- The last digest of a tree fixes its parts and coins. -/
theorem Grown.back (k : Tidy X T) {g g' j j' part part' n d z z'} (w : Grown T g j part n d z) (w' : Grown T g' j' part' n d z') :
    g = g' ∧ z = z' ∧ (∀ i < n, part i = part' i) ∧ (n ≠ 0 → j = j') := by
  induction w generalizing z' with
  | zero => cases w'; simp
  | @succ i h z a _ e ih =>
    generalize hd : a.1 = d at w'
    cases w' with
    | @succ _ h' z'' a' u e' =>
      have := k.once _ _ _ _ a.1 e e' rfl (congrArg some hd.symm)
      simp only [Hash.link.injEq] at this
      obtain ⟨rfl, rfl, -, rfl, hp⟩ := this
      rw [← hp, e, Option.some.injEq] at e'
      subst e'
      obtain ⟨-, rfl, hq, -⟩ := ih u
      exact ⟨rfl, rfl, fun l hl => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim (hq l) fun c => c ▸ hp, fun _ => rfl⟩

/-- The newest digest of a view with a step is given by a call of the chain. -/
theorem Leads.given {P rid v} (w : Leads X T P rid v) :
    v = ⟨rid, []⟩ ∨ ∃ r g e a, T (.chain r g e) = some a ∧ a.1 = v.now ∧ r = v.len := by
  cases w with
  | base => exact .inl rfl
  | step _ _ _ c => exact .inr ⟨_, _, _, _, c, by simp, by simp [View.len]⟩

/-- Two views of one program and length with one newest digest are equal. -/
theorem Leads.back (k : Tidy X T) {P rid rid' v v'} (w : Leads X T P rid v) (w' : Leads X T P rid' v') (l : v.len = v'.len)
    (h : v.now = v'.now) : v = v' := by
  induction w generalizing v' with
  | base =>
    cases w' with
    | base => simpa using h
    | step => simp at l
  | @step v e m a o z u _ rd c co tr ih =>
    cases w' with
    | base => simp at l
    | @step v' e' m' a' o' z' u' _ rd' c' co' tr' =>
      simp only [View.now_snoc, View.len_snoc] at l h
      have := k.once _ _ _ _ a.1 c c' rfl (congrArg some h.symm)
      simp only [Hash.chain.injEq] at this
      obtain ⟨l', n', rfl⟩ := this
      obtain rfl := ih u' (by omega) n'
      rw [c, Option.some.injEq] at c'; subst c'
      rw [rd, Option.some.injEq] at rd'; subst rd'
      obtain rfl := u.rid_eq
      obtain rfl := u'.rid_eq
      obtain rfl : o = o' := by
        split_ifs at co co'
        rotate_right
        · exact co.trans co'.symm
        all_goals
          obtain ⟨b, c₁, rfl⟩ := co
          obtain ⟨b', c₂, rfl⟩ := co'
          rw [Option.some.inj (c₁.symm.trans c₂)]
      obtain rfl : z = z' := funext fun j => by
        have t := tr j; have t' := tr' j
        split_ifs at t t'
        · obtain ⟨_, t⟩ := t; obtain ⟨_, t'⟩ := t'
          exact (t.unique t' fun _ _ => rfl).2
        · exact t.trans t'.symm
      rfl

/-- Two views of one length with one newest digest have one name. -/
theorem Leads.rid_back (k : Tidy X T) {P P' rid rid' v v'} (w : Leads X T P rid v) (w' : Leads X T P' rid' v')
    (l : v.len = v'.len) (h : v.now = v'.now) : rid = rid' := by
  induction w generalizing v' with
  | base =>
    cases w' with
    | base => simpa using h
    | step => simp at l
  | @step v e m a o z u _ rd c co tr ih =>
    cases w' with
    | base => simp at l
    | @step v' e' m' a' o' z' u' _ rd' c' co' tr' =>
      simp only [View.now_snoc, View.len_snoc] at l h
      have := k.once _ _ _ _ a.1 c c' rfl (congrArg some h.symm)
      simp only [Hash.chain.injEq] at this
      exact ih u' (by omega) this.2.1

theorem Tidy.name_eq (k : Tidy X T) {x x' rid} (n : T (.name x) = some rid) (n' : T (.name x') = some rid) : x = x' :=
  Hash.name.inj (k.once _ _ _ _ rid n n' rfl rfl)

/-- Two views from hashed names with one newest digest have one length. -/
theorem Leads.len_eq (k : Tidy X T) {P P' x x' rid rid' v v'} (n : T (.name x) = some rid) (n' : T (.name x') = some rid')
    (w : Leads X T P rid v) (w' : Leads X T P' rid' v') (h : v.now = v'.now) : v.len = v'.len := by
  rcases w.given with rfl | ⟨r, g, e, a, c, i, l⟩ <;> rcases w'.given with rfl | ⟨r', g', e', a', c', i', l'⟩
  · rfl
  · exact absurd (k.once _ _ _ _ rid n c' rfl (congrArg some (i'.trans h.symm))) (by simp)
  · exact absurd (k.once _ _ _ _ rid' n' c rfl (congrArg some (i.trans h))) (by simp)
  · have := k.once _ _ _ _ a.1 c c' rfl (congrArg some (i'.trans (h.symm.trans i.symm)))
    simp only [Hash.chain.injEq] at this
    omega

/-- The newest digest of a view fixes the name, the request and the view. -/
theorem Leads.unique (k : Tidy X T) {x x' y y' rid rid' v v'} (p : X.parse x = some y) (p' : X.parse x' = some y')
    (n : T (.name x) = some rid) (n' : T (.name x') = some rid') (w : Leads X T y.prog rid v) (w' : Leads X T y'.prog rid' v')
    (h : v.now = v'.now) : x = x' ∧ y = y' ∧ rid = rid' ∧ v = v' := by
  have l := w.len_eq k n n' w' h
  obtain rfl := w.rid_back k w' l h
  obtain rfl := k.name_eq n n'
  obtain rfl := Option.some.inj (p.symm.trans p')
  exact ⟨rfl, rfl, rfl, w.back k w' l h⟩

/-- A name has one request, digest and list of carried values. -/
theorem Carries.unique (k : Tidy X T) {t x y y' rid rid' car car'} (w : Carries X T t x y rid car)
    (w' : Carries X T t x y' rid' car') : y = y' ∧ rid = rid' ∧ car = car' := by
  induction w generalizing y' rid' car' with
  | @mk _ y _ _ x₁ y₁ car₁ v₁ p e z c l ih =>
    cases w' with
    | mk x₂ y₂ car₂ v₂ p' e' z' c' l' =>
      obtain rfl := Option.some.inj (p.symm.trans p')
      refine ⟨rfl, Option.some.inj (e.symm.trans e'), funext fun s => funext fun i => ?_⟩
      rcases o : y.prog.reads s i with _ | a
      · exact (z s i o).trans (z' s i o).symm
      · have hi : (y.prog.reads s i).isSome := by rw [o]; rfl
        obtain ⟨w₁, -, n₁, u₁, o₁, e₁⟩ := l s i hi
        obtain ⟨w₂, -, n₂, u₂, o₂, e₂⟩ := l' s i hi
        obtain ⟨hx, hy, -, hv⟩ := Leads.unique k (c s i hi).parse (c' s i hi).parse (c s i hi).name (c' s i hi).name w₁ w₂
          (n₁.trans n₂.symm)
        have hc := (ih s i hi (hx ▸ c' s i hi)).2.2
        rw [← hy, o₁, Option.some.injEq] at o₂
        rw [e₁, e₂, ← hy, ← hv, ← hc, o₂]

/-- A digest has one name, request and list of carried values. -/
theorem Carries.back (k : Tidy X T) {t x x' y y' rid car car'} (w : Carries X T t x y rid car)
    (w' : Carries X T t x' y' rid car') : x = x' ∧ y = y' ∧ car = car' := by
  obtain rfl := k.name_eq w.name w'.name
  exact ⟨rfl, (w.unique k w').1, (w.unique k w').2.2⟩

/-! ## Calls that came before a call that holds their digest -/

/-- The table holds the calls of the chain that lead from the name `rid` to the view. Expansions and coins of trees are free. -/
inductive Spine (X : G.Profile) (T : Tb G) (P : G.Program) (rid : G.Dg) : G.View → Prop
  | base : Spine X T P rid ⟨rid, []⟩
  | step {v : G.View} {e m} {a : G.Dg × G.Coins × G.Tail} {o : G.Expansion} {z} : Spine X T P rid v → v.len < P.last →
      X.read P (v.len + 1) e = some m → T (.chain (v.len + 1) v.now e) = some a →
      Spine X T P rid ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩

theorem Leads.spine {P rid v} (w : Leads X T P rid v) : Spine X T P rid v := by
  induction w with
  | base => exact .base
  | step _ l rd c _ _ ih => exact .step ih l rd c

theorem Spine.mono (h : Grows T T') {P rid v} (w : Spine X T P rid v) : Spine X T' P rid v := by
  induction w with
  | base => exact .base
  | step _ l rd e ih => exact .step ih l rd (h _ _ e)

theorem Spine.rid_eq {P rid v} (w : Spine X T P rid v) : v.rid = rid := by
  induction w with
  | base => rfl
  | step _ _ _ _ ih => exact ih

section Before
variable {s s' : Tape G} (h : Later X s s') (b : ¬ s'.bad)
include h b

theorem Grown.before {g j part n d z z'} (w : Grown s'.tab g j part n d z) (i : s.tab z' ≠ none) (hd : d ∈ holds X z') :
    Grown s.tab g j part n d z := by
  induction w generalizing z' with
  | zero => exact .zero
  | @succ n d z a _ e ih =>
    have := h.first b _ _ a.1 z' e rfl i hd
    exact .succ (ih (z' := .link g j (n + 1) d (part n)) (by simp [this]) (by simp [holds])) this

/-- If an earlier call holds the newest digest of a view, the calls of its chain and its name were made earlier too. -/
theorem Spine.before {P rid v z'} (w : Spine X s'.tab P rid v) (i : s.tab z' ≠ none) (hd : v.now ∈ holds X z') :
    Spine X s.tab P rid v ∧ ∀ x, s'.tab (.name x) = some rid → s.tab (.name x) = some rid := by
  induction w generalizing z' with
  | base => exact ⟨.base, fun x n => h.first b _ _ rid z' n rfl i hd⟩
  | @step v e m a o z _ l rd c ih =>
    have := h.first b _ _ a.1 z' c rfl i (by simpa using hd)
    have u := ih (z' := .chain (v.len + 1) v.now e) (by simp [this]) (by simp [holds])
    exact ⟨.step u.1 l rd this, u.2⟩
end Before

end SeedEngine.Proof.Game
