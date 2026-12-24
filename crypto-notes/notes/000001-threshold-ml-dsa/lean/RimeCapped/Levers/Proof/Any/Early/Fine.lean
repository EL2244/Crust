import RimeCapped.Levers.Proof.Any.Early.Known
/-! # The invariant of the middle box -/
noncomputable section
namespace RimeCapped.Levers.Any.Early
open Classical Finset Function Common Levers.Row Any.Box
open scoped ENNReal
variable {G : Sharing} {S : Source G}

/-- What the invariant reads of entries and of armed attempts. -/
def has (s : Box.State S) (n : Name G) : Prop := (s.entries n).isSome
def status (s : Box.State S) (n : Name G) : Status G := (s.entries n).bind (·.refined)
def slotOf (s : Box.State S) (n : Name G) : ℕ := ((s.entries n).map (·.slot)).getD 0
def leadOf (s : Box.State S) (n : Name G) : Option (Name G) := (s.entries n).bind (·.lead)
def spoke (s : Box.State S) (n : Name G) : Prop := ∃ u ∈ s.entries n, u.responded = true
def armOf (s : Box.State S) (n : Name G) : Option (Arm G) := (s.armed n).map (·.arm)
theorem has_of_lead {s : Box.State S} {n m : Name G} (h : leadOf s n = some m) : has s n := by
  obtain ⟨u, hu, -⟩ := Option.bind_eq_some_iff.1 h; simp [has, hu]
theorem update_same {ι α β : Type} {_ : DecidableEq ι} {f : ι → α} {n : ι} {a : α} (g : α → β) (h : g a = g (f n)) (m : ι) :
    g (update f n a m) = g (f m) := by
  by_cases e : m = n
  · rw [e, update_self, h]
  · rw [update_of_ne e]
variable (A : Mat) (k : ℝ≥0∞)
def At (s : Box.State S) (P : Spot G → PMF (Hid G)) (m : Name G) (x : Arm G) : Prop :=
  Known S.e S.N A k m x (s.centre m (slotOf s m) x) (fun l => s.index (x.members m l)) (fun l => status s (x.members m l)) (spoke s m) (P (cell m))
/-- U holds the attempts that may still be drawn, U' those that may still be refined, and P gives the laws of the cells. -/
structure Fine (U U' : Finset (Name G)) (s : Box.State S) (P : Spot G → PMF (Hid G)) : Prop where
  draws : ∀ n : Name G, n.1 ∉ G.C.1 → (s.books n.1).att ≤ n.2 → n.2 < G.ρ.Qa → n ∈ U ∧ n ∈ U'
  left : ∀ n, has s n → status s n = none → n ∈ U'
  slots : ∀ i, ∀ ℓ ∈ (s.books i).slots, i ∉ G.C.1 ∧ ℓ < (s.books i).next
  entry : ∀ n, has s n → n.2 < (s.books n.1).att ∧ slotOf s n < (s.books n.1).next
  lead : ∀ n m, leadOf s n = some m → m.2 < (s.books m.1).att ∧ ∀ x, armOf s m = some x → ∃ l, x.members m l = n
  arms : ∀ m x, armOf s m = some x → m.2 < G.ρ.Qa ∧ x.h < most G ∧ Injective (x.members m) ∧ (∀ l, leadOf s (x.members m l) = some m) ∧ At A k s P m x
variable {A k} {U U' : Finset (Name G)} {s s' : Box.State S} {P P' : Spot G → PMF (Hid G)}
theorem At.frame {m : Name G} {x : Arm G} (h : At A k s P m x) (hi : ∀ l, s'.index (x.members m l) = s.index (x.members m l))
    (hs : ∀ l, status s' (x.members m l) = status s (x.members m l)) (hc : s'.centre m (slotOf s' m) x = s.centre m (slotOf s m) x)
    (hr : spoke s m → spoke s' m) (hP : P' (cell m) = P (cell m)) : At A k s' P' m x := by
  rw [At, funext hi, funext hs, hc, hP]; exact h.mono hr
/-- A step that draws and refines nothing. -/
theorem Fine.quiet (h : Fine A k U U' s P) (ha : ∀ i, (s'.books i).att = (s.books i).att) (hn : ∀ i, (s.books i).next ≤ (s'.books i).next)
    (hs : ∀ i, ∀ ℓ ∈ (s'.books i).slots, i ∉ G.C.1 ∧ ℓ < (s'.books i).next) (e1 : has s' = has s) (e2 : status s' = status s)
    (e3 : slotOf s' = slotOf s) (e4 : leadOf s' = leadOf s) (e5 : armOf s' = armOf s) (e6 : s'.index = s.index) (e7 : ∀ n, spoke s n → spoke s' n)
    (hc : ∀ i, ∀ ℓ < (s.books i).next, ∀ j c, S.centre s'.src (i, ℓ) j c = S.centre s.src (i, ℓ) j c)
    (hP : ∀ m x, armOf s m = some x → P' (cell m) = P (cell m) ∨ (∀ l, status s (x.members m l) ≠ none) ∧ spoke s' m) : Fine A k U U' s' P' := by
  refine ⟨fun n => ha _ ▸ h.draws n, e1 ▸ e2 ▸ h.left, hs, fun n => ?_, fun n m => ?_, fun m x hx => ?_⟩
  · rw [e1, e3, ha]; exact fun c => ⟨(h.entry n c).1, (h.entry n c).2.trans_le (hn _)⟩
  · rw [e4, e5, ha]; exact h.lead n m
  rw [e5] at hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.arms m x hx
  refine ⟨h1, h2, h3, e4 ▸ h4, ?_⟩
  rcases hP m x hx with c | c
  · refine h5.frame (fun _ => by rw [e6]) (fun _ => by rw [e2]) ?_ (e7 m) c
    rw [e3, State.centre, hc _ _ (h.entry m (has_of_lead (h4 0))).2]; rfl
  · exact .inr (.inr ⟨e2 ▸ c.1, c.2⟩)
theorem Fine.refine (h : Fine A k U U' s P) {n : Name G} {u : Entry G} (hu : s.entries n = some u) (I : G.ρ.Places) (a : Option (Vec 6 ℤ))
    (p : PMF (Hid G)) (hp : ∀ m x l, u.lead = some m → armOf s m = some x → x.members m l = n → Known S.e S.N A k m x (s.centre m (slotOf s m) x)
      (fun l => s.index (x.members m l)) (update (fun l => status s (x.members m l)) l (some (a.map (I, ·)))) (spoke s m) p) :
    Fine A k U (U'.erase n) (afterRefine s n u I a) (update P (u.lead.bind cell) p) := by
  have e1 : has (afterRefine s n u I a) = has s := funext (update_same (fun o : Option (Entry G) => o.isSome = true) (by simp [hu]))
  have e2 : status (afterRefine s n u I a) = update (status s) n (some (a.map (I, ·))) :=
    funext (apply_update (fun _ (o : Option (Entry G)) => o.bind (·.refined)) s.entries n _)
  have e3 : slotOf (afterRefine s n u I a) = slotOf s := funext (update_same (fun o : Option (Entry G) => (o.map (·.slot)).getD 0) (by simp [hu]))
  have e4 : leadOf (afterRefine s n u I a) = leadOf s := funext (update_same (fun o : Option (Entry G) => o.bind (·.lead)) (by simp [hu]))
  have e6 : (afterRefine s n u I a).index = s.index := funext (update_same (fun o : Option (Entry G) => (o.map (·.k)).getD 0) (by simp [hu]))
  have e7 : spoke (afterRefine s n u I a) = spoke s :=
    funext (update_same (fun o : Option (Entry G) => ∃ u ∈ o, u.responded = true) (by simp [hu]))
  have hn : has s n := by simp [has, hu]
  refine ⟨fun m a b c => ⟨(h.draws m a b c).1, mem_erase.2 ⟨?_, (h.draws m a b c).2⟩⟩, fun m => ?_, h.slots, fun m => ?_, e4 ▸ h.lead,
    fun m x hx => ?_⟩
  · rintro rfl; exact (h.entry _ hn).1.not_ge b
  · rw [e1, e2]
    by_cases c : m = n
    · simp [c]
    · rw [update_of_ne c]; exact fun a b => mem_erase.2 ⟨c, h.left m a b⟩
  · rw [e1, e3]; exact h.entry m
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.arms m x hx
  refine ⟨h1, h2, h3, e4 ▸ h4, ?_⟩
  have hl : leadOf s n = u.lead := by simp [leadOf, hu]
  by_cases c : u.lead = some m
  · obtain ⟨l, rfl⟩ := (h.lead n m (hl.trans c)).2 x hx
    rw [At, e2, e3, e6, e7, c, Option.bind_some, update_self]
    have := hp m x l c hx rfl
    rwa [show (fun l => status s (x.members m l)) = status s ∘ x.members m from rfl, ← update_comp_eq_of_injective (status s) h3] at this
  · refine h5.frame (fun _ => by rw [e6]) (fun l => ?_) (by rw [e3]; rfl) (e7 ▸ id) (update_of_ne ?_ _ _)
    · rw [e2, update_of_ne fun e => c (by rw [← hl, ← e, h4])]
    · rcases hm : u.lead with _ | m'
      · exact cell_ne_none h1
      · exact (cell_ne h1 fun e => c (hm.trans (congrArg _ e))).symm
theorem Fine.draw (h : Fine A k U U' s P) {i : Party G} {ℓ : ℕ} {arm : Option (Arm G)} (c : May s i ℓ arm) (o : Option G.ρ.Index) (p : PMF (Hid G))
    (hp : ∀ x j, arm = some x → o = some j → p = (drawn S.e S.N A x.h (x.t + ∑ l, point (s.index (x.mates l)))
      (s.centre (i, (s.books i).att) ℓ x) j).map (·, none)) :
    Fine A k (U.erase (i, (s.books i).att)) U' (afterDraw s i ℓ arm (o.map (·, 0))) (update P (cell (i, (s.books i).att)) p) := by
  set n : Name G := (i, (s.books i).att) with hn
  set s' := afterDraw s i ℓ arm (o.map (·, 0))
  have new : ¬ has s n := fun c => (h.entry n c).1.false
  have ne {m} (c : has s m) : m ≠ n := fun e => new (e ▸ c)
  have att (j) : (s.books j).att ≤ (s'.books j).att := by
    by_cases e : j = i
    · subst e; simp [s', afterDraw, Books.drawn]
    · simp [s', afterDraw, e]
  have att' : (s'.books i).att = (s.books i).att + 1 := by simp [s', afterDraw, Books.drawn]
  have next (j) : (s'.books j).next = (s.books j).next := update_same Books.next (f := s.books) (a := (s.books i).drawn 1) rfl j
  have old {β : Type} (g : Option (Entry G) → β) (hg : ∀ u, g (some { u with lead := some n }) = g (some u)) {m} (e : m ≠ n) :
      g (s'.entries m) = g (s.entries m) := by
    simp only [s', afterDraw, ← hn, update_of_ne e]
    rcases s.entries m with _ | u
    · rfl
    · rw [Option.map_some]; split_ifs; exacts [hg u, rfl]
  have e1 {m} (e : m ≠ n) : has s' m = has s m := old (fun o => o.isSome = true) (fun _ => rfl) e
  have e2 {m} (e : m ≠ n) : status s' m = status s m := old (·.bind (·.refined)) (fun _ => rfl) e
  have e3 {m} (e : m ≠ n) : slotOf s' m = slotOf s m := old (fun o => (o.map Entry.slot).getD 0) (fun _ => rfl) e
  have e5 {m} (e : m ≠ n) : armOf s' m = armOf s m := congrArg _ (update_of_ne e _ _)
  have e6 {m} (e : m ≠ n) : s'.index m = s.index m := old (fun o => (o.map Entry.k).getD 0) (fun _ => rfl) e
  have e7 {m} (e : m ≠ n) : spoke s' m = spoke s m := old (fun o => ∃ u ∈ o, u.responded = true) (fun _ => by simp) e
  have e4 (m) (hm : has s' m) : leadOf s' m = if ∃ x ∈ arm, ∃ l, x.members n l = m then some n else leadOf s m := by
    by_cases e : m = n
    · have : leadOf s n = none := by
        rcases hl : leadOf s n with _ | m'
        exacts [rfl, (new (has_of_lead hl)).elim]
      rcases o with _ | j
      · simp [has, s', afterDraw, ← hn, e] at hm
      · simp only [leadOf, s', afterDraw, ← hn, e, update_self, Option.map_some, Option.bind_some] at this ⊢
        split_ifs; exacts [rfl, this.symm]
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (e1 e ▸ hm)
      simp only [leadOf, s', afterDraw, ← hn, update_of_ne e, hu, Option.map_some, Option.bind_some]
      split_ifs <;> rfl
  have own (hm : has s' n) : ∃ j, o = some j ∧ status s' n = none ∧ slotOf s' n = ℓ ∧ s'.index n = j := by
    rcases o with _ | j
    · simp [has, s', afterDraw, ← hn] at hm
    · simp only [status, slotOf, State.index, s', afterDraw, ← hn, update_self, Option.map_some, Option.bind_some, Option.getD_some]
      split_ifs <;> exact ⟨j, rfl, rfl, rfl, rfl⟩
  have made (x) (hx : armOf s' n = some x) : arm = some x ∧ has s' n := by
    rcases arm with _ | y <;> rcases o with _ | j <;> simp [armOf, has, s', afterDraw, ← hn] at hx ⊢
    exact hx
  have mate (x) (hx : arm = some x) (l) : has s (x.mates l) ∧ leadOf s (x.mates l) = none ∧ status s (x.mates l) = none := by
    obtain ⟨u, h1, h2, h3⟩ := (c.2 x hx).2.2.2 l
    simp [has, leadOf, status, Option.mem_def.1 h1, h2, h3]
  refine ⟨fun m a b d => ?_, fun m a b => ?_, fun j ℓ' hℓ => ?_, fun m a => ?_, fun m m' a => ?_, fun m x hx => ?_⟩
  · refine ⟨mem_erase.2 ⟨?_, (h.draws m a ((att _).trans b) d).1⟩, (h.draws m a ((att _).trans b) d).2⟩
    rintro rfl; exact (att'.ge.trans b).not_gt (Nat.lt_succ_self _)
  · by_cases e : m = n
    · exact e ▸ (h.draws n (h.slots i ℓ c.1.2).1 le_rfl c.1.1).2
    · exact h.left m (e1 e ▸ a) (e2 e ▸ b)
  · rw [next]; exact h.slots j ℓ' (update_same (·.slots) (f := s.books) (a := (s.books i).drawn 1) rfl j ▸ hℓ)
  · rw [next]
    by_cases e : m = n
    · obtain ⟨j, -, -, h3, -⟩ := own (e ▸ a)
      rw [e, h3]; exact ⟨att'.ge, (h.slots i ℓ c.1.2).2⟩
    · rw [e3 e]; exact ⟨(h.entry m (e1 e ▸ a)).1.trans_le (att _), (h.entry m (e1 e ▸ a)).2⟩
  · rw [e4 m (has_of_lead a)] at a
    split_ifs at a with d
    · obtain rfl := Option.some.inj a
      obtain ⟨x, hx, d⟩ := d
      exact ⟨att'.ge, fun y hy => Option.some.inj ((made y hy).1.symm.trans hx) ▸ d⟩
    · obtain ⟨h1, h2⟩ := h.lead m m' a
      exact ⟨h1.trans_le (att _), e5 (m := m') (by rintro rfl; exact h1.false) ▸ h2⟩
  by_cases e : m = n
  · subst e
    obtain ⟨hx, hm⟩ := made x hx
    obtain ⟨j, h1, h2, h3, h4⟩ := own hm
    have hm' (l) : has s' (x.members n l) := Fin.cases hm (fun l => e1 (ne (mate x hx l).1) ▸ (mate x hx l).1) l
    refine ⟨c.1.1, (c.2 x hx).2.2.1, .of_comp (f := Prod.fst) (c.2 x hx).2.1, fun l => (e4 _ (hm' l)).trans (if_pos ⟨x, hx, l, rfl⟩),
      .inl ⟨Fin.cases h2 fun l => (e2 (ne (mate x hx l).1)).trans (mate x hx l).2.2, ?_⟩⟩
    rw [update_self, hp x j hx h1, h3]
    simp only [Arm.members, Fin.cons_succ, Fin.cons_zero, h4, e6 (ne (mate x hx _).1)]; rfl
  · rw [e5 e] at hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.arms m x hx
    have d (l) := ne (has_of_lead (h4 l))
    refine ⟨h1, h2, h3, fun l => ?_, h5.frame (fun l => e6 (d l)) (fun l => e2 (d l)) (by rw [e3 e]; rfl) (e7 e ▸ id)
      (update_of_ne (cell_ne c.1.1 e) _ _)⟩
    rw [e4 _ (e1 (d l) ▸ has_of_lead (h4 l)), if_neg, h4]
    rintro ⟨y, hy, l', e'⟩
    cases l' using Fin.cases with
    | zero => exact d l e'.symm
    | succ l' => exact nomatch (mate y hy l').2.1.symm.trans ((congrArg _ e').trans (h4 l))
end RimeCapped.Levers.Any.Early
