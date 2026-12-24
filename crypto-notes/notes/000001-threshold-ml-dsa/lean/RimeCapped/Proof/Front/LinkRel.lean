import RimeCapped.Proof.Front.LinkBase
/-! # The relation between the middle game and the front with the core -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β γ : Type}

/-- The fields that a shadow shares with an opened session. -/
def Shares (u : Opened ρ) (sent : Fin ρ.K → ρ.Index) (sh : Front.Shadow ρ) : Prop :=
  sh.cm' = u.cm' ∧ sh.sent = sent ∧ sh.first = u.first ∧ sh.list = u.list ∧ sh.S = u.S
/-- A record, the front's shadow of it and the core's attempts. -/
def Match (b : Books ρ) (att : ℕ → Option (Core.Attempt ρ)) : Rec ρ → Option (Front.Shadow ρ) → Prop
  | .committed cm cm' sent, some sh => sh.stage = 1 ∧ sh.cm = cm ∧ sh.cm' = cm' ∧ sh.sent = sent
  | .opened u sent others keys, some sh => sh.stage = 2 ∧ Shares u sent sh ∧ sh.seeds = others.map (fun o l => (o l).1) ∧ ∀ j : Fin ρ.K,
    att (sh.start + j) = some ⟨u.first + j % ρ.ns, others.map fun o => low (u.S j) - low (sent j) - ∑ l, (o l).2 j, keys j, u.y j, .drawn⟩
  | .refined u sent, some sh => sh.stage = 3 ∧ Shares u.toOpened sent sh ∧ sh.lows = u.lows ∧ ∀ j : Fin ρ.K, ∃ base keys g,
    att (sh.start + j) = some ⟨u.first + j % ρ.ns, base, keys, u.y j, g⟩ ∧
      (u.kept j = none ∧ sh.kept j = none ∧ (g = .drawn ∨ g = .dropped) ∨ ∃ e I r, u.kept j = some ⟨e, I, (u.y j).1, (u.y j).2 + r⟩ ∧
        sh.kept j = some (u.fine j + steps I r) ∧ g = .kept e I r)
  | .revealed u seeds aimed, some sh => sh.stage = 4 ∧ sh.first = u.first ∧ sh.list = u.list ∧ sh.seeds' = seeds ∧ ∀ j : Fin ρ.K,
    ((aimed j).isSome → (sh.live j).isSome) ∧
      ∃ base keys y, att (sh.start + j) = some ⟨u.first + j % ρ.ns, base, keys, y, (aimed j).elim .done .aimed⟩
  | .flagged first ready, some sh => sh.stage = 5 ∧ sh.first = first ∧ ∀ j : Fin ρ.K, sh.flags j = (ready j).isSome ∧ ∀ v ∈ ready j,
    ∃ base keys y g, att (sh.start + j) = some ⟨first + j % ρ.ns, base, keys, y, g⟩ ∧
      (g = .flagged v ∨ g = .done ∧ first + j % ρ.ns ∉ b.slots)
  | .gone .., none => True
  | _, _ => False
/-- The attempts and slots of an opened session exist. -/
def Room (b : Books ρ) (sh : Front.Shadow ρ) : Prop := 2 ≤ sh.stage → sh.start + ρ.K ≤ b.att ∧ sh.first + ρ.ns ≤ b.next
/-- Counts do not fall, and a slot that has closed stays closed. -/
def Later (b b' : Books ρ) : Prop := b.att ≤ b'.att ∧ b.next ≤ b'.next ∧ ∀ ℓ < b.next, ℓ ∈ b'.slots → ℓ ∈ b.slots
theorem Match.later (hn : 1 ≤ ρ.ns) {b b' : Books ρ} {att att' : ℕ → Option (Core.Attempt ρ)} {u : Rec ρ} {o : Option (Front.Shadow ρ)}
    (m : Match b att u o) (l : Later b b') (r : ∀ sh ∈ o, Room b sh)
    (e : ∀ sh ∈ o, 2 ≤ sh.stage → ∀ j : Fin ρ.K, att' (sh.start + j) = att (sh.start + j)) : Match b' att' u o := by
  rcases o with _ | sh <;> cases u <;> try exact m
  all_goals have e := e sh rfl (by simp [m.1])
  iterate 3 simpa only [Match, e] using m
  refine ⟨m.1, m.2.1, fun j => ⟨(m.2.2 j).1, fun v hv => ?_⟩⟩
  obtain ⟨base, keys, y, g, h1, h2⟩ := (m.2.2 j).2 v hv
  refine ⟨base, keys, y, g, (e j).trans h1, h2.imp_right fun h => ⟨h.1, fun c => h.2 (l.2.2 _ ?_ c)⟩⟩
  have := (r sh rfl (by simp [m.1])).2
  have := Nat.mod_lt j.val hn
  have := m.2.1
  omega

/-- The relation on states. It does not read the front's table. -/
structure Tied (t : St ρ) (f : Front.State D) (c : Core.State ρ) : Prop where
  key : f.key = t.key
  key' : c.key = t.key
  gid : f.gid = t.gid
  books : c.books = t.books
  keyed : t.gid.isSome → t.key.isSome
  named : t.handles ≠ [] → t.gid.isSome
  next : t.books.next ≤ t.books.att
  aimed : ∀ y ∈ c.aimed, y ∈ t.aimed
  flagged : ∀ y ∈ c.flagged, y ∈ t.flagged
  nodup : t.handles.Nodup
  below : ∀ k ∈ t.handles, k < t.count
  length : f.sessions.length = t.handles.length
  recs : ∀ h k, t.handles[h]? = some k → Match t.books c.attempts (t.log k) (f.sessions.getD h none)
  room : ∀ h, ∀ sh ∈ f.sessions.getD h none, Room t.books sh
  apart : ∀ h h', h ≠ h' → ∀ sh ∈ f.sessions.getD h none, ∀ sh' ∈ f.sessions.getD h' none, 2 ≤ sh.stage → 2 ≤ sh'.stage →
    sh.start + ρ.K ≤ sh'.start ∨ sh'.start + ρ.K ≤ sh.start
/-- The attempts from b on belong to no session but that of h. -/
def Far (f : Front.State D) (h b : ℕ) : Prop :=
  ∀ h', h' ≠ h → ∀ sh ∈ f.sessions.getD h' none, 2 ≤ sh.stage → sh.start + ρ.K ≤ b ∨ b + ρ.K ≤ sh.start
variable {t t' : St ρ} {f : Front.State D} {c c' : Core.State ρ} {h k : ℕ}
theorem Tied.far_new (L : Tied t f c) (h : ℕ) : Far f h t.books.att := fun h' _ sh m l => .inl (L.room h' sh m l).1
theorem Tied.far_own (L : Tied t f c) {sh : Front.Shadow ρ} (m : f.sessions.getD h none = some sh) (l : 2 ≤ sh.stage) : Far f h sh.start :=
  fun h' ne sh' m' l' => L.apart h' h ne sh' m' sh m l' l
theorem getD_set {l : List (Option α)} {h h' : ℕ} {o : Option α} (hl : h < l.length) :
    (l.set h o).getD h' none = if h' = h then o else l.getD h' none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : h' = h
  · simp [e, hl]
  · simp [e, Ne.symm e]
/-- One session changes, with the attempts from b on. -/
theorem Tied.set (hn : 1 ≤ ρ.ns) (L : Tied t f c) (hk : t.handles[h]? = some k) {u : Rec ρ} {o : Option (Front.Shadow ρ)} {b : ℕ} (far : Far f h b)
    (e : t'.key = t.key ∧ t'.gid = t.gid ∧ t'.count = t.count ∧ t'.handles = t.handles ∧ t'.log = update t.log k u)
    (key : c'.key = c.key) (books : c'.books = t'.books) (later : Later t.books t'.books) (next : t'.books.next ≤ t'.books.att)
    (aimed : ∀ y ∈ c'.aimed, y ∈ t'.aimed) (flagged : ∀ y ∈ c'.flagged, y ∈ t'.flagged)
    (frame : ∀ m, m < b ∨ b + ρ.K ≤ m → c'.attempts m = c.attempts m) (m : Match t'.books c'.attempts u o)
    (room : ∀ sh ∈ o, Room t'.books sh ∧ (2 ≤ sh.stage → sh.start = b)) : Tied t' { f with sessions := f.sessions.set h o } c' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have hl : h < f.sessions.length := L.length ▸ (List.getElem?_eq_some_iff.1 hk).1
  refine ⟨e1 ▸ L.key, e1 ▸ key.trans L.key', e2 ▸ L.gid, books, e1 ▸ e2 ▸ L.keyed, e4 ▸ e2 ▸ L.named, next, aimed, flagged, e4 ▸ L.nodup,
    e4 ▸ e3 ▸ L.below, by simpa [e4] using L.length, fun h' k' hk' => ?_, fun h' sh hs => ?_, fun h₁ h₂ ne s₁ m₁ s₂ m₂ l₁ l₂ => ?_⟩
  · rw [e4] at hk'
    simp only [getD_set hl, e5]
    split_ifs with q
    · rw [q, hk] at hk'; rwa [← Option.some.inj hk', update_self]
    · have : k' ≠ k := fun z => q ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hk').1 L.nodup).1 (by rw [hk', hk, z]))
      rw [update_of_ne this]
      refine (L.recs h' k' hk').later hn later (L.room h') fun sh hs l j => frame _ ?_
      have := j.2; have := far h' q sh hs l; omega
  · simp only [getD_set hl] at hs
    split_ifs at hs with q
    · exact (room sh hs).1
    · intro l; have := L.room h' sh hs l; have := later.1; have := later.2.1; omega
  · simp only [getD_set hl] at m₁ m₂
    split_ifs at m₁ m₂ with q₁ q₂ q₂
    · exact absurd (q₁.trans q₂.symm) ne
    · rw [(room s₁ m₁).2 l₁]; exact (far h₂ q₂ s₂ m₂ l₂).symm
    · rw [(room s₂ m₂).2 l₂]; exact far h₁ q₁ s₁ m₁ l₁
    · exact L.apart h₁ h₂ ne s₁ m₁ s₂ m₂ l₁ l₂

/-! ## A law of the middle game below code of the front -/
variable (A : Mat) (x : Pair)
def Sim (q : PMF γ) (d : Front.Code D β) (s : World D) (post : γ → β → World D → Prop) : Prop :=
  ∀ (F : γ → ℝ≥0∞) (Φ : β → World D → ℝ≥0∞), (∀ v b s', post v b s' → F v ≤ Φ b s') → mean q F ≤ after A x d s Φ
/-- After a move: equal replies and related states. -/
def Moved (r : β × St ρ × Table D) (b : β) (s : World D) : Prop := r.1 = b ∧ ∃ f c, s = world r.2.2 f c ∧ Tied r.2.1 f c
/-- After the body of a step on the session h: both fail and the core's state is unchanged, or both pass. -/
def Stepped (f : Front.State D) (c : Core.State ρ) (h : ℕ) (r : Done D β) (b : Option (β × Front.Shadow ρ)) (s : World D) : Prop :=
  r.1 = none ∧ b = none ∧ s = world r.2 f c ∨ ∃ v t' sh c', r.1 = some (v, t') ∧ b = some (v, sh) ∧ s = world r.2 f c' ∧
    Tied t' { f with sessions := f.sessions.set h (some sh) } c'
variable {A x}
theorem after_close (T : Table D) (f : Front.State D) (c : Core.State ρ) (b n : ℕ) (Φ : (Fin n → Unit) → World D → ℝ≥0∞) :
    after A x (each n fun ℓ => Front.core D (.close (b + ℓ))) (world T f c) Φ =
      Φ (fun _ => ()) (world T f { c with books := c.books.closed (Ico b (b + n)) }) := by
  rw [after_each _ (fun _ => pure ()) (fun _ _ => ()) (fun ℓ _ s => { s with books := s.books.closed {b + ℓ.val} }) (fun _ _ => True) f
    (fun _ _ _ _ _ => by rw [after_core, mean_run_pure]; exact mean_pure _ _) (fun _ _ _ _ => trivial) trivial, each_pure, mean_run_pure]
  congr 2
  refine folds_inv (fun m (s : Core.State ρ) => s = { c with books := c.books.closed (Ico b (b + m)) }) (fun j s e => ?_) (s := c)
    (by simp [Books.closed])
  subst e
  simp only [Books.closed, sdiff_sdiff_left, sup_eq_union, ← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right b j), union_comm,
    insert_eq]
/-- The slots of a shadow. -/
def slotsOf (o : Option (Front.Shadow ρ)) : Finset ℕ := (o.filter (2 ≤ ·.stage)).elim ∅ fun sh => Ico sh.first (sh.first + ρ.ns)
theorem after_closes (T : Table D) (f : Front.State D) (c : Core.State ρ) (o : Option (Front.Shadow ρ)) (Φ : World D → ℝ≥0∞) :
    after A x (each ρ.ns fun ℓ => (o.filter (2 ≤ ·.stage)).elim (pure ()) fun u => Front.core D (.close (u.first + ℓ))) (world T f c)
      (fun _ s => Φ s) = Φ (world T f { c with books := c.books.closed (slotsOf o) }) := by
  unfold slotsOf
  generalize o.filter (2 ≤ ·.stage) = o'
  rcases o' with _ | sh
  · simp only [Option.elim_none, Books.closed, sdiff_empty]
    rw [after_each _ (fun _ => pure ()) (fun _ _ => ()) (fun _ _ s => s) (fun _ _ => True) _
      (fun _ _ _ _ _ => by rw [after_pure, mean_run_pure]) (fun _ _ _ _ => trivial) trivial, each_pure, mean_run_pure,
      folds_inv (fun _ s => s = c) (fun _ _ e => e) rfl]
  · exact after_close ..
theorem Match.slots {b : Books ρ} {att : ℕ → Option (Core.Attempt ρ)} {u : Rec ρ} {o : Option (Front.Shadow ρ)} (m : Match b att u o) :
    u.slots = slotsOf o := by
  unfold slotsOf
  rcases o with _ | sh <;> cases u <;> try exact m.elim
  · rfl
  · simp [Rec.slots, Option.filter, m.1]
  · simp [Rec.slots, Option.filter, m.1, m.2.1.2.2.1]
  · simp [Rec.slots, Option.filter, m.1, m.2.1.2.2.1]
  · simp [Rec.slots, Option.filter, m.1, m.2.1]
  · simp [Rec.slots, Option.filter, m.1, m.2.1]
theorem Tied.lose (hn : 1 ≤ ρ.ns) (L : Tied t f c) (hk : t.handles[h]? = some k) :
    Tied (t.lose k) { f with sessions := f.sessions.set h none } { c with books := c.books.closed (t.log k).slots } :=
  L.set hn hk (L.far_new h) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by rw [L.books]; rfl) ⟨le_rfl, le_rfl, fun _ _ m => (mem_sdiff.1 m).1⟩ L.next L.aimed
    L.flagged (fun _ _ => rfl) trivial (by simp)
theorem take_sim (hn : 1 ≤ ρ.ns) (L : Tied t f c) (T : Table D) (h n : ℕ) (step : ℕ → Rec ρ → PMF (Done D β))
    (step' : Front.Shadow ρ → Dig → OptionT (Front.Code D) (β × Front.Shadow ρ))
    (pass : ∀ k sh g, t.handles[h]? = some k → f.sessions.getD h none = some sh → sh.stage = n → t.gid = some g →
      Sim A x (step k (t.log k)) (step' sh g).run (world T f c) (Stepped f c h))
    (fail : ∀ k, t.handles[h]? = some k → (∀ sh ∈ f.sessions.getD h none, sh.stage ≠ n) → step k (t.log k) = pure (none, T)) :
    Sim A x (take t T h step) (Front.take D h n step') (world T f c) Moved := by
  intro F Φ hF
  let Ψ : Option (β × Front.Shadow ρ) → World D → ℝ≥0∞ := fun r s => after A x (do
    modify fun s => { s with sessions := s.sessions.set h (r.map (·.2)) }
    if r.isNone then discard (each ρ.ns fun ℓ => ((f.sessions.getD h none).filter (2 ≤ ·.stage)).elim (pure ()) fun u =>
      Front.core D (.close (u.first + ℓ)))
    pure (r.map (·.1))) s Φ
  have top : after A x (Front.take D h n step') (world T f c) Φ = after A x (do
      let u ← need (f.sessions.getD h none); test (u.stage = n); step' u (← need f.gid) : OptionT (Front.Code D) _).run (world T f c) Ψ := by
    rw [Front.take, after_bind, after_get, after_bind]; rfl
  have no (T' : Table D) : Ψ none (world T' f c) = Φ none (world T' { f with sessions := f.sessions.set h none }
      { c with books := c.books.closed (slotsOf (f.sessions.getD h none)) }) := by
    simp only [Ψ, after_bind, after_modify, Option.isNone_none, if_true, after_discard, after_pure]
    exact after_closes T' { f with sessions := f.sessions.set h none } c _ _
  have yes (T' : Table D) (c' : Core.State ρ) v sh : Ψ (some (v, sh)) (world T' f c') =
      Φ (some v) (world T' { f with sessions := f.sessions.set h (some sh) } c') := by
    simp only [Ψ, after_bind, after_modify, Option.isNone_some, Bool.false_eq_true, if_false, after_pure]; rfl
  rw [top, take]
  rcases hk : t.handles[h]? with _ | k
  · have l : f.sessions.length ≤ h := L.length ▸ List.getElem?_eq_none_iff.1 hk
    have e : f.sessions.getD h none = none := by simp [List.getElem?_eq_none l]
    simp only [Option.elim, mean_pure', after_obind, after_need, e, no, List.set_eq_of_length_le l, slotsOf, Option.filter, Books.closed, sdiff_empty]
    exact hF _ _ _ ⟨rfl, f, c, rfl, L⟩
  have lose (T' : Table D) : F (none, t.lose k, T') ≤ Ψ none (world T' f c) := by
    rw [no, ← (L.recs h k hk).slots]; exact hF _ _ _ ⟨rfl, _, _, rfl, L.lose hn hk⟩
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (L.named (by rintro e; simp [e] at hk))
  simp only [Option.elim, mean_map', after_obind, after_need, after_test, L.gid, hg]
  rcases e : f.sessions.getD h none with _ | sh
  · rw [fail k hk (by rw [e]; simp), mean_pure']; exact lose T
  by_cases q : sh.stage = n
  · simp only [q, if_true]
    refine pass k sh g hk e q hg _ _ ?_
    rintro ⟨r, T'⟩ b s (⟨rfl, rfl, rfl⟩ | ⟨v, t', sh', c', rfl, rfl, rfl, L'⟩)
    · exact lose T'
    · rw [yes]; exact hF _ _ _ ⟨rfl, _, _, rfl, L'⟩
  · rw [fail k hk (by rw [e]; simpa using q), mean_pure']; simp only [q, if_false]; exact lose T
end RimeCapped.Mid
