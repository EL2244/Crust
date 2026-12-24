import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.SettleCalls
/-! # What the books know of the game's runs, tables and dithers -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The parts of the books that name runs of the game. -/
structure Kern (G : Setup) where
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (base : List ((Dig × Party G) × Base G)) (dealt : List ((Dig × Party G) × Message G))
  (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))) (fallen : List (Party G))
def sidOf (rid : Dig) (t : Task G) (root : Party G → ℕ ⊕ ℕ) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, rid)
variable (k : Kern G) (s : St G)
structure Runs (rid : Dig) (t : Task G) (root : Party G → ℕ ⊕ ℕ) (j : Party G) (c : ℕ) (a : PrepRun G) : Prop where
  (seat : a.party = j) (task : a.transcript.task = t) (named : a.wait.isSome → ∀ i ∉ s.z.falls, a.own.1.named i = none)
  shows : ∀ κ ∈ a.wait, (∀ r l, Shows t j (κ r l)) ∧ a.log ≠ []
  fresh : k.dealt.lookup (rid, j) = none → a.transcript.past = [] ∧ k.base.lookup (rid, j) = none
  base : ∀ p ∈ k.base.lookup (rid, j), p.no = c ∧ (p.rounds ↔ j ∈ t.rounders ∧ t.attempts ≠ 0) ∧ (∀ x ∈ p.drawn, x.1.i = j ∧ x.1.rid = rid) ∧ (a.wait.isSome →
    a.transcript.sid = some (sidOf rid t root) ∧ (s.γ.tab rid).isSome ∧ (p.drawn = none → a.transcript.past.length = 1) ∧ ∀ x ∈ p.drawn,
      2 ≤ a.transcript.past.length) ∧ ∀ x ∈ p.drawn, p.rounds → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ a.own.2 = nth v
  speaks : ∀ κ ∈ a.wait, ∀ r l, Speaks (2 - a.transcript.past.length) (κ r l)
  stands : a.wait.isSome → j ∉ s.z.falls
def Over (c : ℕ) : Prop := ∀ a ∈ s.z.w.runs[c]?, a.wait = none
/-- The game's draws for party j in the session rid are set at place c. -/
def SetAt (j : Party G) (rid : Dig) (c : Fin 64) : Prop :=
  ∀ x salt, (s.γ.eat (x, salt)).isSome → x.i = j → x.rid = rid → (s.u.dithers.lookup (x, salt, c)).isSome
def Below' (w : World G) : Prop := ∀ x ∈ w.tables, (∀ j c, x.1.2.1 j = some (.inl c) → c < w.runs.length) ∧ ∃ j c, x.1.2.1 j = some (.inl c)
/-- The numbers of the runs of party j. -/
def runsOf (j : Party G) (w : World G) : List ℕ := ((w.runs.map (·.party)).zipIdx.filter (·.1 = j)).map (·.2)
structure Pre [Bad] (k : Kern G) (s : St G) : Prop where
  below : Below' s.z.w
  noroot : ∀ rid, k.roots.lookup rid = none → s.γ.tab rid = none
  root : ∀ rid t root j c, k.roots.lookup rid = some (t, root) → root j = .inl c → t.Ok ∧ j ∈ t.parties ∧ j ∈ t.parties ∪ t.receivers ∧
    s.z.w.tables.lookup (sidOf rid t root) = s.γ.tab rid ∧ (∀ j c, root j = .inl c → c < s.z.w.runs.length) ∧
    ∃ a ∈ s.z.w.runs[c]?, Runs k s rid t root j c a
  once : ∀ rid t root j rid' t' root' j' c, k.roots.lookup rid = some (t, root) → k.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → (rid, j) = (rid', j')
  based : ∀ rid j, ∀ p ∈ k.base.lookup (rid, j), ∃ t root, k.roots.lookup rid = some (t, root) ∧ root j = .inl p.no
  eat : ∀ x salt, (s.γ.eat (x, salt)).isSome → ∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn = some (x, salt) ∧ p.rounds
  opened : ∀ j rid, (j, rid) ∈ s.γ.opened → j ∈ s.z.falls ∨ ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no
  failed : ∀ rid j, (k.failed.lookup (rid, j)).isSome → (∀ i ∉ s.z.falls, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome) ∧
    (∃ p ∈ k.base.lookup (rid, j), Over s p.no) ∧ ∀ c, SetAt s j rid c
  uniq : ∀ r ∈ k.roots, k.roots.lookup r.1 = some r.2 ∧ (s.u.listed.lookup r.1).isSome
  (sub : ∀ i ∈ s.u.fallen, i ∈ s.z.falls) (vault : k.fallen = s.z.falls) (now : ∀ i, i ∈ G.corrupt ↔ i ∈ s.z.falls)
structure Inv [Bad] (k : Kern G) (s : St G) : Prop extends Pre k s where
  order : ∀ j, (k.roots.filterMap fun r => (r.2.2 j).getLeft?).reverse <:+ runsOf j s.z.w
variable {k s} {s' : St G} [Bad]
/-- The world keeps its tables and old runs, the ghost its tables and dithers, and the shelf only grows. -/
structure Wider₀ (s s' : St G) : Prop where
  (tables : s'.z.w.tables = s.z.w.tables) (len : s.z.w.runs.length ≤ s'.z.w.runs.length) (runs : ∀ c < s.z.w.runs.length, s'.z.w.runs[c]? = s.z.w.runs[c]?)
  (tab : s'.γ.tab = s.γ.tab) (eat : s'.γ.eat = s.γ.eat) (free : ∀ x, s'.u.Free x → s.u.Free x)
  (streams : ∀ x, (s.u.streams.lookup x).isSome → (s'.u.streams.lookup x).isSome) (dithers : ∀ x, (s.u.dithers.lookup x).isSome → (s'.u.dithers.lookup x).isSome)
  (falls : s'.z.falls = s.z.falls) (down : s'.u.fallen = s.u.fallen)
  list : ∀ x, (s.u.listed.lookup x).isSome → (s'.u.listed.lookup x).isSome
structure Wider (s s' : St G) : Prop extends Wider₀ s s' where fixed : s'.z.w.runs = s.z.w.runs
theorem Pre.lt (h : Pre k s) {rid j p} (e : k.base.lookup (rid, j) = some p) : p.no < s.z.w.runs.length :=
  let ⟨_, _, e₁, e₂⟩ := h.based _ _ _ e; (h.root _ _ _ _ _ e₁ e₂).2.2.2.2.1 _ _ e₂
theorem Pre.wider (h : Pre k s) (u : Wider₀ s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨ j ∈ s.z.falls ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) : Pre k s' := by
  have ov {rid j p} (e : k.base.lookup (rid, j) = some p) (v : Over s p.no) : Over s' p.no := fun a m => v a (u.runs _ (h.lt e) ▸ m)
  refine ⟨fun x m => ⟨fun j c e => ((h.below x (u.tables ▸ m)).1 j c e).trans_le u.len, (h.below x (u.tables ▸ m)).2⟩, u.tab ▸ h.noroot,
    fun rid t root j c e e' => ?_, h.once, h.based, u.eat ▸ h.eat, fun j rid m => ?_, fun rid j e => ?_, fun r m => ⟨(h.uniq r m).1, u.list _ (h.uniq r m).2⟩, by rw [u.down, u.falls]; exact h.sub,
    u.falls ▸ h.vault, u.falls ▸ h.now⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a, m, r⟩ := h.root _ _ _ _ _ e e'
    refine ⟨a₁, a₂, a₃, by rw [u.tables, u.tab]; exact a₄, fun j c e => (a₅ j c e).trans_le u.len, a, (u.runs _ (a₅ _ _ e')).trans m,
      { r with base := fun p m => ?_, named := u.falls ▸ r.named, stands := u.falls ▸ r.stands }⟩
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := r.base p m
    refine ⟨b₁, b₂, b₃, fun w => ⟨(b₄ w).1, u.tab ▸ (b₄ w).2.1, (b₄ w).2.2⟩, fun x m c => ?_⟩
    exact (b₅ x m c).imp (fun n f => n (u.free _ f)) (u.eat ▸ id)
  · obtain f | ⟨p, e, v⟩ := (o j rid m).elim (h.opened j rid) id
    exacts [.inl (u.falls ▸ f), .inr ⟨p, e, v.imp_right (ov e)⟩]
  · obtain ⟨a₁, ⟨p, m, v⟩, a₃⟩ := h.failed _ _ e
    exact ⟨fun i n => ⟨u.streams _ (a₁ i (u.falls ▸ n)).1, u.streams _ (a₁ i (u.falls ▸ n)).2⟩, ⟨p, m, ov m v⟩, fun c x salt e e₁ e₂ => u.dithers _ (a₃ c x salt (u.eat ▸ e) e₁ e₂)⟩
theorem Inv.wider (h : Inv k s) (u : Wider s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨ j ∈ s.z.falls ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) : Inv k s' :=
  ⟨h.toPre.wider u.toWider₀ o, fun j => by rw [runsOf, u.fixed]; exact h.order j⟩
omit [Bad] in
theorem Wider.refl : Wider s s := ⟨⟨rfl, le_rfl, fun _ _ => rfl, rfl, rfl, fun _ => id, fun _ => id, fun _ => id, rfl, rfl, fun _ => id⟩, rfl⟩
/-- The world, the shelf and the ghost stay. -/
def Still' (s s' : St G) : Prop := s'.z.w = s.z.w ∧ Kept s s' ∧ s'.γ = s.γ
omit [Bad] in
theorem Still'.wider (h : Still' s s') : Wider s s' := by
  obtain ⟨⟨f, w, z, o⟩, u', γ⟩ := s'
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
  exact { Wider.refl (s := s) with }
theorem Inv.still (h : Inv k s) (u : Still' s s') : Inv k s' := h.wider u.wider fun _ _ m => .inl (u.2.2 ▸ m)
theorem Inv.grown (h : Inv k s) (u : Grown s s') : Inv k s' := by
  obtain ⟨l, rfl⟩ := u
  exact h.wider { Wider.refl (s := s) with free := fun x f z m => f z (List.mem_append_left _ m) } fun _ _ => .inl

/-- The run of party j in the session rid changes, with its entries in the books. -/
theorem Inv.step (h : Inv k s) {rid t root j c a' p'} {dealt : List ((Dig × Party G) × Message G)} (e : k.roots.lookup rid = some (t, root)) (e' : root j = .inl c)
    (u₀ : Kept s s') (runs : s'.z.w.runs = s.z.w.runs.set c a') (op : s'.γ.opened = s.γ.opened)
    (tb : s'.z.w.tables = s.z.w.tables ∧ s'.γ.tab = s.γ.tab ∨ ∃ τ, s'.z.w.tables = (sidOf rid t root, τ) :: s.z.w.tables ∧ s'.γ.tab = update s.γ.tab rid (some τ))
    (no : p'.no = c)
    (eat' : ∀ x salt, ¬ (x.i = j ∧ x.rid = rid) → s'.γ.eat (x, salt) = s.γ.eat (x, salt))
    (eat'' : ∀ x salt, x.i = j → x.rid = rid → (s'.γ.eat (x, salt)).isSome → p'.drawn = some (x, salt) ∧ p'.rounds)
    (de : ∀ y ≠ (rid, j), dealt.lookup y = k.dealt.lookup y)
    (R : Runs { k with base := ((rid, j), p') :: k.base, dealt := dealt } s' rid t root j c a')
    (o : (j, rid) ∈ s.γ.opened → p'.drawn.isSome ∨ a'.wait = none)
    (f : (k.failed.lookup (rid, j)).isSome → a'.wait = none ∧ s'.γ.eat = s.γ.eat) :
    Inv { k with base := ((rid, j), p') :: k.base, dealt := dealt } s' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a, ma, r₀⟩ := h.root _ _ _ _ _ e e'
  obtain ⟨u, fl⟩ := u₀
  have len : s'.z.w.runs.length = s.z.w.runs.length := by rw [runs, List.length_set]
  have here : s'.z.w.runs[c]? = some a' := by rw [runs]; exact List.getElem?_set_self (a₅ _ _ e')
  have off {y} (n : y ≠ (rid, j)) : (((rid, j), p') :: k.base).lookup y = k.base.lookup y := by rw [List.lookup_cons, beq_false_of_ne n]
  have own : (((rid, j), p') :: k.base).lookup (rid, j) = some p' := by simp
  have ov {rid' j' p} (n : (rid', j') ≠ (rid, j)) (m : k.base.lookup (rid', j') = some p) (v : Over s p.no) : Over s' p.no := fun b x => by
    obtain ⟨_, _, e₁, e₂⟩ := h.based _ _ _ m
    rw [runs, Option.mem_def, List.getElem?_set_ne fun q : c = p.no => n (h.once _ _ _ _ _ _ _ _ _ e₁ e e₂ (q ▸ e'))] at x
    exact v b x
  have tab {rid' t' root' j' c'} (x : k.roots.lookup rid' = some (t', root')) (x' : root' j' = .inl c') :
      s'.z.w.tables.lookup (sidOf rid' t' root') = s'.γ.tab rid' ∧ ((s.γ.tab rid').isSome → (s'.γ.tab rid').isSome) := by
    have := (h.root _ _ _ _ _ x x').2.2.2.1
    obtain ⟨y, y'⟩ | ⟨τ, y, y'⟩ := tb
    · rw [y, y']; exact ⟨this, id⟩
    rw [y, y']
    by_cases n : rid' = rid
    · subst n; cases e.symm.trans x; simp
    · rw [List.lookup_cons, beq_false_of_ne fun c => n (congrArg (·.2.2) c), update_of_ne n]; exact ⟨this, id⟩
  refine ⟨⟨fun x m => ?_, fun rid' x => ?_, fun rid' t' root' j' c' x x' => ?_, h.once, fun rid' j' p m => ?_, fun x salt m => ?_,
    fun j' rid' m => ?_, fun rid' j' m => ?_, u ▸ h.uniq, by rw [u, fl]; exact h.sub, fl ▸ h.vault, fl ▸ h.now⟩, fun i => ?_⟩
  rotate_right
  · have : s'.z.w.runs.map (·.party) = s.z.w.runs.map (·.party) := by
      rw [runs, List.map_set, R.seat, ← r₀.seat]
      obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 ma
      exact List.ext_getElem (by simp) fun n _ _ => by rw [List.getElem_set]; split_ifs with q; exacts [by subst q; simp, rfl]
    rw [runsOf, this]; exact h.order i
  · rw [len]
    obtain ⟨z, -⟩ | ⟨τ, z, -⟩ := tb <;> rw [z] at m
    · exact h.below x m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨fun i d y => ?_, j, c, by simp only [sidOf, if_pos a₃, e']⟩
      simp only [sidOf] at y; split_ifs at y; exact a₅ _ _ (Option.some.inj y)
    · exact h.below x m
  · obtain ⟨-, z⟩ | ⟨τ, -, z⟩ := tb <;> rw [z]
    · exact h.noroot _ x
    · rw [update_of_ne fun c => by rw [c, e] at x; cases x]; exact h.noroot _ x
  · obtain ⟨b₁, b₂, b₃, -, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    refine ⟨b₁, b₂, b₃, (tab x x').1, len ▸ b₅, ?_⟩
    by_cases n : (rid', j') = (rid, j)
    · cases n; cases e.symm.trans x; cases e'.symm.trans x'; exact ⟨a', here, R⟩
    refine ⟨b, by rw [runs, Option.mem_def, List.getElem?_set_ne fun q : c = c' => n (h.once _ _ _ _ _ _ _ _ _ x e x' (q ▸ e'))]; exact mb,
      { r with fresh := fun y => (off n).symm ▸ r.fresh ((de _ n).symm.trans y), base := fun p m => ?_,
               named := fl ▸ r.named, stands := fl ▸ r.stands }⟩
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := r.base p ((off n).symm.trans m)
    refine ⟨d₁, d₂, d₃, fun w => ⟨(d₄ w).1, (tab x x').2 (d₄ w).2.1, (d₄ w).2.2⟩, fun y m c => ?_⟩
    rw [u, eat' y.1 y.2 fun z => n (by rw [← z.1, ← z.2, (d₃ y m).1, (d₃ y m).2])]
    exact d₅ y m c
  · by_cases n : (rid', j') = (rid, j)
    · cases n; cases own.symm.trans m; exact ⟨t, root, e, no ▸ e'⟩
    · exact h.based _ _ _ ((off n).symm.trans m)
  · by_cases n : x.i = j ∧ x.rid = rid
    · exact ⟨p', by rw [n.1, n.2]; exact own, eat'' x salt n.1 n.2 m⟩
    · obtain ⟨p, y, z⟩ := h.eat x salt (eat' x salt n ▸ m)
      exact ⟨p, (off fun c => n ⟨congrArg Prod.snd c, congrArg Prod.fst c⟩).trans y, z⟩
  · rw [op] at m
    by_cases n : (rid', j') = (rid, j)
    · cases n; exact .inr ⟨p', own, (o m).imp_right fun w b x => by rw [no] at x; cases here.symm.trans x; exact w⟩
    · obtain f | ⟨p, y, z⟩ := h.opened _ _ m
      exacts [.inl (fl ▸ f), .inr ⟨p, (off n).trans y, z.imp_right (ov n y)⟩]
  · obtain ⟨b₁, ⟨p, y, z⟩, b₃⟩ := h.failed _ _ m
    refine ⟨by rw [u, fl]; exact b₁, ?_, fun c x salt i i₁ i₂ => ?_⟩
    · by_cases n : (rid', j') = (rid, j)
      · cases n; exact ⟨p', own, fun b x => by rw [no] at x; cases here.symm.trans x; exact (f m).1⟩
      · exact ⟨p, (off n).trans y, ov n y z⟩
    · rw [u]
      by_cases n : (rid', j') = (rid, j)
      · cases n; exact b₃ c x salt ((f m).2 ▸ i) i₁ i₂
      · exact b₃ c x salt (eat' x salt (fun z => n (by rw [← z.1, ← z.2, i₁, i₂])) ▸ i) i₁ i₂
/-- An entry that repeats the present one changes nothing. -/
theorem Inv.again {y} (h : Inv { k with base := y :: k.base } s) (e : k.base.lookup y.1 = some y.2) : Inv k s := by
  have same (x) : (y :: k.base).lookup x = k.base.lookup x := by
    rw [List.lookup_cons]; split
    · rename_i c; rw [eq_of_beq c, e]
    · rfl
  refine ⟨⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, fun _ _ p m => h.based _ _ p ((same _).trans m), fun x salt m => same _ ▸ h.eat x salt m,
    fun _ _ m => same _ ▸ h.opened _ _ m, fun _ _ m => same _ ▸ h.failed _ _ m, h.uniq, h.sub, h.vault, h.now⟩, h.order⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
  exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with fresh := same _ ▸ r.fresh, base := fun p m => r.base p ((same _).trans m) }⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Settle
