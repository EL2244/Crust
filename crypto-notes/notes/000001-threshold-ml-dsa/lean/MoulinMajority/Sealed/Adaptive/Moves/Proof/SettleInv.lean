import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleMoves
/-! # What the books know of the game's runs, tables and dithers -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The parts of the books that name runs of the game. -/
structure Kern (G : Setup) where
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (base : List ((Dig × Party G) × Base G)) (dealt : List ((Dig × Party G) × Message G))
  (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams))) (fallen : List (Party G))
variable (k : Kern G) (s : St G)
structure Runs (rid : Dig) (t : Task G) (root : Party G → ℕ ⊕ ℕ) (j : Party G) (c : ℕ) (a : PrepRun G) : Prop where
  (seat : a.party = j) (task : a.transcript.task = t) (named : a.wait.isSome → ∀ i ∉ s.z.falls, a.own.1.named i = none)
  shows : ∀ κ ∈ a.wait, (∀ r l, Shows t j (κ r l)) ∧ a.log ≠ []
  fresh : k.dealt.lookup (rid, j) = none → a.transcript.past = [] ∧ k.base.lookup (rid, j) = none
  base : ∀ p ∈ k.base.lookup (rid, j), p.no = c ∧ (p.rounds ↔ j ∈ t.rounders ∧ t.attempts ≠ 0) ∧ (∀ x ∈ p.drawn, x.1.i = j ∧ x.1.rid = rid) ∧ (a.wait.isSome →
    a.transcript.sid = some (sidOf t root rid) ∧ (s.γ.tab rid).isSome ∧ (p.rounds → p.drawn = none → a.transcript.past.length = 1) ∧ ∀ x ∈ p.drawn,
      2 ≤ a.transcript.past.length) ∧ ∀ x ∈ p.drawn, p.rounds → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ a.own.2 = nth v
  speaks : ∀ κ ∈ a.wait, ∀ r l, Speaks (2 - a.transcript.past.length) (κ r l)
  stands : a.wait.isSome → j ∉ s.z.falls
  clean : ∀ κ ∈ a.wait, ∀ r l, Clean t (κ r l)
def Over (c : ℕ) : Prop := ∀ a ∈ s.z.w.runs[c]?, a.wait = none
/-- The game's draws for party j in the session rid are set at place c. -/
def SetAt (j : Party G) (rid : Dig) (c : Fin 64) : Prop :=
  ∀ x salt, (s.γ.eat (x, salt)).isSome → x.i = j → x.rid = rid → (s.u.dithers.lookup (x, salt, c)).isSome
structure Inv [Bad] (k : Kern G) (s : St G) : Prop where
  below : Below' s.z.w
  noroot : ∀ rid, k.roots.lookup rid = none → s.γ.tab rid = none
  root : ∀ rid t root j c, k.roots.lookup rid = some (t, root) → root j = .inl c → t.Ok ∧ j ∈ t.parties ∪ t.receivers ∧ (s.u.listed.lookup rid).isSome ∧
    s.z.w.tables.lookup (sidOf t root rid) = s.γ.tab rid ∧ (∀ j c, root j = .inl c → c < s.z.w.runs.length) ∧
    ∃ a ∈ s.z.w.runs[c]?, Runs k s rid t root j c a
  once : ∀ rid t root j rid' t' root' j' c, k.roots.lookup rid = some (t, root) → k.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → (rid, j) = (rid', j')
  based : ∀ rid j, ∀ p ∈ k.base.lookup (rid, j), ∃ t root, k.roots.lookup rid = some (t, root) ∧ root j = .inl p.no
  eat : ∀ x salt, (s.γ.eat (x, salt)).isSome → (∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn = some (x, salt) ∧ p.rounds) ∧ (s.γ.tab x.rid).isSome
  opened : ∀ j rid, (j, rid) ∈ s.γ.opened → j ∈ s.z.falls ∨ ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no
  failed : ∀ rid j, (k.failed.lookup (rid, j)).isSome → (∀ i ∉ s.z.falls, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome) ∧
    (∃ p ∈ k.base.lookup (rid, j), Over s p.no) ∧ ∀ c, SetAt s j rid c
  flow : ∀ rid ∈ s.γ.flow, ∃ t root, k.roots.lookup rid = some (t, root) ∧ t.attempts = 0
  tabbed : ∀ rid, (s.γ.tab rid).isSome → ∃ j, (k.base.lookup (rid, j)).isSome
  (sub : ∀ i ∈ s.u.fallen, i ∈ s.z.falls) (vault : k.fallen = s.z.falls) (now : ∀ i, i ∈ G.corrupt ↔ i ∈ s.z.falls)
variable {k s} {s' : St G}
/-- The world keeps its tables and old runs, the ghost its tables and dithers, and the shelf only grows. -/
structure Wider (s s' : St G) : Prop where
  (tables : s'.z.w.tables = s.z.w.tables) (len : s.z.w.runs.length ≤ s'.z.w.runs.length) (runs : ∀ c < s.z.w.runs.length, s'.z.w.runs[c]? = s.z.w.runs[c]?)
  (tab : s'.γ.tab = s.γ.tab) (eat : s'.γ.eat = s.γ.eat) (flow : s'.γ.flow = s.γ.flow) (free : ∀ x, s'.u.Free x → s.u.Free x)
  (streams : ∀ x, (s.u.streams.lookup x).isSome → (s'.u.streams.lookup x).isSome) (dithers : ∀ x, (s.u.dithers.lookup x).isSome → (s'.u.dithers.lookup x).isSome)
  (falls : s'.z.falls = s.z.falls) (down : s'.u.fallen = s.u.fallen)
  list : ∀ x, (s.u.listed.lookup x).isSome → (s'.u.listed.lookup x).isSome
theorem Wider.refl : Wider s s := ⟨rfl, le_rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => id, fun _ => id, fun _ => id, rfl, rfl, fun _ => id⟩
theorem Wider.trans {s'' : St G} (h : Wider s s') (h' : Wider s' s'') : Wider s s'' :=
  ⟨h'.tables.trans h.tables, h.len.trans h'.len, fun c u => (h'.runs c (u.trans_le h.len)).trans (h.runs c u), h'.tab.trans h.tab, h'.eat.trans h.eat,
    h'.flow.trans h.flow, fun x f => h.free x (h'.free x f), fun x f => h'.streams x (h.streams x f), fun x f => h'.dithers x (h.dithers x f),
    h'.falls.trans h.falls, h'.down.trans h.down, fun x f => h'.list x (h.list x f)⟩
/-- The world, the shelf and the ghost stay. -/
def Calm (s s' : St G) : Prop := s'.z.w = s.z.w ∧ Kept s s' ∧ s'.γ = s.γ
theorem Calm.wider (h : Calm s s') : Wider s s' := by
  obtain ⟨⟨f, w, z, o⟩, u', γ, d⟩ := s'
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
  exact { Wider.refl (s := s) with }
theorem Calm.trans {s'' : St G} (h : Calm s s') (h' : Calm s' s'') : Calm s s'' := ⟨h'.1.trans h.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩
variable [Bad]
theorem Inv.lt (h : Inv k s) {rid j p} (e : k.base.lookup (rid, j) = some p) : p.no < s.z.w.runs.length :=
  let ⟨_, _, e₁, e₂⟩ := h.based _ _ _ e; (h.root _ _ _ _ _ e₁ e₂).2.2.2.2.1 _ _ e₂
theorem Inv.wider (h : Inv k s) (u : Wider s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨ j ∈ s.z.falls ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) : Inv k s' := by
  have ov {rid j p} (e : k.base.lookup (rid, j) = some p) (v : Over s p.no) : Over s' p.no := fun a m => v a (u.runs _ (h.lt e) ▸ m)
  refine ⟨fun x m => ⟨fun j c e => ((h.below x (u.tables ▸ m)).1 j c e).trans_le u.len, (h.below x (u.tables ▸ m)).2⟩, u.tab ▸ h.noroot,
    fun rid t root j c e e' => ?_, h.once, h.based, by rw [u.eat, u.tab]; exact h.eat, fun j rid m => ?_, fun rid j e => ?_, u.flow ▸ h.flow, u.tab ▸ h.tabbed,
    by rw [u.down, u.falls]; exact h.sub, u.falls ▸ h.vault, u.falls ▸ h.now⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a, m, r⟩ := h.root _ _ _ _ _ e e'
    refine ⟨a₁, a₂, u.list _ a₃, by rw [u.tables, u.tab]; exact a₄, fun j c e => (a₅ j c e).trans_le u.len, a, (u.runs _ (a₅ _ _ e')).trans m,
      { r with base := fun p m => ?_, named := u.falls ▸ r.named, stands := u.falls ▸ r.stands }⟩
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := r.base p m
    refine ⟨b₁, b₂, b₃, fun w => ⟨(b₄ w).1, u.tab ▸ (b₄ w).2.1, (b₄ w).2.2⟩, fun x m c => ?_⟩
    exact (b₅ x m c).imp (fun n f => n (u.free _ f)) (u.eat ▸ id)
  · obtain f | ⟨p, e, v⟩ := (o j rid m).elim (h.opened j rid) id
    exacts [.inl (u.falls ▸ f), .inr ⟨p, e, v.imp_right (ov e)⟩]
  · obtain ⟨a₁, ⟨p, m, v⟩, a₃⟩ := h.failed _ _ e
    exact ⟨fun i n => ⟨u.streams _ (a₁ i (u.falls ▸ n)).1, u.streams _ (a₁ i (u.falls ▸ n)).2⟩, ⟨p, m, ov m v⟩, fun c x salt e e₁ e₂ => u.dithers _ (a₃ c x salt (u.eat ▸ e) e₁ e₂)⟩
theorem Inv.still (h : Inv k s) (u : Calm s s') : Inv k s' := h.wider u.wider fun _ _ m => .inl (u.2.2 ▸ m)

/-- The run of party j in the session rid changes, with its entries in the books. -/
theorem Inv.step (h : Inv k s) {rid t root j c a' p'} {dealt : List ((Dig × Party G) × Message G)} (e : k.roots.lookup rid = some (t, root)) (e' : root j = .inl c)
    (u₀ : Kept s s') (runs : s'.z.w.runs = s.z.w.runs.set c a') (op : s'.γ.opened = s.γ.opened)
    (tb : s'.z.w.tables = s.z.w.tables ∧ s'.γ.tab = s.γ.tab ∨ ∃ τ, s'.z.w.tables = (sidOf t root rid, τ) :: s.z.w.tables ∧ s'.γ.tab = update s.γ.tab rid (some τ))
    (fw : ∀ x ∈ s'.γ.flow, x ∈ s.γ.flow ∨ x = rid ∧ t.attempts = 0) (no : p'.no = c)
    (eat' : ∀ x salt, ¬ (x.i = j ∧ x.rid = rid) → s'.γ.eat (x, salt) = s.γ.eat (x, salt))
    (eat'' : ∀ x salt, x.i = j → x.rid = rid → (s'.γ.eat (x, salt)).isSome → (p'.drawn = some (x, salt) ∧ p'.rounds) ∧ (s.γ.tab rid).isSome)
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
  have grow {rid'} (x : (s.γ.tab rid').isSome) : (s'.γ.tab rid').isSome := by
    obtain ⟨-, y⟩ | ⟨τ, -, y⟩ := tb <;> rw [y]
    · exact x
    by_cases n : rid' = rid
    · subst n; simp
    · rwa [update_of_ne n]
  have tab {rid' t' root' j' c'} (x : k.roots.lookup rid' = some (t', root')) (x' : root' j' = .inl c') :
      s'.z.w.tables.lookup (sidOf t' root' rid') = s'.γ.tab rid' := by
    have := (h.root _ _ _ _ _ x x').2.2.2.1
    obtain ⟨y, y'⟩ | ⟨τ, y, y'⟩ := tb
    · rw [y, y']; exact this
    rw [y, y']
    by_cases n : rid' = rid
    · subst n; cases e.symm.trans x; simp
    · rw [List.lookup_cons, beq_false_of_ne fun c => n (congrArg (·.2.2) c), update_of_ne n]; exact this
  refine ⟨fun x m => ?_, fun rid' x => ?_, fun rid' t' root' j' c' x x' => ?_, h.once, fun rid' j' p m => ?_, fun x salt m => ?_,
    fun j' rid' m => ?_, fun rid' j' m => ?_, fun x m => (fw x m).elim (h.flow x) fun y => ⟨t, root, y.1 ▸ e, y.2⟩, fun rid' m => ?_,
    by rw [u, fl]; exact h.sub, fl ▸ h.vault, fl ▸ h.now⟩
  · rw [len]
    obtain ⟨z, -⟩ | ⟨τ, z, -⟩ := tb <;> rw [z] at m
    · exact h.below x m
    rcases List.mem_cons.1 m with rfl | m
    · refine ⟨fun i d y => ?_, j, c, by simp only [sidOf, if_pos a₂, e']⟩
      simp only [sidOf] at y; split_ifs at y; exact a₅ _ _ (Option.some.inj y)
    · exact h.below x m
  · obtain ⟨-, z⟩ | ⟨τ, -, z⟩ := tb <;> rw [z]
    · exact h.noroot _ x
    · rw [update_of_ne fun c => by rw [c, e] at x; cases x]; exact h.noroot _ x
  · obtain ⟨b₁, b₂, b₃, -, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    refine ⟨b₁, b₂, u ▸ b₃, tab x x', len ▸ b₅, ?_⟩
    by_cases n : (rid', j') = (rid, j)
    · cases n; cases e.symm.trans x; cases e'.symm.trans x'; exact ⟨a', here, R⟩
    refine ⟨b, by rw [runs, Option.mem_def, List.getElem?_set_ne fun q : c = c' => n (h.once _ _ _ _ _ _ _ _ _ x e x' (q ▸ e'))]; exact mb,
      { r with fresh := fun y => (off n).symm ▸ r.fresh ((de _ n).symm.trans y), base := fun p m => ?_,
               named := fl ▸ r.named, stands := fl ▸ r.stands }⟩
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := r.base p ((off n).symm.trans m)
    refine ⟨d₁, d₂, d₃, fun w => ⟨(d₄ w).1, grow (d₄ w).2.1, (d₄ w).2.2⟩, fun y m c => ?_⟩
    rw [u, eat' y.1 y.2 fun z => n (by rw [← z.1, ← z.2, (d₃ y m).1, (d₃ y m).2])]
    exact d₅ y m c
  · by_cases n : (rid', j') = (rid, j)
    · cases n; cases own.symm.trans m; exact ⟨t, root, e, no ▸ e'⟩
    · exact h.based _ _ _ ((off n).symm.trans m)
  · by_cases n : x.i = j ∧ x.rid = rid
    · exact ⟨⟨p', by rw [n.1, n.2]; exact own, (eat'' x salt n.1 n.2 m).1⟩, grow (n.2 ▸ (eat'' x salt n.1 n.2 m).2)⟩
    · obtain ⟨⟨p, y, z⟩, q⟩ := h.eat x salt (eat' x salt n ▸ m)
      exact ⟨⟨p, (off fun c => n ⟨congrArg Prod.snd c, congrArg Prod.fst c⟩).trans y, z⟩, grow q⟩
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
  · by_cases n : rid' = rid
    · exact ⟨j, by rw [n, own]; rfl⟩
    obtain ⟨-, z⟩ | ⟨τ, -, z⟩ := tb <;> rw [z] at m
    · exact (h.tabbed _ m).imp fun _ => lookup_more _
    · exact (h.tabbed _ (update_of_ne n (some τ) s.γ.tab ▸ m)).imp fun _ => lookup_more _
/-- An entry that repeats the present one changes nothing. -/
theorem Inv.again {y} (h : Inv { k with base := y :: k.base } s) (e : k.base.lookup y.1 = some y.2) : Inv k s := by
  have same (x) : (y :: k.base).lookup x = k.base.lookup x := by
    rw [List.lookup_cons]; split
    · rename_i c; rw [eq_of_beq c, e]
    · rfl
  refine ⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, fun _ _ p m => h.based _ _ p ((same _).trans m), fun x salt m => same _ ▸ h.eat x salt m,
    fun _ _ m => same _ ▸ h.opened _ _ m, fun _ _ m => same _ ▸ h.failed _ _ m, h.flow, fun _ m => (h.tabbed _ m).imp fun _ q => same _ ▸ q, h.sub, h.vault, h.now⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
  exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with fresh := same _ ▸ r.fresh, base := fun p m => r.base p ((same _).trans m) }⟩
theorem rename_keeps (a : PrepRun G) (x : Late.Names G) : let b := a.rename Task.plan x
    b.party = a.party ∧ b.transcript = a.transcript ∧ b.wait = a.wait ∧ b.own.2 = a.own.2 ∧ (a.log ≠ [] → b.log ≠ []) ∧ ∀ i ∉ G.corrupt, b.own.1.named i = a.own.1.named i := by
  unfold PrepRun.rename
  dsimp only
  split_ifs
  · refine ⟨rfl, rfl, rfl, rfl, fun n => ?_, fun i m => if_neg m⟩
    cases e : a.log; exacts [(n e).elim, nofun]
  · exact ⟨rfl, rfl, rfl, rfl, id, fun _ _ => rfl⟩
omit [Bad] in
theorem late_get (c r p n) : (s.late (.reply c r p)).z.w.runs[n]? =
    (s.z.w.runs[n]?).map fun a => if c = n then @PrepRun.rename G (Bad.of s.z.fallen) Task.plan a p.named else a := List.getElem?_modify ..
/-- New names for fallen parties change nothing that the books know. -/
theorem Inv.late (h : Inv k s) (c r p) : Inv k (s.late (.reply c r p)) := by
  have len : (s.late (.reply c r p)).z.w.runs.length = s.z.w.runs.length := List.length_modify ..
  have keeps (a) := @rename_keeps G (Bad.of s.z.fallen) a p.named
  have ov {n} (v : Over s n) : Over (s.late (.reply c r p)) n := fun b m => by
    rw [late_get] at m
    obtain ⟨a, ma, rfl⟩ := Option.map_eq_some_iff.1 m
    split_ifs; exacts [(keeps a).2.2.1.trans (v a ma), v a ma]
  refine ⟨fun y m => ⟨fun j n e => len ▸ (h.below y m).1 j n e, (h.below y m).2⟩, h.noroot, fun rid t root j n e e' => ?_, h.once, h.based, h.eat,
    fun j rid m => (h.opened j rid m).imp_right fun ⟨_, q⟩ => ⟨_, q.1, q.2.imp_right ov⟩, fun rid j m => ?_, h.flow, h.tabbed, h.sub, h.vault, h.now⟩
  · obtain ⟨b₁, b₂, b₃, b₄, b₅, a, ma, R⟩ := h.root _ _ _ _ _ e e'
    refine ⟨b₁, b₂, b₃, b₄, len ▸ b₅, _, (late_get ..).trans (congrArg _ ma), ?_⟩
    dsimp only
    split_ifs
    swap; · exact { R with }
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := keeps a
    exact ⟨c₁.trans R.seat, c₂ ▸ R.task, fun w i m => (c₆ i (mem_now.not.2 m)).trans (R.named (c₃ ▸ w) i m), fun κ m => ⟨(R.shows κ (c₃ ▸ m)).1, c₅ (R.shows κ (c₃ ▸ m)).2⟩,
      c₂ ▸ R.fresh, by rw [c₂, c₃, c₄]; exact R.base, by rw [c₂, c₃]; exact R.speaks, c₃ ▸ R.stands, c₃ ▸ R.clean⟩
  · obtain ⟨a₁, ⟨q, mq, v⟩, a₃⟩ := h.failed _ _ m
    exact ⟨a₁, ⟨q, mq, ov v⟩, a₃⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
