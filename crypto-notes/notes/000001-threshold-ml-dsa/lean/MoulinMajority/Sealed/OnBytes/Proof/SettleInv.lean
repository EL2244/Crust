import MoulinMajority.Sealed.OnBytes.Proof.SettleCalls
/-! # What the books know of the game's runs, tables and dithers -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The parts of the books that name runs of the game. -/
structure Kern (G : Setup) where
  (roots : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))) (base : List ((Dig × Party G) × Base G)) (dealt : List ((Dig × Party G) × Message G))
  (failed : List ((Dig × Party G) × (Party G → PairStreams × PairStreams)))
def sidOf (rid : Dig) (t : Task G) (root : Party G → ℕ ⊕ ℕ) : SessionId G := (t, fun j => if j ∈ t.parties ∪ t.receivers then some (root j) else none, rid)
variable (k : Kern G) (s : St G)
structure Runs (rid : Dig) (t : Task G) (root : Party G → ℕ ⊕ ℕ) (j : Party G) (c : ℕ) (a : PrepRun G) : Prop where
  (seat : a.party = j) (task : a.transcript.task = t) (named : ∀ i ∉ G.corrupt, a.own.1.named i = none)
  shows : ∀ κ ∈ a.wait, (∀ r l, Shows t j (κ r l)) ∧ a.log ≠ []
  fresh : k.dealt.lookup (rid, j) = none → a.transcript.past = [] ∧ k.base.lookup (rid, j) = none
  base : ∀ p ∈ k.base.lookup (rid, j), p.no = c ∧ (p.rounds ↔ j ∈ t.rounders) ∧ (∀ x ∈ p.drawn, x.1.i = j ∧ x.1.rid = rid) ∧ (a.wait.isSome →
    a.transcript.sid = some (sidOf rid t root) ∧ (s.γ.tab rid).isSome ∧ (p.drawn = none → a.transcript.past.length = 1) ∧ ∀ x ∈ p.drawn,
      2 ≤ a.transcript.past.length ∧ (j ∈ t.rounders → t.attempts ≠ 0 → ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ a.own.2 = nth v))
def Over (c : ℕ) : Prop := ∀ a ∈ s.z.1.runs[c]?, a.wait = none
/-- The game's draws for party j in the session rid are set at place c. -/
def SetAt (j : Party G) (rid : Dig) (c : Fin 64) : Prop :=
  ∀ x salt, (s.γ.eat (x, salt)).isSome → x.i = j → x.rid = rid → (s.u.dithers.lookup (x, salt, c)).isSome
def Below' (w : World G) : Prop := ∀ x ∈ w.tables, ∀ j c, x.1.2.1 j = some (.inl c) → c < w.runs.length
structure Inv : Prop where
  below : Below' s.z.1
  noroot : ∀ rid, k.roots.lookup rid = none → s.γ.tab rid = none
  root : ∀ rid t root j c, k.roots.lookup rid = some (t, root) → root j = .inl c → t.Ok ∧ j ∈ t.parties ∧ j ∉ G.corrupt ∧
    s.z.1.tables.lookup (sidOf rid t root) = s.γ.tab rid ∧ (∀ j c, root j = .inl c → c < s.z.1.runs.length) ∧
    ∃ a ∈ s.z.1.runs[c]?, Runs k s rid t root j c a
  once : ∀ rid t root j rid' t' root' j' c, k.roots.lookup rid = some (t, root) → k.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → (rid, j) = (rid', j')
  based : ∀ rid j, ∀ p ∈ k.base.lookup (rid, j), ∃ t root, k.roots.lookup rid = some (t, root) ∧ root j = .inl p.no
  eat : ∀ x salt, (s.γ.eat (x, salt)).isSome → ∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn = some (x, salt) ∧ p.rounds
  opened : ∀ j rid, (j, rid) ∈ s.γ.opened → ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no
  failed : ∀ rid j, (k.failed.lookup (rid, j)).isSome → (∀ i, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome) ∧
    (∃ p ∈ k.base.lookup (rid, j), Over s p.no) ∧ ∀ c, SetAt s j rid c
variable {k s} {s' : St G}
/-- The world keeps its tables and old runs, the ghost its tables and dithers, and the shelf only grows. -/
structure Wider (s s' : St G) : Prop where
  (tables : s'.z.1.tables = s.z.1.tables) (len : s.z.1.runs.length ≤ s'.z.1.runs.length) (runs : ∀ c < s.z.1.runs.length, s'.z.1.runs[c]? = s.z.1.runs[c]?)
  (tab : s'.γ.tab = s.γ.tab) (eat : s'.γ.eat = s.γ.eat) (free : ∀ x, s'.u.Free x → s.u.Free x)
  (streams : ∀ x, (s.u.streams.lookup x).isSome → (s'.u.streams.lookup x).isSome) (dithers : ∀ x, (s.u.dithers.lookup x).isSome → (s'.u.dithers.lookup x).isSome)
theorem Inv.lt (h : Inv k s) {rid j p} (e : k.base.lookup (rid, j) = some p) : p.no < s.z.1.runs.length :=
  let ⟨_, _, e₁, e₂⟩ := h.based _ _ _ e; (h.root _ _ _ _ _ e₁ e₂).2.2.2.2.1 _ _ e₂
theorem Inv.wider (h : Inv k s) (u : Wider s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) : Inv k s' := by
  have ov {rid j p} (e : k.base.lookup (rid, j) = some p) (v : Over s p.no) : Over s' p.no := fun a m => v a (u.runs _ (h.lt e) ▸ m)
  refine ⟨fun x m j c e => (h.below x (u.tables ▸ m) j c e).trans_le u.len, u.tab ▸ h.noroot, fun rid t root j c e e' => ?_, h.once, h.based,
    u.eat ▸ h.eat, fun j rid m => ?_, fun rid j e => ?_⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅, a, m, r⟩ := h.root _ _ _ _ _ e e'
    refine ⟨a₁, a₂, a₃, by rw [u.tables, u.tab]; exact a₄, fun j c e => (a₅ j c e).trans_le u.len, a, (u.runs _ (a₅ _ _ e')).trans m,
      { r with base := fun p m => ?_ }⟩
    obtain ⟨b₁, b₂, b₃, b₄⟩ := r.base p m
    refine ⟨b₁, b₂, b₃, fun w => ⟨(b₄ w).1, u.tab ▸ (b₄ w).2.1, (b₄ w).2.2.1, fun x m => ⟨((b₄ w).2.2.2 x m).1, fun c d => ?_⟩⟩⟩
    exact (((b₄ w).2.2.2 x m).2 c d).imp (fun n f => n (u.free _ f)) (u.eat ▸ id)
  · obtain ⟨p, e, v⟩ := (o j rid m).elim (h.opened j rid) id
    exact ⟨p, e, v.imp_right (ov e)⟩
  · obtain ⟨a₁, ⟨p, m, v⟩, a₃⟩ := h.failed _ _ e
    exact ⟨fun i => ⟨u.streams _ (a₁ i).1, u.streams _ (a₁ i).2⟩, ⟨p, m, ov m v⟩, fun c x salt e e₁ e₂ => u.dithers _ (a₃ c x salt (u.eat ▸ e) e₁ e₂)⟩
theorem Wider.refl : Wider s s := ⟨rfl, le_rfl, fun _ _ => rfl, rfl, rfl, fun _ => id, fun _ => id, fun _ => id⟩
/-- The world, the shelf and the ghost stay. -/
def Still' (s s' : St G) : Prop := s'.z.1 = s.z.1 ∧ s'.u = s.u ∧ s'.γ = s.γ
theorem Inv.still (h : Inv k s) (u : Still' s s') : Inv k s' := by
  obtain ⟨⟨w, z⟩, u', γ⟩ := s'
  obtain ⟨rfl, rfl, rfl⟩ := u
  exact h.wider ⟨rfl, le_rfl, fun _ _ => rfl, rfl, rfl, fun _ => id, fun _ => id, fun _ => id⟩ fun _ _ => .inl
theorem Inv.grown (h : Inv k s) (u : Grown s s') : Inv k s' := by
  obtain ⟨l, rfl⟩ := u
  exact h.wider { Wider.refl (s := s) with free := fun x f z m => f z (List.mem_append_left _ m) } fun _ _ => .inl

/-- The run of party j in the session rid changes, with its entries in the books. -/
theorem Inv.step (h : Inv k s) {rid t root j c a' p'} {dealt : List ((Dig × Party G) × Message G)} (e : k.roots.lookup rid = some (t, root)) (e' : root j = .inl c)
    (u : s'.u = s.u) (runs : s'.z.1.runs = s.z.1.runs.set c a') (op : s'.γ.opened = s.γ.opened)
    (tb : s'.z.1.tables = s.z.1.tables ∧ s'.γ.tab = s.γ.tab ∨ ∃ τ, s'.z.1.tables = (sidOf rid t root, τ) :: s.z.1.tables ∧ s'.γ.tab = update s.γ.tab rid (some τ))
    (no : p'.no = c)
    (eat' : ∀ x salt, ¬ (x.i = j ∧ x.rid = rid) → s'.γ.eat (x, salt) = s.γ.eat (x, salt))
    (eat'' : ∀ x salt, x.i = j → x.rid = rid → (s'.γ.eat (x, salt)).isSome → p'.drawn = some (x, salt) ∧ p'.rounds)
    (de : ∀ y ≠ (rid, j), dealt.lookup y = k.dealt.lookup y)
    (R : Runs { k with base := ((rid, j), p') :: k.base, dealt := dealt } s' rid t root j c a')
    (o : (j, rid) ∈ s.γ.opened → p'.drawn.isSome ∨ a'.wait = none)
    (f : (k.failed.lookup (rid, j)).isSome → a'.wait = none ∧ s'.γ.eat = s.γ.eat) :
    Inv { k with base := ((rid, j), p') :: k.base, dealt := dealt } s' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a, ma, -⟩ := h.root _ _ _ _ _ e e'
  have len : s'.z.1.runs.length = s.z.1.runs.length := by rw [runs, List.length_set]
  have here : s'.z.1.runs[c]? = some a' := by rw [runs]; exact List.getElem?_set_self (a₅ _ _ e')
  have off {y} (n : y ≠ (rid, j)) : (((rid, j), p') :: k.base).lookup y = k.base.lookup y := by rw [List.lookup_cons, beq_false_of_ne n]
  have own : (((rid, j), p') :: k.base).lookup (rid, j) = some p' := by simp
  have ov {rid' j' p} (n : (rid', j') ≠ (rid, j)) (m : k.base.lookup (rid', j') = some p) (v : Over s p.no) : Over s' p.no := fun b x => by
    obtain ⟨_, _, e₁, e₂⟩ := h.based _ _ _ m
    rw [runs, Option.mem_def, List.getElem?_set_ne fun q : c = p.no => n (h.once _ _ _ _ _ _ _ _ _ e₁ e e₂ (q ▸ e'))] at x
    exact v b x
  have tab {rid' t' root' j' c'} (x : k.roots.lookup rid' = some (t', root')) (x' : root' j' = .inl c') :
      s'.z.1.tables.lookup (sidOf rid' t' root') = s'.γ.tab rid' ∧ ((s.γ.tab rid').isSome → (s'.γ.tab rid').isSome) := by
    have := (h.root _ _ _ _ _ x x').2.2.2.1
    obtain ⟨y, y'⟩ | ⟨τ, y, y'⟩ := tb
    · rw [y, y']; exact ⟨this, id⟩
    rw [y, y']
    by_cases n : rid' = rid
    · subst n; cases e.symm.trans x; simp
    · rw [List.lookup_cons, beq_false_of_ne fun c => n (congrArg (·.2.2) c), update_of_ne n]; exact ⟨this, id⟩
  refine ⟨fun x m i d y => ?_, fun rid' x => ?_, fun rid' t' root' j' c' x x' => ?_, h.once, fun rid' j' p m => ?_, fun x salt m => ?_,
    fun j' rid' m => ?_, fun rid' j' m => ?_⟩
  · rw [len]
    obtain ⟨z, -⟩ | ⟨τ, z, -⟩ := tb <;> rw [z] at m
    · exact h.below x m i d y
    rcases List.mem_cons.1 m with rfl | m
    · simp only [sidOf] at y; split_ifs at y; exact a₅ _ _ (Option.some.inj y)
    · exact h.below x m i d y
  · obtain ⟨-, z⟩ | ⟨τ, -, z⟩ := tb <;> rw [z]
    · exact h.noroot _ x
    · rw [update_of_ne fun c => by rw [c, e] at x; cases x]; exact h.noroot _ x
  · obtain ⟨b₁, b₂, b₃, -, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
    refine ⟨b₁, b₂, b₃, (tab x x').1, len ▸ b₅, ?_⟩
    by_cases n : (rid', j') = (rid, j)
    · cases n; cases e.symm.trans x; cases e'.symm.trans x'; exact ⟨a', here, R⟩
    refine ⟨b, by rw [runs, Option.mem_def, List.getElem?_set_ne fun q : c = c' => n (h.once _ _ _ _ _ _ _ _ _ x e x' (q ▸ e'))]; exact mb,
      { r with fresh := fun y => (off n).symm ▸ r.fresh ((de _ n).symm.trans y), base := fun p m => ?_ }⟩
    obtain ⟨d₁, d₂, d₃, d₄⟩ := r.base p ((off n).symm.trans m)
    refine ⟨d₁, d₂, d₃, fun w => ⟨(d₄ w).1, (tab x x').2 (d₄ w).2.1, (d₄ w).2.2.1, fun y m => ⟨((d₄ w).2.2.2 y m).1, fun c d => ?_⟩⟩⟩
    rw [u, eat' y.1 y.2 fun z => n (by rw [← z.1, ← z.2, (d₃ y m).1, (d₃ y m).2])]
    exact ((d₄ w).2.2.2 y m).2 c d
  · by_cases n : (rid', j') = (rid, j)
    · cases n; cases own.symm.trans m; exact ⟨t, root, e, no ▸ e'⟩
    · exact h.based _ _ _ ((off n).symm.trans m)
  · by_cases n : x.i = j ∧ x.rid = rid
    · exact ⟨p', by rw [n.1, n.2]; exact own, eat'' x salt n.1 n.2 m⟩
    · obtain ⟨p, y, z⟩ := h.eat x salt (eat' x salt n ▸ m)
      exact ⟨p, (off fun c => n ⟨congrArg Prod.snd c, congrArg Prod.fst c⟩).trans y, z⟩
  · rw [op] at m
    by_cases n : (rid', j') = (rid, j)
    · cases n; exact ⟨p', own, (o m).imp_right fun w b x => by rw [no] at x; cases here.symm.trans x; exact w⟩
    · obtain ⟨p, y, z⟩ := h.opened _ _ m
      exact ⟨p, (off n).trans y, z.imp_right (ov n y)⟩
  · obtain ⟨b₁, ⟨p, y, z⟩, b₃⟩ := h.failed _ _ m
    refine ⟨u ▸ b₁, ?_, fun c x salt i i₁ i₂ => ?_⟩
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
  refine ⟨h.below, h.noroot, fun rid t root j c x x' => ?_, h.once, fun _ _ p m => h.based _ _ p ((same _).trans m), fun x salt m => same _ ▸ h.eat x salt m,
    fun _ _ m => same _ ▸ h.opened _ _ m, fun _ _ m => same _ ▸ h.failed _ _ m⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b, mb, r⟩ := h.root _ _ _ _ _ x x'
  exact ⟨b₁, b₂, b₃, b₄, b₅, b, mb, { r with fresh := same _ ▸ r.fresh, base := fun p m => r.base p ((same _).trans m) }⟩
end MoulinMajority.Sealed.OnBytes.Settle
