import ExactSeeds.Robust.Proof.Sched
/-! What the table of the oracle gives on the paths of runs. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u u' u₀ v w : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' : ℕ} {r r' : Request X.Γ}
  {m m' : X.Mem} {T T' : X.Tb} {V : X.Vals} {pl pl' : List X.G.Lay} {z z' : X.Shut} {zs zs' : List X.Shut}

/-! ## Rounds -/

theorem Steps.follows (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, t, _, k⟩ := h; ⟨e, y, t, k⟩
/-- A path of the table is a path. -/
theorem path_after (h : ReflTransGen (X.Steps T) u v) : X.After u v := ReflTransGen.mono (fun _ _ => Steps.follows) u v h
theorem trans_follows (h : TransGen (X.Steps T) u v) : TransGen X.Follows u v := TransGen.mono (fun _ _ => Steps.follows) u v h
theorem path_key (h : ReflTransGen (X.Steps T) u v) : v.key = u.key := (after_key (path_after h)).1
theorem path_O (h : ReflTransGen (X.Steps T) u v) : v.O = u.O := (after_key (path_after h)).2.1
theorem path_au (h : ReflTransGen (X.Steps T) u v) : v.au = u.au := (after_key (path_after h)).2.2.2.2.1
theorem path_count (h : ReflTransGen (X.Steps T) u v) : v.count = u.count := (after_key (path_after h)).2.2.2.2.2
theorem Steps.key (h : X.Steps T u v) : v.key = u.key := path_key (.single h)
theorem Steps.round (h : X.Steps T u v) : v.round = u.round + 1 := follows_round h.follows
theorem Steps.goes (h : X.Steps T u v) : u.Goes X.t := let ⟨_, _, t, _⟩ := h; t.1
theorem Steps.prev (h : X.Steps T u v) : v.prev = u.g := by obtain ⟨_, _, -, -, rfl⟩ := h; rfl
theorem key_task (h : u.key = .inl r) : ∃ l, u.task = .run r l := by
  unfold Sight.key at h; split at h
  · cases h; exact ⟨_, ‹_›⟩
  · cases h
theorem task_key (h : u.task = .run r pl) : u.key = .inl r := by simp only [Sight.key, h]
theorem key_O (h : u.key = .inl r) : u.O = r.O := by obtain ⟨l, k⟩ := key_task h; simp only [Sight.O, k]
theorem key_count (h : u.key = .inl r) : u.count = r.attempts.length := by simp only [Sight.count, h, Sum.elim_inl]
theorem key_au (h : u.key = .inl r) : u.au = false := by
  rw [← Bool.not_eq_true, au_iff]; simp [h]
theorem key_of_au (h : u.au = false) : ∃ r, u.key = .inl r := by
  rcases k : u.key with r | l
  exacts [⟨r, rfl⟩, by simp [au_iff.2 ⟨l, k⟩] at h]
theorem key_list {l} (h : u.key = .inr l) : u.task = .audit l ∧ u.au = true ∧ u.count = l.length := by
  refine ⟨?_, au_iff.2 ⟨l, h⟩, by simp only [Sight.count, h, Sum.elim_inr]⟩
  unfold Sight.key at h; split at h
  · cases h
  · cases h; assumption
theorem active_key (h : u.key = .inl r) : u.Active a ↔ a < r.attempts.length ∧ ∀ φ, u.view[2]? = some (.marks φ) → φ a = 0 := by
  obtain ⟨l, k⟩ := key_task h
  refine ⟨fun ⟨_, _, k', q⟩ => ?_, fun q => ⟨r, l, k, q⟩⟩
  cases k.symm.trans k'; exact q

/-! ## Runs -/

theorem Named.opening (h : X.Named m r) (d : X.G.Dg) : X.Opening (m.first r pl d) := ⟨m, r, pl, h.1, h.2.2.1, rfl⟩
theorem InRun.leads (h : X.InRun m T u) : X.Leads m T u := .inl h
theorem InRun.start {d} (n : X.Named m r) (t : T (.name (m.naming r pl)) = some d) : X.InRun m T (m.first r pl d) := ⟨r, pl, d, n, t, .refl⟩
theorem InRun.path (h : X.InRun m T u) (s : ReflTransGen (X.Steps T) u v) : X.InRun m T v :=
  let ⟨r, l, d, n, t, p⟩ := h; ⟨r, l, d, n, t, p.trans s⟩
theorem InRun.step (h : X.InRun m T u) (s : X.Steps T u v) : X.InRun m T v := h.path (.single s)
theorem InRun.opening (h : X.InRun m T u) : ∃ u₀, X.Opening u₀ ∧ X.InRun m T u₀ ∧ ReflTransGen (X.Steps T) u₀ u :=
  let ⟨_, _, d, n, t, p⟩ := h; ⟨_, n.opening d, .start n t, p⟩
theorem InRun.grown (h : X.InRun m T u) : X.Grown u := let ⟨u₀, o, _, p⟩ := h.opening; ⟨u₀, .inl o, path_after p⟩
theorem InRun.induction {P : X.G.Sight → Prop} (h : X.InRun m T u)
    (first : ∀ r pl d, X.Named m r → T (.name (m.naming r pl)) = some d → P (m.first r pl d))
    (next : ∀ u e y, X.InRun m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → P u → P (X.next u e y)) : P u := by
  obtain ⟨r, l, d, n, t, p⟩ := h
  induction p with
  | refl => exact first r l d n t
  | tail p s ih => obtain ⟨e, y, k, c, rfl⟩ := s; exact next _ e y ⟨r, l, d, n, t, p⟩ k c ih
theorem InRun.cases (h : X.InRun m T v) : (∃ r pl d, X.Named m r ∧ T (.name (m.naming r pl)) = some d ∧ v = m.first r pl d) ∨
    ∃ u e y, X.InRun m T u ∧ X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y := by
  obtain ⟨r, l, d, n, t, p⟩ := h
  rcases p.cases_tail with rfl | ⟨u, q, e, y, k, c, rfl⟩
  exacts [.inl ⟨r, l, d, n, t, rfl⟩, .inr ⟨u, e, y, ⟨r, l, d, n, t, q⟩, k, c, rfl⟩]
theorem InRun.called (h : X.InRun m T u) : ∃ r l d, u.task = .run r l ∧ u.key = .inl r ∧ X.Named m r ∧ T (.name (m.naming r l)) = some d ∧
    ReflTransGen (X.Steps T) (m.first r l d) u :=
  let ⟨r, l, d, n, t, p⟩ := h; ⟨r, l, d, after_task (path_after p), path_key p, n, t, p⟩
theorem InRun.key (h : X.InRun m T u) : ∃ r, u.key = .inl r ∧ X.Named m r := let ⟨r, _, _, _, k, n, _⟩ := h.called; ⟨r, k, n⟩
theorem InRun.named (h : X.InRun m T u) (q : u.key = .inl r) : X.Named m r := by
  obtain ⟨r', k, n⟩ := h.key
  cases q.symm.trans k; exact n
theorem InRun.au (h : X.InRun m T u) : u.au = false := let ⟨_, k, _⟩ := h.key; key_au k
/-- Labels tell names apart. -/
theorem Tidy.tag (t : X.Tidy m T) {x x' : Name} (h : x.2 < 2 ^ 16 ∧ m.digest x.1 ≠ none) (h' : x'.2 < 2 ^ 16 ∧ m.digest x'.1 ≠ none)
    (e : m.tag x = m.tag x') : x = x' := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 h'.2
  simp only [Mem.tag, hd, hd', Option.getD_some, Prod.mk.injEq] at e
  refine Prod.ext (t.batches _ _ d hd (e.1 ▸ hd')) ?_
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e.2
  rwa [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at this
theorem Tidy.naming (t : X.Tidy m T) (h : X.Named m r) (h' : X.Named m r') (e : m.naming r pl = m.naming r' pl') :
    r = r' ∧ pl = pl' := by
  have inj {l l' : List Name} (k : ∀ x ∈ l, x.2 < 2 ^ 16 ∧ m.digest x.1 ≠ none) (k' : ∀ x ∈ l', x.2 < 2 ^ 16 ∧ m.digest x.1 ≠ none)
      (e : l.map m.tag = l'.map m.tag) : l = l' := by
    induction l generalizing l' with
    | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
    | cons x l ih =>
      rcases l' with _ | ⟨x', l'⟩
      · cases e
      simp only [List.map_cons, List.cons.injEq] at e
      rw [t.tag (k x (by simp)) (k' x' (by simp)) e.1, ih (fun y hy => k y (by simp [hy])) (fun y hy => k' y (by simp [hy])) e.2]
  obtain ⟨_, _, as, gs, _, _⟩ := r
  obtain ⟨_, _, as', gs', _, _⟩ := r'
  simp only [Mem.naming, Named.mk.injEq] at e
  obtain ⟨rfl, rfl, e, e', rfl, rfl, rfl⟩ := e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_left _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_left _ k)) e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_right _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_right _ k)) e'
  exact ⟨rfl, rfl⟩
/-- A digest fixes the view of a run. -/
theorem InRun.unique (t : X.Tidy m T) (h : X.InRun m T u) (h' : X.InRun m T u') (e : u.g = u'.g) : u = u' := by
  revert u'
  refine h.induction (P := fun u => ∀ {u'}, X.InRun m T u' → u.g = u'.g → u = u') (fun r l d n c u' h' e => ?_)
    fun w x y _ _ c ih u' h' e => ?_
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', -, -, c', rfl⟩
    · obtain rfl : d = d' := e
      obtain ⟨rfl, rfl⟩ := t.naming n n' (Hash.name.inj (t.calls _ _ _ _ d c c' rfl rfl))
      rfl
    · cases t.calls _ _ _ _ d c c' rfl (congrArg some e.symm)
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', l', -, c', rfl⟩
    · cases t.calls _ _ _ _ d' c c' (congrArg some e) rfl
    · obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some e.symm))
      obtain rfl := ih l' e₁
      obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
      rfl
/-- The names and the label that a view of a run holds on an attempt. -/
theorem InRun.seen (h : X.InRun m T u) (q : u.key = .inl r) {x} (l : r.attempts[a]? = some x) : (u.seen a).name = x ∧
    (u.seen a).tag = m.tag x ∧ ((u.seen a).kept, (u.seen a).fresh) = ((m.reqs[x.1]?).bind (·.attempts[x.2]?)).getD default := by
  obtain ⟨r', pl, d, -, k, -, -, p⟩ := h.called
  cases q.symm.trans k
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ := after_names (path_after p) a
  rw [e₁, e₂, e₃, e₄]
  simp only [Mem.first, l, Option.getD_some, Option.map_some, Option.bind_some, and_self]

/-! ## Refused attempts -/

/-- The entry that a round leaves is read from the next view. -/
theorem Closes.next (h : X.Closes T u z) : ∃ v, X.Steps T u v ∧ u.key = .inl z.1.req ∧ z.1.a < z.1.req.attempts.length ∧
    z.2.1 = v.g ∧ z.2.2 = v.seen z.1.a := by
  obtain ⟨e, y, k, c, r, a, q, l, -, -, rfl⟩ := h
  exact ⟨_, ⟨e, y, k, c, rfl⟩, q, l, rfl, rfl⟩
theorem Closes.key (h : X.Closes T u z) : u.key = .inl z.1.req := let ⟨_, _, k, _⟩ := h.next; k
theorem Closes.goes (h : X.Closes T u z) : u.Goes X.t := let ⟨_, s, _⟩ := h.next; s.goes
/-- The name, the label and the parts of an entry. -/
theorem Closes.seen (h : X.Closes T u z) (l : X.InRun m T u) : z.2.2.name = z.1.name ∧ z.1.name ∈ z.1.req.attempts ∧ X.Named m z.1.req ∧
    z.2.2.tag = m.tag z.1.name ∧ (z.2.2.kept, z.2.2.fresh) = ((m.reqs[z.1.name.1]?).bind (·.attempts[z.1.name.2]?)).getD default := by
  obtain ⟨v, s, k, lt, -, q⟩ := h.next
  have n : z.1.req.attempts[z.1.a]? = some z.1.name := by simp [Refusal.name, Request.name, lt]
  obtain ⟨k₁, k₂⟩ := (l.step s).seen (s.key.trans k) n
  rw [q]
  exact ⟨k₁, List.mem_of_getElem? n, l.named k, k₂⟩
/-- The digest of an entry fixes the round that left it. -/
theorem Closes.same (t : X.Tidy m T) (h : X.Closes T u z) (h' : X.Closes T u' z') (l : X.InRun m T u) (l' : X.InRun m T u')
    (e : z.2.1 = z'.2.1) : u = u' := by
  obtain ⟨x, y, -, c, _, _, -, -, -, -, rfl⟩ := h
  obtain ⟨x', y', -, c', _, _, -, -, -, -, rfl⟩ := h'
  exact l.unique t l' (Hash.chain.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some e.symm))).2.1
/-- The label and the digest fix an entry. -/
theorem Closes.unique (t : X.Tidy m T) (h : X.Closes T u z) (h' : X.Closes T u' z') (l : X.InRun m T u) (l' : X.InRun m T u')
    (e : (z.2.2.tag, z.2.1) = (z'.2.2.tag, z'.2.1)) : z = z' := by
  obtain rfl := h.same t h' l l' (Prod.mk.inj e).2
  obtain ⟨-, k₁, n, k₂, -⟩ := h.seen l
  obtain ⟨-, k₁', n', k₂', -⟩ := h'.seen l
  have nm := t.tag (n.2.2.2.1 _ (List.mem_append_left _ k₁)) (n'.2.2.2.1 _ (List.mem_append_left _ k₁'))
    (k₂.symm.trans ((Prod.mk.inj e).1.trans k₂'))
  obtain ⟨x, y, -, c, r, a, q, lt, -, -, rfl⟩ := h
  obtain ⟨x', y', -, c', r', a', q', lt', -, -, rfl⟩ := h'
  cases q.symm.trans q'
  obtain ⟨-, -, rfl⟩ := Hash.chain.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some (Prod.mk.inj e).2.symm))
  obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
  obtain rfl : a = a' := (List.getElem?_inj lt n.2.2.1).1 (by simpa [Refusal.name, Request.name, lt, lt'] using nm)
  rfl
/-- The name of an audit fixes its list. -/
theorem listing_inj (t : X.Tidy m T) {l l' : List X.Shut} (h : ∀ z ∈ l, ∃ u, X.InRun m T u ∧ X.Closes T u z)
    (h' : ∀ z ∈ l', ∃ u, X.InRun m T u ∧ X.Closes T u z) (e : listing l = listing l') : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.map_eq_nil_iff.1 e.symm).symm
  | cons x l ih =>
    rcases l' with _ | ⟨x', l'⟩
    · cases e
    simp only [listing, List.map_cons, List.cons.injEq] at e
    obtain ⟨u, k, c⟩ := h x (by simp)
    obtain ⟨u', k', c'⟩ := h' x' (by simp)
    rw [c.unique t c' k k' e.1, ih (fun y hy => h y (by simp [hy])) (fun y hy => h' y (by simp [hy])) e.2]

/-! ## Growth -/

section Mono
variable (d : ∀ b g, m.digest b = some g → m'.digest b = some g)
include d
theorem tag_mono {x : Name} (h : m.digest x.1 ≠ none) : m'.tag x = m.tag x := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h
  simp only [Mem.tag, hg, d _ _ hg]
theorem Named.mono (h : X.Named m r) (q : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) : X.Named m' r :=
  ⟨h.1, h.2.1, h.2.2.1, fun y k => ⟨(h.2.2.2.1 y k).1, by
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (h.2.2.2.1 y k).2
    simp [d _ _ hg]⟩, fun y k => q _ (h.2.2.2.1 y (List.mem_append_left _ k)).2 ▸ h.2.2.2.2 y k⟩
theorem Named.naming (h : X.Named m r) : m'.naming r pl = m.naming r pl := by
  simp only [Mem.naming]
  rw [List.map_congr_left fun x k => tag_mono d (h.2.2.2.1 x (List.mem_append_left _ k)).2,
    List.map_congr_left fun x k => tag_mono d (h.2.2.2.1 x (List.mem_append_right _ k)).2]
theorem Named.first_eq (h : X.Named m r) (q : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) (g : X.G.Dg) :
    m'.first r pl g = m.first r pl g := by
  simp only [Mem.first]
  congr 1
  funext a
  rcases k : r.attempts[a]? with _ | x
  · rfl
  · have := (h.2.2.2.1 x (List.mem_append_left _ (List.mem_of_getElem? k))).2
    simp only [Option.bind_some, Option.map_some, q _ this, tag_mono d this]
end Mono
section Mono
variable (t : ∀ z y, gives z y ≠ none → T z = some y → T' z = some y)
include t
theorem Steps.mono (h : X.Steps T u v) : X.Steps T' u v := let ⟨e, y, k, c, n⟩ := h; ⟨e, y, k, t _ _ (Option.some_ne_none _) c, n⟩
theorem path_mono (h : ReflTransGen (X.Steps T) u v) : ReflTransGen (X.Steps T') u v := ReflTransGen.mono (fun _ _ s => s.mono t) u v h
theorem Closes.mono (h : X.Closes T u z) : X.Closes T' u z := let ⟨e, y, k, c, n⟩ := h; ⟨e, y, k, t _ _ (Option.some_ne_none _) c, n⟩
variable (d : ∀ b g, m.digest b = some g → m'.digest b = some g) (q : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?)
include d q
theorem InRun.mono (h : X.InRun m T u) : X.InRun m' T' u := by
  obtain ⟨r, l, g, n, c, p⟩ := h
  exact ⟨r, l, g, n.mono d q, by rw [n.naming d]; exact t _ _ (Option.some_ne_none _) c, by rw [n.first_eq d q]; exact path_mono t p⟩
theorem Due.mono {l} (h : X.Due m T l) : X.Due m' T' l := ⟨h.1, fun z k => let ⟨u, a, b⟩ := h.2 z k; ⟨u, a.mono t d q, b.mono t⟩⟩
theorem Before.mono (h : X.Before m T u v) : X.Before m' T' u v :=
  h.imp (·.mono t) fun ⟨z, zs, g, a, b, c, w, k, n⟩ => ⟨z, zs, g, a.mono t d q, t _ _ (Option.some_ne_none _) b, c, w, k, n.mono t⟩
end Mono
end ExactSeeds.Robust.Proof.Setup
