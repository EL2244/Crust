import ExactSeeds.SlotRuns.Proof.Sched
/-! What the table of the oracle gives. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

variable {m m' : X.Mem} {T T' : X.Tb} {V : X.Vals} {p : X.Pub} {pend : X.Pend} {j : X.G.H}
  {pl pl' : X.G.Plan}
theorem Steps.follows (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, t, _, k⟩ := h; ⟨e, y, t, k⟩
/-- A path of the table is a path. -/
theorem path_after (h : ReflTransGen (X.Steps T) u v) : X.After u v := ReflTransGen.mono (fun _ _ => Steps.follows) u v h
theorem trans_follows (h : TransGen (X.Steps T) u v) : TransGen X.Follows u v := TransGen.mono (fun _ _ => Steps.follows) u v h
theorem path_req (h : ReflTransGen (X.Steps T) u v) : v.req = u.req := after_req (path_after h)
theorem Steps.req (h : X.Steps T u v) : v.req = u.req := path_req (.single h)
theorem Steps.round (h : X.Steps T u v) : v.round = u.round + 1 := follows_round h.follows
theorem Steps.goes (h : X.Steps T u v) : u.Goes X.t := let ⟨_, _, t, _⟩ := h; t.1
theorem Named.first {r} (h : X.Named m r) (d : X.G.Dg) : X.First (m.first r pl d) := ⟨h.1, h.2.2.1, m, rfl⟩
theorem Leads.grown (h : X.Leads m T u) : X.Grown u := let ⟨_, _, d, n, _, p⟩ := h; ⟨_, n.first d, path_after p⟩
theorem Leads.step (h : X.Leads m T u) (s : X.Steps T u v) : X.Leads m T v := let ⟨r, l, d, n, t, p⟩ := h; ⟨r, l, d, n, t, p.tail s⟩
theorem Leads.path (h : X.Leads m T u) (s : ReflTransGen (X.Steps T) u v) : X.Leads m T v :=
  let ⟨r, l, d, n, t, p⟩ := h; ⟨r, l, d, n, t, p.trans s⟩
theorem Leads.start {r d} (n : X.Named m r) (t : T (.name (m.naming r pl)) = some d) : X.Leads m T (m.first r pl d) :=
  ⟨r, pl, d, n, t, .refl⟩
/-- Induction along the calls of the table. -/
theorem Leads.induction {P : X.G.Sight → Prop} (h : X.Leads m T u)
    (first : ∀ r pl d, X.Named m r → T (.name (m.naming r pl)) = some d → P (m.first r pl d))
    (next : ∀ u e y, X.Leads m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → P u → P (X.next u e y)) : P u := by
  obtain ⟨r, l, d, n, t, p⟩ := h
  induction p with
  | refl => exact first r l d n t
  | tail p s ih => obtain ⟨e, y, k, c, rfl⟩ := s; exact next _ e y ⟨r, l, d, n, t, p⟩ k c ih
theorem Leads.cases (h : X.Leads m T v) : (∃ r pl d, X.Named m r ∧ T (.name (m.naming r pl)) = some d ∧ v = m.first r pl d) ∨
    ∃ u e y, X.Leads m T u ∧ X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y := by
  obtain ⟨r, l, d, n, t, p⟩ := h
  rcases p.cases_tail with rfl | ⟨u, q, e, y, k, c, rfl⟩
  exacts [.inl ⟨r, l, d, n, t, rfl⟩, .inr ⟨u, e, y, ⟨r, l, d, n, t, q⟩, k, c, rfl⟩]
theorem Leads.named (h : X.Leads m T u) : X.Named m u.req := by
  obtain ⟨r, l, d, n, -, p⟩ := h
  rwa [path_req p]
theorem Leads.called (h : X.Leads m T u) : ∃ d, T (.name (m.naming u.req u.plan)) = some d ∧
    ReflTransGen (X.Steps T) (m.first u.req u.plan d) u := by
  obtain ⟨r, l, d, -, t, p⟩ := h
  obtain rfl : u.req = r := path_req p
  obtain rfl : u.plan = l := after_plan (path_after p)
  exact ⟨d, t, p⟩
theorem Leads.fair (h : X.Leads m T u) (s : X.Safe m T V) : V.Fair u :=
  h.induction (fun _ _ d n _ => .first (n.first d)) fun u e y l k c ih => .next ih k (s u e y l k c)
theorem next_g : (X.next u e y).g = y.1 := rfl
/-- The digest of a view is the answer to a call. -/
theorem Leads.given (h : X.Leads m T u) : ∃ z y, T z = some y ∧ gives z y = u.g := by
  rcases h.cases with ⟨r, l, d, -, t, rfl⟩ | ⟨u, e, y, -, -, c, rfl⟩
  exacts [⟨_, _, t, rfl⟩, ⟨_, _, c, rfl⟩]
/-- Labels tell names apart. -/
theorem Tidy.tag (t : X.Tidy m T) {x x' : Name} (h : x.2 < 2 ^ 16 ∧ m.digest x.1 ≠ none) (h' : x'.2 < 2 ^ 16 ∧ m.digest x'.1 ≠ none)
    (e : m.tag x = m.tag x') : x = x' := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 h'.2
  simp only [Mem.tag, hd, hd', Option.getD_some, Prod.mk.injEq] at e
  refine Prod.ext (t.batches _ _ d hd (e.1 ▸ hd')) ?_
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e.2
  rwa [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at this
theorem Tidy.naming (t : X.Tidy m T) {r r'} (h : X.Named m r) (h' : X.Named m r') (e : m.naming r pl = m.naming r' pl') :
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
  obtain ⟨_, _, _, as, gs, _⟩ := r
  obtain ⟨_, _, _, as', gs', _⟩ := r'
  simp only [Mem.naming, Named.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, e, e', rfl, rfl⟩ := e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_left _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_left _ k)) e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_right _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_right _ k)) e'
  exact ⟨rfl, rfl⟩
/-- A digest fixes the view, and a view has one view before it. -/
theorem Leads.unique (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (e : u.g = u'.g) : u = u' := by
  revert u'
  refine h.induction (P := fun u => ∀ {u'}, X.Leads m T u' → u.g = u'.g → u = u') (fun r l d n c u' h' e => ?_)
    fun w x y _ _ c ih u' h' e => ?_
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', -, -, c', rfl⟩
    · obtain rfl : d = d' := e
      obtain ⟨rfl, rfl⟩ := t.naming n n' (Hash.name.inj (t.calls _ _ _ _ c c' rfl))
      rfl
    · cases t.calls _ _ _ _ c c' e
  · rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨w', x', y', l', -, c', rfl⟩
    · cases t.calls _ _ _ _ c c' e
    · obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (t.calls _ _ _ _ c c' e)
      obtain rfl := ih l' e₁
      obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
      rfl
theorem Leads.parent (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (s : X.Steps T u v) (s' : X.Steps T u' v) : u = u' := by
  obtain ⟨x, y, -, c, e⟩ := s
  obtain ⟨x', y', -, c', e'⟩ := s'
  exact h.unique t h' (Hash.chain.inj (t.calls _ _ _ _ c c' (congrArg Sight.g (e.symm.trans e')))).2.1
theorem Leads.back (h : X.Leads m T v) : v.round = 0 ∨ ∃ u, X.Leads m T u ∧ X.Steps T u v := by
  rcases h.cases with ⟨r, _, d, -, -, rfl⟩ | ⟨u, e, y, l, k, c, rfl⟩
  exacts [.inl rfl, .inr ⟨u, l, e, y, k, c, rfl⟩]
/-- A view of round 0 is the first view of its request. -/
theorem Leads.zero (h : X.Leads m T u) (r : u.round = 0) : T (.name (m.naming u.req u.plan)) = some u.g ∧ u = m.first u.req u.plan u.g := by
  rcases h.cases with ⟨r, _, d, -, t, rfl⟩ | ⟨u, e, y, l, k, c, rfl⟩
  exacts [⟨t, rfl⟩, absurd r (Nat.succ_ne_zero _)]
/-- A path before a view of the table lies in the table. -/
theorem Leads.before (t : X.Tidy m T) (h : X.Leads m T v) : ∃ u₀, X.First u₀ ∧ X.Leads m T u₀ ∧ ReflTransGen (X.Steps T) u₀ v :=
  let ⟨_, _, d, n, c, p⟩ := h; have := t; ⟨_, n.first d, .start n c, p⟩
/-- Two views before one view lie on one path. -/
theorem Leads.line (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (s : ReflTransGen (X.Steps T) u v)
    (s' : ReflTransGen (X.Steps T) u' v) : ReflTransGen (X.Steps T) u u' ∨ ReflTransGen (X.Steps T) u' u := by
  induction s with
  | refl => exact .inr s'
  | tail p s ih =>
    rcases s'.cases_tail with rfl | ⟨w, p', k⟩
    · exact .inl (p.tail s)
    · obtain rfl := (h.path p).parent t (h'.path p') s k
      exact ih p'
section Mono
variable (d : ∀ b g, m.digest b = some g → m'.digest b = some g) {r : RunReq X.Γ.N}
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
theorem Steps.mono (h : X.Steps T u v) (t : ∀ z y, T z = some y → T' z = some y) : X.Steps T' u v :=
  let ⟨e, y, k, c, n⟩ := h; ⟨e, y, k, t _ _ c, n⟩
theorem path_mono (h : ReflTransGen (X.Steps T) u v) (t : ∀ z y, T z = some y → T' z = some y) : ReflTransGen (X.Steps T') u v :=
  ReflTransGen.mono (fun _ _ s => Steps.mono s t) u v h
/-- Paths stay as the table and the memory grow. -/
theorem Leads.mono (h : X.Leads m T u) (t : ∀ z y, T z = some y → T' z = some y) (d : ∀ b g, m.digest b = some g → m'.digest b = some g)
    (r : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) : X.Leads m' T' u := by
  obtain ⟨q, l, g, n, c, p⟩ := h
  exact ⟨q, l, g, n.mono d r, by rw [n.naming d]; exact t _ _ c, by rw [n.first_eq d r]; exact path_mono p t⟩
/-- The names and the label that a view holds on an attempt. -/
theorem Leads.seen (h : X.Leads m T u) {x} (l : u.req.attempts[a]? = some x) : (u.seen a).name = x ∧ (u.seen a).tag = m.tag x ∧
    ((u.seen a).kept, (u.seen a).fresh) = ((m.reqs[x.1]?).bind (·.attempts[x.2]?)).getD default := by
  obtain ⟨d, -, p⟩ := h.called
  obtain ⟨e₁, e₂, e₃, e₄⟩ := after_names (path_after p) a
  rw [e₁, e₂, e₃, e₄]
  simp only [Mem.first, l, Option.getD_some, Option.map_some, Option.bind_some, and_self]
theorem tag_inj (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (l : a < u.req.attempts.length)
    (l' : a' < u'.req.attempts.length) (e : (u.seen a).tag = (u'.seen a').tag) : (u.seen a).name = (u'.seen a').name := by
  obtain ⟨n, k, -⟩ := h.seen (List.getElem?_eq_getElem l)
  obtain ⟨n', k', -⟩ := h'.seen (List.getElem?_eq_getElem l')
  rw [n, n']
  exact t.tag (h.named.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem l)))
    (h'.named.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem l'))) (k.symm.trans (e.trans k'))
end ExactSeeds.SlotRuns.Proof.Setup
