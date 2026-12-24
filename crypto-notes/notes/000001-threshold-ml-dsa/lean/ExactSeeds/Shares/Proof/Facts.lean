import ExactSeeds.Shares.Proof.Sched
import ExactSeeds.Shares.Proof.FactsOwner
/-! What the table of the oracle and the order of acts give. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

variable {m m' : X.Mem} {T T' : X.Tb} {V : X.Vals} {p : X.Pub} {pend : X.Pend} {j : X.G.H}
theorem Steps.follows (h : X.Steps T u v) : X.Follows u v := let ⟨e, y, t, _, k⟩ := h; ⟨e, y, t, k⟩
/-- A path of the table is a path. -/
theorem path_after (h : ReflTransGen (X.Steps T) u v) : X.After u v := ReflTransGen.mono (fun _ _ => Steps.follows) u v h
theorem trans_follows (h : TransGen (X.Steps T) u v) : TransGen X.Follows u v := TransGen.mono (fun _ _ => Steps.follows) u v h
theorem path_req (h : ReflTransGen (X.Steps T) u v) : v.req = u.req := after_req (path_after h)
theorem Steps.req (h : X.Steps T u v) : v.req = u.req := path_req (.single h)
theorem Steps.round (h : X.Steps T u v) : v.round = u.round + 1 := follows_round h.follows
theorem Steps.goes (h : X.Steps T u v) : u.Goes X.t := let ⟨_, _, t, _⟩ := h; t.1
theorem Named.first {r} (h : X.Named m r) (d : X.G.Dg) : X.First (m.first r d) := ⟨h.1, h.2.2.1, m, rfl⟩
theorem Leads.grown (h : X.Leads m T u) : X.Grown u := let ⟨_, d, n, _, p⟩ := h; ⟨_, n.first d, path_after p⟩
theorem Leads.step (h : X.Leads m T u) (s : X.Steps T u v) : X.Leads m T v := let ⟨r, d, n, t, p⟩ := h; ⟨r, d, n, t, p.tail s⟩
theorem Leads.path (h : X.Leads m T u) (s : ReflTransGen (X.Steps T) u v) : X.Leads m T v :=
  let ⟨r, d, n, t, p⟩ := h; ⟨r, d, n, t, p.trans s⟩
theorem Leads.start {r d} (n : X.Named m r) (t : T (.name (m.naming r)) = some d) : X.Leads m T (m.first r d) := ⟨r, d, n, t, .refl⟩
/-- Induction along the calls of the table. -/
theorem Leads.induction {P : X.G.Sight → Prop} (h : X.Leads m T u)
    (first : ∀ r d, X.Named m r → T (.name (m.naming r)) = some d → P (m.first r d))
    (next : ∀ u e y, X.Leads m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → P u → P (X.next u e y)) : P u := by
  obtain ⟨r, d, n, t, p⟩ := h
  induction p with
  | refl => exact first r d n t
  | tail p s ih => obtain ⟨e, y, k, c, rfl⟩ := s; exact next _ e y ⟨r, d, n, t, p⟩ k c ih
theorem Leads.cases (h : X.Leads m T v) : (∃ r d, X.Named m r ∧ T (.name (m.naming r)) = some d ∧ v = m.first r d) ∨
    ∃ u e y, X.Leads m T u ∧ X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y := by
  obtain ⟨r, d, n, t, p⟩ := h
  rcases p.cases_tail with rfl | ⟨u, q, e, y, k, c, rfl⟩
  exacts [.inl ⟨r, d, n, t, rfl⟩, .inr ⟨u, e, y, ⟨r, d, n, t, q⟩, k, c, rfl⟩]
theorem Leads.named (h : X.Leads m T u) : X.Named m u.req := by
  obtain ⟨r, d, n, -, p⟩ := h
  rwa [path_req p]
theorem Leads.called (h : X.Leads m T u) : ∃ d, T (.name (m.naming u.req)) = some d ∧
    ReflTransGen (X.Steps T) (m.first u.req d) u := by
  obtain ⟨r, d, -, t, p⟩ := h
  obtain rfl : u.req = r := path_req p
  exact ⟨d, t, p⟩
theorem Leads.fair (h : X.Leads m T u) (s : X.Safe m T V) : V.Fair u :=
  h.induction (fun _ d n _ => .first (n.first d)) fun u e y l k c ih => .next ih k (s u e y l k c)
theorem next_g : (X.next u e y).g = y.1 := rfl
/-- The digest of a view is the answer to a call. -/
theorem Leads.given (h : X.Leads m T u) : ∃ z y, T z = some y ∧ gives z y = u.g := by
  rcases h.cases with ⟨r, d, -, t, rfl⟩ | ⟨u, e, y, -, -, c, rfl⟩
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
theorem Tidy.naming (t : X.Tidy m T) {r r'} (h : X.Named m r) (h' : X.Named m r') (e : m.naming r = m.naming r') : r = r' := by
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
  obtain ⟨rfl, rfl, rfl, e, e', rfl⟩ := e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_left _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_left _ k)) e
  obtain rfl := inj (fun x k => h.2.2.2.1 x (List.mem_append_right _ k)) (fun x k => h'.2.2.2.1 x (List.mem_append_right _ k)) e'
  rfl
/-- A digest fixes the view, and a view has one view before it. -/
theorem Leads.unique (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (e : u.g = u'.g) : u = u' := by
  revert u'
  refine h.induction (P := fun u => ∀ {u'}, X.Leads m T u' → u.g = u'.g → u = u') (fun r d n c u' h' e => ?_)
    fun w x y _ _ c ih u' h' e => ?_
  · rcases h'.cases with ⟨r', d', n', c', rfl⟩ | ⟨w', x', y', -, -, c', rfl⟩
    · obtain rfl : d = d' := e
      rw [t.naming n n' (Hash.name.inj (t.calls _ _ _ _ c c' rfl))]
    · cases t.calls _ _ _ _ c c' e
  · rcases h'.cases with ⟨r', d', n', c', rfl⟩ | ⟨w', x', y', l', -, c', rfl⟩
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
  rcases h.cases with ⟨r, d, -, -, rfl⟩ | ⟨u, e, y, l, k, c, rfl⟩
  exacts [.inl rfl, .inr ⟨u, l, e, y, k, c, rfl⟩]
/-- A view of round 0 is the first view of its request. -/
theorem Leads.zero (h : X.Leads m T u) (r : u.round = 0) : T (.name (m.naming u.req)) = some u.g ∧ u = m.first u.req u.g := by
  rcases h.cases with ⟨r, d, -, t, rfl⟩ | ⟨u, e, y, l, k, c, rfl⟩
  exacts [⟨t, rfl⟩, absurd r (Nat.succ_ne_zero _)]
/-- A path before a view of the table lies in the table. -/
theorem Leads.before (t : X.Tidy m T) (h : X.Leads m T v) : ∃ u₀, X.First u₀ ∧ X.Leads m T u₀ ∧ ReflTransGen (X.Steps T) u₀ v :=
  let ⟨_, d, n, c, p⟩ := h; have := t; ⟨_, n.first d, .start n c, p⟩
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
theorem Named.naming (h : X.Named m r) : m'.naming r = m.naming r := by
  simp only [Mem.naming]
  rw [List.map_congr_left fun x k => tag_mono d (h.2.2.2.1 x (List.mem_append_left _ k)).2,
    List.map_congr_left fun x k => tag_mono d (h.2.2.2.1 x (List.mem_append_right _ k)).2]
theorem Named.first_eq (h : X.Named m r) (q : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) (g : X.G.Dg) :
    m'.first r g = m.first r g := by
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
  obtain ⟨q, g, n, c, p⟩ := h
  exact ⟨q, g, n.mono d r, by rw [n.naming d]; exact t _ _ c, by rw [n.first_eq d r]; exact path_mono p t⟩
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

/-! ## The order of acts -/

theorem corrupt_le (X : Setup) : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
/-- A set of the size of an online set has an honest member. -/
theorem honest {O : Finset X.G.H} (h : #O = X.Γ.T) : ∃ j, j ∈ O \ X.C :=
  let ⟨j, a, b⟩ := ExactSeeds.Proof.exists_honest X.corrupt_le (P := O) (by have := X.fits.profile.online; omega); ⟨j, mem_sdiff.2 ⟨a, b⟩⟩
/-- What holds of a view on which a party has sent. -/
theorem Order.of_said (o : Order p pend) (h : p.Leads u) (s : p.said u.g j) :
    j ∉ X.C ∧ HasSent X.Γ p.st j u.req u.view ∧ u.step X.t ≠ .stop ∧ p.Came j u := by
  obtain ⟨u', l, e, k⟩ := o.said _ _ s
  rwa [h.unique o.tidy l e.symm]
theorem _root_.ExactSeeds.Proof.HasSent.has {st : X.St} {r w} (h : HasSent X.Γ st j r w) : Has st j r :=
  let ⟨x, a, b, _⟩ := h; ⟨x, a, b⟩
theorem Order.has_fit (o : Order p pend) {r} (h : Has p.st j r) : Fit r ∧ j ∈ r.O :=
  let S := (o.reach.runs j).has h; ⟨⟨S.card, S.sub, S.approvers⟩, S.mem⟩
theorem Order.fit (o : Order p pend) (h : p.Leads u) (s : p.said u.g j) : Fit u.req ∧ j ∈ u.req.O \ X.C :=
  let k := o.of_said h s; let f := o.has_fit k.2.1.has; ⟨f.1, mem_sdiff.2 ⟨f.2, k.1⟩⟩
/-- A party that has sent on a view has sent on all views before it. -/
theorem Order.said_before (o : Order p pend) (h : p.said v.g j) (l : p.Leads u) (s : ReflTransGen (X.Steps p.T) u v) : p.said u.g j := by
  induction s with
  | refl => exact h
  | tail q s ih => exact ih ((o.of_said ((Leads.path l q).step s) h).2.2.2 _ (l.path q) s).1
/-- All views before a view on which all have sent are such views too. -/
theorem Order.whole_back (o : Order p pend) (h : p.Whole v) (l : p.Leads u) (s : ReflTransGen (X.Steps p.T) u v) : p.Whole u :=
  ⟨l, path_req s ▸ h.2.1, fun j k => o.said_before (h.2.2 j (path_req s ▸ k)) l s⟩
theorem Order.sent (o : Order p pend) (h : p.Whole u) : Protocol.Sent X.Γ X.C p.st u.req u.view :=
  fun j a b => (o.of_said h.1 (h.2.2 j (mem_sdiff.2 ⟨a, b⟩))).2.1
/-- All that completes with all online parties on an attempt lies on one path. -/
theorem Order.chain (o : Order p pend) (h : p.Whole u) (h' : p.Whole u') (l : a < u.req.attempts.length)
    (l' : a' < u'.req.attempts.length) (e : (u.seen a).name = (u'.seen a').name) :
    a = a' ∧ (ReflTransGen (X.Steps p.T) u u' ∨ ReflTransGen (X.Steps p.T) u' u) := by
  have n := (Leads.grown h.1).name l
  have n' := (Leads.grown h'.1).name l'
  obtain ⟨r, -, nd⟩ := ExactSeeds.Proof.one_chain X.fits.profile X.corrupt_le o.reach.batches o.reach.runs h.2.1 h'.2.1 (o.sent h) (o.sent h')
    (List.mem_of_getElem? n) (List.mem_of_getElem? (e ▸ n'))
  obtain ⟨j, hj⟩ := honest h.2.1
  exact ⟨(List.getElem?_inj l nd).1 (by rw [n, e, r, n']), o.line j u u' h.1 h'.1 (h.2.2 j hj) (h'.2.2 j (r ▸ hj)) r⟩
/-- After a round with a Verdict, one view goes on. -/
theorem Steps.forced (h : X.Grown u) (q : u.check X.t ≠ none) (s : X.Steps T u v) (s' : X.Steps T u u') (n : v.step X.t ≠ .stop)
    (n' : u'.step X.t ≠ .stop) : v = u' := by
  obtain ⟨e, y, k, c, rfl⟩ := s
  obtain ⟨e', y', k', c', rfl⟩ := s'
  obtain rfl := Setup.forced h q k n
  obtain rfl := Setup.forced h q k' n'
  obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
  rfl
/-- A place at which all online parties send has completed only if all honest ones have sent. -/
theorem Order.done_whole (o : Order p pend) (h : p.Done u a z)
    (w : X.Masked z ∨ ∃ s, z = .plain .short (.shift s) ∨ z = .plain .two (.mark s)) : p.Whole u :=
  let ⟨_, s⟩ := h.2.2.1; ⟨h.1, (o.fit h.1 s).1.1, fun j k => h.2.2.2 j (senders_all h.2.1 w ▸ k)⟩
/-- A party sends Low, Band or Release only after a Verdict of all honest online parties. -/
theorem came_check (h : p.Leads v) (c : p.Came j v) (q : (∃ a g, v.step X.t = .low a g) ∨ (∃ a g D, v.step X.t = .band a g D) ∨
    ∃ a, v.step X.t = .release a) : ∃ u, p.Whole u ∧ X.Steps p.T u v ∧ u.check X.t ≠ none := by
  rcases Leads.back h with r | ⟨u, l, s⟩
  · have := ((Leads.grown h).first r).step.2
    simp [this] at q
  · have k := after_check l.grown s.follows q
    exact ⟨u, (c u l s).2 k, s, k⟩
theorem long_step {x} (h : u.Holds X.t a (.plain .long x)) : (∃ a g, u.step X.t = .low a g) ∨ (∃ a g D, u.step X.t = .band a g D) ∨
    ∃ a, u.step X.t = .release a := by
  cases x
  exacts [.inl ⟨a, h⟩, .inr (.inl (let ⟨g, D, k, _⟩ := h; ⟨a, g, D, k⟩)), .inr (.inr ⟨a, h⟩)]
/-- A place other than Top completes on one view only. -/
theorem Order.done_once (o : Order p pend) (h : p.Done u a z) (h' : p.Done u' a' z) (e : (u.seen a).name = (u'.seen a').name)
    (n : ∀ i b, z ≠ .plain .two (.top i b)) : u = u' ∧ a = a' := by
  have l := ((Leads.grown h.1).holds_lt h.2.1).1
  have l' := ((Leads.grown h'.1).holds_lt h'.2.1).1
  have far {u u' : X.G.Sight} (h : p.Done u a z) (h' : p.Done u' a z) (s : ReflTransGen (X.Steps p.T) u u') : u = u' :=
    (reflTransGen_iff_eq_or_transGen.1 s).elim Eq.symm fun s =>
      (once (Leads.grown h.1) (trans_follows s) h.2.1 h'.2.1).elim
  by_cases w : X.Masked z ∨ ∃ s, z = .plain .short (.shift s) ∨ z = .plain .two (.mark s)
  · obtain ⟨rfl, s | s⟩ := o.chain (o.done_whole h w) (o.done_whole h' w) l l' e
    exacts [⟨far h h' s, rfl⟩, ⟨(far h' h s).symm, rfl⟩]
  obtain ⟨x, rfl⟩ : ∃ x, z = .plain .long x := by
    rcases z with ⟨_ | _ | _, x⟩ | _ | _
    · cases x
      exacts [(n _ _ rfl).elim, (w (.inr ⟨_, .inr rfl⟩)).elim]
    · cases x
      exacts [(w (.inl trivial)).elim, (w (.inr ⟨_, .inl rfl⟩)).elim]
    exacts [⟨x, rfl⟩, (w (.inl trivial)).elim, (w (.inl trivial)).elim]
  obtain ⟨j, s⟩ := h.2.2.1
  obtain ⟨j', s'⟩ := h'.2.2.1
  obtain ⟨-, -, ns, c⟩ := o.of_said h.1 s
  obtain ⟨-, -, ns', c'⟩ := o.of_said h'.1 s'
  obtain ⟨w, hw, k, q⟩ := came_check h.1 c (long_step h.2.1)
  obtain ⟨w', hw', k', q'⟩ := came_check h'.1 c' (long_step h'.2.1)
  have onward {u u' w w' : X.G.Sight} (hw : p.Whole w) (k : X.Steps p.T w u) (k' : X.Steps p.T w' u') (q : w.check X.t ≠ none)
      (ns : u.step X.t ≠ .stop) (ns' : u'.step X.t ≠ .stop) (s : ReflTransGen (X.Steps p.T) w w') :
      ReflTransGen (X.Steps p.T) u u' := by
    rcases s.cases_head with rfl | ⟨x, k₁, s⟩
    · rw [k.forced (Leads.grown hw.1) q k' ns ns']
    · have nx : x.step X.t ≠ .stop := by
        rcases s.cases_head with rfl | ⟨_, k₂, -⟩
        exacts [k'.goes.1, k₂.goes.1]
      rw [k.forced (Leads.grown hw.1) q k₁ ns nx]
      exact s.tail k'
  obtain ⟨rfl, s | s⟩ := o.chain hw hw' (k.req ▸ l) (k'.req ▸ l')
    (by rw [← (after_names (.single k.follows) a).1, ← (after_names (.single k'.follows) a').1, e])
  exacts [⟨far h h' (onward hw k k' q ns ns' s), rfl⟩, ⟨(far h' h (onward hw' k' k q' ns' ns s)).symm, rfl⟩]
/-- The attempt still owns its kept part while an honest party is about to send Shift or Mark on it. -/
theorem Order.owner (o : Order p pend) {i n} (e : pend = some (i, n, v)) (s : ∃ side, v.step X.t = .shift side ∨ v.step X.t = .mark side)
    (q : v.Active a) : ∃ y, p.st.owner y = v.req.attempts[a]? := by
  obtain ⟨hi, -, -, -, -, -, -, live, hx, lv⟩ := o.pend i n v e
  obtain rfl : live = true := lv.2 (by obtain ⟨_, s | s⟩ := s <;> simp [Sight.Goes, s])
  refine live_owner X.fits.profile X.corrupt_le o.reach hi hx q.1 ?_
  obtain ⟨_ | _, s | s⟩ := s
  · obtain ⟨w, k⟩ := ExactSeeds.Proof.step_shift_false.1 s
    exact .inl (by simp [k])
  · obtain ⟨w, x, k⟩ := ExactSeeds.Proof.step_mark_false.1 s
    exact .inl (by simp [k])
  · obtain ⟨w, x, φ, k, -⟩ := ExactSeeds.Proof.step_shift_true.1 s
    exact .inr ⟨w, x, φ, by simp [k], q.2 φ (by simp [k])⟩
  · obtain ⟨w, x, φ, x', k, -⟩ := ExactSeeds.Proof.step_mark_true.1 s
    exact .inr ⟨w, x, φ, by simp [k], q.2 φ (by simp [k])⟩
/-- The parts that a view names are those of the values, and all that it reads comes from batches that have passed. -/
theorem Order.parts (o : Order p pend) (f : Filled p.st) (h : p.Leads u) (s : Has p.st j u.req) (l : a < u.req.attempts.length) :
    p.st.values.parts (u.seen a).name = ((u.seen a).kept, (u.seen a).fresh) ∧
      ∀ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: u.req.gates, p.m.passed x.1 := by
  have S := (o.reach.runs j).has s
  obtain ⟨n, -, k⟩ := Leads.seen h (List.getElem?_eq_getElem l)
  obtain ⟨ps, ⟨r, hr, lr⟩, d⟩ := S.attempt _ (List.getElem_mem l)
  rw [← n] at k ps hr lr d
  have k' : ((u.seen a).kept, (u.seen a).fresh) = r.attempts.getD (u.seen a).name.2 default := by
    rw [k, o.reqs, List.getElem?_map]
    rw [ExactSeeds.Proof.reqOf] at hr
    rw [hr, Option.bind_some, List.getD_eq_getElem?_getD]
  obtain ⟨pk, pf⟩ := part_of hr lr
  rw [← k'] at pk pf
  refine ⟨(f.parts _ r (o.reach.batches.passed ps) hr).trans k'.symm, fun x hx => (o.passed _).2 ?_⟩
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  exacts [ps, ((o.reach.items j).part d ps pk).2, ((o.reach.items j).part d ps pf).2, (S.gate x hx).2.1]
end ExactSeeds.Shares.Proof.Setup
