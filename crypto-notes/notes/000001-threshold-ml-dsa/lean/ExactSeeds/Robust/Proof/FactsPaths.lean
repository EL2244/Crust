import ExactSeeds.Robust.Proof.FactsRuns
/-! What the table of the oracle gives on the paths of runs and audits. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u u' u₀ v w : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' : ℕ} {r r' : Request X.Γ}
  {m m' : X.Mem} {T T' : X.Tb} {V : X.Vals} {pl pl' : List X.G.Lay} {z z' : X.Shut} {zs zs' : List X.Shut} {d : X.G.Dg}

/-! ## The first view of an audit -/

theorem auditing_key : (auditing X.t z zs y).key = .inr ((z :: zs).map (·.1)) := rfl
theorem auditing_g : (auditing X.t z zs y).g = y.1 := rfl
theorem auditing_round : (auditing X.t z zs y).round = 0 := rfl
theorem auditing_O : (auditing X.t z zs y).O = z.1.req.O := rfl
theorem auditing_au : (auditing X.t z zs y).au = true := (key_list auditing_key).2.1
theorem auditing_count : (auditing X.t z zs y).count = (z :: zs).length := (key_list auditing_key).2.2.trans (List.length_map _)
theorem auditing_names {s : X.Shut} (h : (z :: zs)[a]? = some s) : ((auditing X.t z zs y).seen a).name = s.2.2.name ∧
    ((auditing X.t z zs y).seen a).kept = s.2.2.kept ∧ ((auditing X.t z zs y).seen a).fresh = s.2.2.fresh ∧
    ((auditing X.t z zs y).seen a).tag = s.2.2.tag := by
  obtain rfl : (z :: zs).getD a z = s := by rw [List.getD_eq_getElem?_getD, h]; rfl
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem Due.first (h : X.Due m T (z :: zs)) (y) : X.First (auditing X.t z zs y) :=
  .inr ⟨z, zs, y, rfl, h.1, fun w k => let ⟨u, l, e, y, t, _, s⟩ := h.2 w k; let ⟨u₀, o, _, p⟩ := l.opening
    ⟨u₀, u, e, y, o, path_after p, t, s⟩⟩
/-- The first view of a run has no lucky weights. -/
theorem Opening.not_hidden (h : X.Opening u) : ¬ V.Hidden u := by
  rintro ⟨c, ⟨a, k, -⟩ | ⟨x, k, -⟩⟩
  · simp [Sight.level, Sight.clock, h.step.2] at k
  · simp [Sight.check, h.step.2] at k

/-! ## Paths -/

theorem Leads.path (h : X.Leads m T u) (s : ReflTransGen (X.Steps T) u v) : X.Leads m T v :=
  h.imp (·.path s) fun ⟨z, zs, g, a, b, p⟩ => ⟨z, zs, g, a, b, p.trans s⟩
theorem Leads.step (h : X.Leads m T u) (s : X.Steps T u v) : X.Leads m T v := h.path (.single s)
theorem Leads.start (n : X.Named m r) (t : T (.name (m.naming r pl)) = some d) : X.Leads m T (m.first r pl d) := .inl (.start n t)
theorem Leads.audit (n : X.Due m T (z :: zs)) (t : T (.audit (listing (z :: zs))) = some y) : X.Leads m T (auditing X.t z zs y) :=
  .inr ⟨z, zs, y, n, t, .refl⟩
theorem Leads.onward (h : X.Leads m T u) (s : X.Before m T u v) : X.Leads m T v :=
  s.elim h.step fun ⟨_, _, _, a, b, c, _⟩ => c ▸ .audit a b
/-- A path before a view of the table lies in the table. -/
theorem Leads.before (h : X.Leads m T v) : ∃ u₀, X.First u₀ ∧ X.Leads m T u₀ ∧ ReflTransGen (X.Steps T) u₀ v :=
  h.elim (fun h => let ⟨u₀, o, l, p⟩ := h.opening; ⟨u₀, .inl o, l.leads, p⟩) fun ⟨_, _, g, a, b, p⟩ => ⟨_, a.first g, .audit a b, p⟩
theorem Leads.grown (h : X.Leads m T u) : X.Grown u := let ⟨u₀, f, _, p⟩ := h.before; ⟨u₀, f, path_after p⟩
theorem Leads.inRun (h : X.Leads m T u) (q : u.au = false) : X.InRun m T u :=
  h.elim id fun ⟨_, _, _, _, _, p⟩ => by simp [path_au p, auditing_au] at q
theorem Leads.inAudit (h : X.Leads m T u) (q : u.au = true) : ∃ z zs g, X.Due m T (z :: zs) ∧ T (.audit (listing (z :: zs))) = some g ∧
    ReflTransGen (X.Steps T) (auditing X.t z zs g) u := h.resolve_left fun k => by simp [k.au] at q
theorem Leads.named (h : X.Leads m T u) (q : u.key = .inl r) : X.Named m r := (h.inRun (key_au q)).named q
/-- Induction along the calls of the table. -/
theorem Leads.induction {P : X.G.Sight → Prop} (h : X.Leads m T u)
    (first : ∀ r pl d, X.Named m r → T (.name (m.naming r pl)) = some d → P (m.first r pl d))
    (audit : ∀ z zs g, X.Due m T (z :: zs) → T (.audit (listing (z :: zs))) = some g → P (auditing X.t z zs g))
    (next : ∀ u e y, X.Leads m T u → X.Takes u e y → T (.chain (u.round + 1) u.g e) = some y → P u → P (X.next u e y)) : P u := by
  rcases h with h | ⟨z, zs, g, n, t, p⟩
  · exact h.induction first fun u e y l => next u e y l.leads
  induction p with
  | refl => exact audit z zs g n t
  | tail p s ih => obtain ⟨e, y, k, c, rfl⟩ := s; exact next _ e y (.inr ⟨z, zs, g, n, t, p⟩) k c ih
theorem Leads.cases (h : X.Leads m T v) : (∃ r pl d, X.Named m r ∧ T (.name (m.naming r pl)) = some d ∧ v = m.first r pl d) ∨
    (∃ z zs g, X.Due m T (z :: zs) ∧ T (.audit (listing (z :: zs))) = some g ∧ v = auditing X.t z zs g) ∨
    ∃ u e y, X.Leads m T u ∧ X.Takes u e y ∧ T (.chain (u.round + 1) u.g e) = some y ∧ v = X.next u e y := by
  rcases h with h | ⟨z, zs, g, n, t, p⟩
  · exact h.cases.imp_right fun ⟨u, e, y, l, k⟩ => .inr ⟨u, e, y, l.leads, k⟩
  rcases p.cases_tail with rfl | ⟨u, q, e, y, k, c, rfl⟩
  exacts [.inr (.inl ⟨z, zs, g, n, t, rfl⟩), .inr (.inr ⟨u, e, y, .inr ⟨z, zs, g, n, t, q⟩, k, c, rfl⟩)]
theorem Leads.fair (h : X.Leads m T u) (s : X.Safe m T V) : V.Fair u :=
  h.induction (fun _ _ d n _ => .first (.inl (n.opening d)) (n.opening d).not_hidden)
    (fun z zs g n t => .first (n.first g) (s.2 z zs g n t)) fun u e y l k c ih => .next ih k (s.1 u e y l k c)
/-- The digest of a view is the answer to a call. -/
theorem Leads.given (h : X.Leads m T u) : ∃ z y, T z = some y ∧ gives z y = some u.g := by
  rcases h.cases with ⟨r, l, d, -, t, rfl⟩ | ⟨z, zs, g, -, t, rfl⟩ | ⟨u, e, y, -, -, c, rfl⟩
  exacts [⟨_, _, t, rfl⟩, ⟨_, _, t, rfl⟩, ⟨_, _, c, rfl⟩]
/-- A digest fixes the view, and a view has one view before it on its path. -/
theorem Leads.unique (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (e : u.g = u'.g) : u = u' := by
  revert u'
  refine h.induction (P := fun u => ∀ {u'}, X.Leads m T u' → u.g = u'.g → u = u') (fun r l d n c u' h' e => ?_)
    (fun z zs g n c u' h' e => ?_) fun w x y _ _ c ih u' h' e => ?_
  all_goals rcases h'.cases with ⟨r', l'', d', n', c', rfl⟩ | ⟨z', zs', g', n', c', rfl⟩ | ⟨w', x', y', l', -, c', rfl⟩
  · exact (InRun.start n c).unique t (.start n' c') e
  · cases t.calls _ _ _ _ d c c' rfl (congrArg some e.symm)
  · cases t.calls _ _ _ _ d c c' rfl (congrArg some e.symm)
  · cases t.calls _ _ _ _ d' c c' (congrArg some e) rfl
  · cases listing_inj t n.2 n'.2 (Hash.audit.inj (t.calls _ _ _ _ g.1 c c' rfl (congrArg some e.symm)))
    obtain rfl : g = g' := Option.some.inj (c.symm.trans c')
    rfl
  · cases t.calls _ _ _ _ g.1 c c' rfl (congrArg some e.symm)
  · cases t.calls _ _ _ _ d' c c' (congrArg some e) rfl
  · cases t.calls _ _ _ _ y.1 c c' rfl (congrArg some e.symm)
  · obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some e.symm))
    obtain rfl := ih l' e₁
    obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
    rfl
theorem Leads.parent (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (s : X.Steps T u v) (s' : X.Steps T u' v) : u = u' := by
  obtain ⟨x, y, -, c, e⟩ := s
  obtain ⟨x', y', -, c', e'⟩ := s'
  exact h.unique t h' (Hash.chain.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some (congrArg Sight.g (e'.symm.trans e))))).2.1
theorem Leads.back (h : X.Leads m T v) : v.round = 0 ∨ ∃ u, X.Leads m T u ∧ X.Steps T u v := by
  rcases h.cases with ⟨r, _, d, -, -, rfl⟩ | ⟨z, zs, g, -, -, rfl⟩ | ⟨u, e, y, l, k, c, rfl⟩
  exacts [.inl rfl, .inl rfl, .inr ⟨u, l, e, y, k, c, rfl⟩]
/-- A view of round 0 is the first view of a run or of an audit. -/
theorem Leads.zero (h : X.Leads m T v) (q : v.round = 0) :
    (∃ r pl d, X.Named m r ∧ T (.name (m.naming r pl)) = some d ∧ v = m.first r pl d) ∨
      ∃ z zs g, X.Due m T (z :: zs) ∧ T (.audit (listing (z :: zs))) = some g ∧ v = auditing X.t z zs g := by
  rcases h.cases with k | k | ⟨u, e, y, l, k, c, rfl⟩
  exacts [.inl k, .inr k, absurd q (Nat.succ_ne_zero _)]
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
/-- Paths stay as the table and the memory grow, and they read calls on names and chains only. -/
theorem Leads.mono (h : X.Leads m T u) (t : ∀ z y, gives z y ≠ none → T z = some y → T' z = some y)
    (d : ∀ b g, m.digest b = some g → m'.digest b = some g) (r : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) : X.Leads m' T' u :=
  h.imp (·.mono t d r) fun ⟨z, zs, g, a, b, p⟩ => ⟨z, zs, g, a.mono t d r, t _ _ (Option.some_ne_none _) b, path_mono t p⟩
/-- Views directly before one another have one online set. -/
theorem Before.O (s : X.Before m T u v) : v.O = u.O := by
  rcases s with s | ⟨z, zs, g, n, -, rfl, w, k, c⟩
  · exact path_O (.single s)
  · rw [auditing_O, key_O c.key]; exact n.1.2.2 w k z (by simp)
theorem Before.goes (s : X.Before m T u v) : u.Goes X.t := s.elim (·.goes) fun ⟨_, _, _, _, _, _, _, _, c⟩ => c.goes
/-- No view stands before the first view of a run. -/
theorem not_before_first (s : X.Before m T u (m'.first r pl d)) : False := by
  rcases s with s | ⟨z, zs, g, -, -, k, -⟩
  · exact absurd s.round.symm (Nat.succ_ne_zero _)
  · cases congrArg Sight.key k
/-- The views before the first view of an audit are those that leave its entries. -/
theorem Before.audit (t : X.Tidy m T) (s : X.Before m T u (auditing X.t z zs y)) (n : X.Due m T (z :: zs))
    (c : T (.audit (listing (z :: zs))) = some y) : ∃ w ∈ z :: zs, X.Closes T u w := by
  rcases s with s | ⟨z', zs', g, n', c', k, q⟩
  · exact absurd s.round.symm (Nat.succ_ne_zero _)
  · rwa [listing_inj t n.2 n'.2 (Hash.audit.inj (t.calls _ _ _ _ y.1 c c' rfl (congrArg some (congrArg Sight.g k.symm))))]
/-- A view of a later round has a round before it. -/
theorem Before.steps (s : X.Before m T u v) (q : v.round ≠ 0) : X.Steps T u v :=
  s.resolve_right fun ⟨_, _, _, _, _, k, _⟩ => q (k ▸ rfl)
/-- The names and the label that a view holds on an attempt. -/
theorem Leads.seen (h : X.Leads m T u) (l : a < u.count) : (u.seen a).name.2 < 2 ^ 16 ∧ m.digest (u.seen a).name.1 ≠ none ∧
    (u.seen a).tag = m.tag (u.seen a).name ∧
    ((u.seen a).kept, (u.seen a).fresh) = ((m.reqs[(u.seen a).name.1]?).bind (·.attempts[(u.seen a).name.2]?)).getD default := by
  rcases h with h | ⟨z, zs, g, n, -, p⟩
  · obtain ⟨r, k, n⟩ := h.key
    rw [key_count k] at l
    obtain ⟨k₁, k₂⟩ := h.seen k (List.getElem?_eq_getElem l)
    have := n.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem l))
    rw [k₁]; exact ⟨this.1, this.2, k₂⟩
  · rw [path_count p, auditing_count] at l
    obtain ⟨e₁, e₂, e₃, e₄, -⟩ := after_names (path_after p) a
    obtain ⟨f₁, f₂, f₃, f₄⟩ := auditing_names (y := g) (List.getElem?_eq_getElem l)
    obtain ⟨w, k, c⟩ := n.2 _ (List.getElem_mem l)
    obtain ⟨k₁, k₂, k₃, k₄⟩ := c.seen k
    have := k₃.2.2.2.1 _ (List.mem_append_left _ k₂)
    rw [e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄, k₁]; exact ⟨this.1, this.2, k₄⟩
theorem tag_inj (t : X.Tidy m T) (h : X.Leads m T u) (h' : X.Leads m T u') (l : a < u.count) (l' : a' < u'.count)
    (e : (u.seen a).tag = (u'.seen a').tag) : (u.seen a).name = (u'.seen a').name :=
  let k := h.seen l; let k' := h'.seen l'; t.tag ⟨k.1, k.2.1⟩ ⟨k'.1, k'.2.1⟩ (k.2.2.1.symm.trans (e.trans k'.2.2.1))
end ExactSeeds.Robust.Proof.Setup
