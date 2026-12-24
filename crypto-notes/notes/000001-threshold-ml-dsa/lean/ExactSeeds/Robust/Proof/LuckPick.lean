import ExactSeeds.Robust.Proof.LuckPaths
/-! A digest fixes a view under all choices of digests. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open Protocol (partsOf)
open SlotRuns.Proof (Lot lotOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {σ σ' : ℕ → Option X.G.Dg} {r r' : Request X.Γ} {u u' u₀ u₀' v : X.G.Sight} {pl pl' : List X.G.Lay}
  {w w' : X.Shut} {ws ws' l l' : List X.Shut}
/-- A name or the name of an audit gave the digest. -/
def Rooted (T : X.Tb) (g : X.G.Dg) : Prop := ∃ z y, T z = some y ∧ gives z y = some g ∧ ∀ k d e, z ≠ .chain k d e
/-- Two paths that end at one digest start at one digest, and are equal if they start at one view. -/
theorem path_eq (t : X.Tidy m T) (p : ReflTransGen (X.Steps T) u₀ u) (p' : ReflTransGen (X.Steps T) u₀' u') (n : Rooted T u₀.g)
    (n' : Rooted T u₀'.g) (e : u.g = u'.g) : u₀.g = u₀'.g ∧ (u₀ = u₀' → u = u') := by
  induction p generalizing u' with
  | refl =>
    rcases p'.cases_tail with rfl | ⟨v', -, x', y', -, c', rfl⟩
    · exact ⟨e, id⟩
    · obtain ⟨z, y, c, k, q⟩ := n
      exact absurd (t.calls _ _ _ _ _ c c' k (congrArg some e.symm)) (q _ _ _)
  | tail _ s ih =>
    obtain ⟨x, y, -, c, rfl⟩ := s
    rcases p'.cases_tail with rfl | ⟨v', s', x', y', -, c', rfl⟩
    · obtain ⟨z, y', c', k, q⟩ := n'
      exact absurd (t.calls _ _ _ _ _ c' c k (congrArg some e)) (q _ _ _)
    · obtain ⟨-, e₁, rfl⟩ := Hash.chain.inj (t.calls _ _ _ _ _ c c' rfl (congrArg some e.symm))
      refine ⟨(ih s' e₁).1, fun q => ?_⟩
      obtain rfl := (ih s' e₁).2 q
      rw [Option.some.inj (c.symm.trans c')]
variable (σ σ' u) in
/-- The two choices agree on the batches that the view names. -/
def Agrees : Prop := ∀ a < u.count, ∀ x ∈ (u.seen a).name :: gates u a, σ' x.1 = σ x.1
theorem Agrees.after (s : Agrees σ σ' u) (p : X.After u v) : Agrees σ σ' v := by
  intro a h
  obtain ⟨k, -, -, -, -, c⟩ := after_key p
  simp only [gates, k, (after_names p a).1]
  exact s a (c ▸ h)

section Picks
variable (G : Ground m st T) (p : Picks m st σ) (p' : Picks m st σ')
include G p p'
/-- A digest belongs to one batch under all choices. -/
theorem pick_batch {b b' d} (e : σ b = some d) (e' : σ' b' = some d) : b = b' := by
  rcases p b with k | ⟨g, k, -, -, y, o, rfl⟩ <;> rcases p' b' with k' | ⟨g', k', -, -, y', o', rfl⟩
  · exact G.tidy.batches _ _ d (k ▸ e) (k' ▸ e')
  · obtain rfl : g' = d := Option.some.inj (k'.symm.trans e')
    exact (G.tidy.offers _ _ _ (k ▸ e) o').symm
  · obtain rfl : g = d := Option.some.inj (k.symm.trans e)
    exact G.tidy.offers _ _ _ (k' ▸ e') o
  · obtain rfl : g = d := Option.some.inj (k.symm.trans e)
    obtain rfl : g' = g := Option.some.inj (k'.symm.trans e')
    rw [Option.some.inj (o.symm.trans o')]
theorem pick_names {l l' : List Name} (k : ∀ x ∈ l, x.2 < 2 ^ 16 ∧ σ x.1 ≠ none) (k' : ∀ x ∈ l', x.2 < 2 ^ 16 ∧ σ' x.1 ≠ none)
    (e : l.map (picked m σ).tag = l'.map (picked m σ').tag) : l = l' ∧ ∀ x ∈ l, σ' x.1 = σ x.1 := by
  induction l generalizing l' with
  | nil => exact ⟨(List.map_eq_nil_iff.1 e.symm).symm, by simp⟩
  | cons x l ih =>
    rcases l' with _ | ⟨x', l'⟩
    · cases e
    simp only [List.map_cons, List.cons.injEq] at e
    obtain ⟨rfl, q⟩ := ih (fun y hy => k y (by simp [hy])) (fun y hy => k' y (by simp [hy])) e.2
    obtain ⟨h₁, h₂⟩ := k x (by simp)
    obtain ⟨h₁', h₂'⟩ := k' x' (by simp)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h₂
    obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.1 h₂'
    have e := e.1
    simp only [Mem.tag, hd, hd', Option.getD_some, Prod.mk.injEq] at e
    obtain rfl : x = x' := by
      refine Prod.ext (pick_batch G p p' hd (e.1 ▸ hd')) ?_
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e.2
      rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₁'] at this
    exact ⟨rfl, List.forall_mem_cons.2 ⟨by rw [hd, hd', e.1], q⟩⟩
theorem pick_naming (h : X.Named (picked m σ) r) (h' : X.Named (picked m σ') r')
    (e : (picked m σ).naming r pl = (picked m σ').naming r' pl') :
    r = r' ∧ pl = pl' ∧ ∀ x ∈ r.attempts ++ r.gates, σ' x.1 = σ x.1 := by
  obtain ⟨_, _, as, gs, _, _⟩ := r
  obtain ⟨_, _, as', gs', _, _⟩ := r'
  simp only [Mem.naming, Named.mk.injEq] at e
  obtain ⟨rfl, rfl, e, e', rfl, rfl, rfl⟩ := e
  obtain ⟨rfl, q⟩ := pick_names G p p' (fun x k => h.2.2.2.1 x (List.mem_append_left _ k))
    (fun x k => h'.2.2.2.1 x (List.mem_append_left _ k)) e
  obtain ⟨rfl, q'⟩ := pick_names G p p' (fun x k => h.2.2.2.1 x (List.mem_append_right _ k))
    (fun x k => h'.2.2.2.1 x (List.mem_append_right _ k)) e'
  exact ⟨rfl, rfl, fun x k => (List.mem_append.1 k).elim (q x) (q' x)⟩
/-- A digest fixes the view of a run, and the choice on the batches of its request. -/
theorem pick_run (h : X.InRun (picked m σ) T u) (h' : X.InRun (picked m σ') T u') (e : u.g = u'.g) :
    u = u' ∧ ∀ r, u.key = .inl r → ∀ x ∈ r.attempts ++ r.gates, σ' x.1 = σ x.1 := by
  obtain ⟨r, pl, d, n, c, s⟩ := h
  obtain ⟨r', pl', d', n', c', s'⟩ := h'
  obtain ⟨e₀, k⟩ := path_eq G.tidy s s' ⟨_, _, c, rfl, nofun⟩ ⟨_, _, c', rfl, nofun⟩ e
  obtain rfl : d = d' := e₀
  obtain ⟨rfl, rfl, q⟩ := pick_naming G p p' n n' (Hash.name.inj (G.tidy.calls _ _ _ _ _ c c' rfl rfl))
  refine ⟨k ((root_congr (m' := picked m σ') n fun x k => ⟨q x k, rfl⟩).2.2 d).symm, fun r' k' => ?_⟩
  obtain rfl : r = r' := Sum.inl.inj ((after_key (path_after s)).1.symm.trans k')
  exact q
/-- A label and a last digest fix an entry of an audit. -/
theorem pick_shut (h : X.InRun (picked m σ) T u) (c : X.Closes T u w) (h' : X.InRun (picked m σ') T u') (c' : X.Closes T u' w')
    (e : (w.2.2.tag, w.2.1) = (w'.2.2.tag, w'.2.1)) : w = w' ∧ ∀ x ∈ w.1.req.attempts ++ w.1.req.gates, σ' x.1 = σ x.1 := by
  obtain ⟨k, -, n, -, e1, -, e2⟩ := run_closes h c
  obtain ⟨k', -, n', -, e1', -, e2'⟩ := run_closes h' c'
  obtain ⟨x, y, -, c, r, a, -, la, -, -, rfl⟩ := c
  obtain ⟨x', y', -, c', r', a', -, la', -, -, rfl⟩ := c'
  obtain ⟨e, d⟩ := Prod.mk.inj e
  obtain ⟨-, g, rfl⟩ := Hash.chain.inj (G.tidy.calls _ _ _ _ _ c c' rfl (congrArg some d.symm))
  obtain ⟨rfl, q⟩ := pick_run G p p' h h' g
  obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
  obtain rfl : r = r' := Sum.inl.inj (k.symm.trans k')
  have one := (pick_names G p p' (l := [_]) (l' := [_])
    (fun x hx => List.mem_singleton.1 hx ▸ n.2.2.2.1 _ (List.mem_append_left _ (List.mem_of_getElem? e1)))
    (fun x hx => List.mem_singleton.1 hx ▸ n'.2.2.2.1 _ (List.mem_append_left _ (List.mem_of_getElem? e1')))
    (congrArg (fun x => [x]) (e2.symm.trans (e.trans e2')))).1
  obtain rfl : a = a' := (List.getElem?_inj la n.2.2.1).1 (e1.trans ((congrArg some (List.cons.inj one).1).trans e1'.symm))
  exact ⟨rfl, q r k⟩
theorem pick_list (h : ∀ w ∈ l, ∃ u, X.InRun (picked m σ) T u ∧ X.Closes T u w)
    (h' : ∀ w ∈ l', ∃ u, X.InRun (picked m σ') T u ∧ X.Closes T u w) (e : listing l = listing l') :
    l = l' ∧ ∀ w ∈ l, ∀ x ∈ w.1.req.attempts ++ w.1.req.gates, σ' x.1 = σ x.1 := by
  induction l generalizing l' with
  | nil => exact ⟨(List.map_eq_nil_iff.1 e.symm).symm, by simp⟩
  | cons w l ih =>
    rcases l' with _ | ⟨w', l'⟩
    · cases e
    obtain ⟨e₀, e'⟩ := List.cons.inj e
    obtain ⟨rfl, q⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => h' y (List.mem_cons_of_mem _ hy)) e'
    obtain ⟨u, i, c⟩ := h w List.mem_cons_self
    obtain ⟨u', i', c'⟩ := h' w' List.mem_cons_self
    obtain ⟨rfl, q'⟩ := pick_shut G p p' i c i' c' e₀
    exact ⟨rfl, List.forall_mem_cons.2 ⟨q', q⟩⟩
/-- The input of its name fixes an audit, and the choice on the batches that it names. -/
theorem pick_due (h : X.Due (picked m σ) T (w :: ws)) (h' : X.Due (picked m σ') T (w' :: ws'))
    (e : listing (w :: ws) = listing (w' :: ws')) : w = w' ∧ ws = ws' ∧ ∀ g, Agrees σ σ' (auditing X.t w ws g) := by
  obtain ⟨e, q⟩ := pick_list G p p' h.2 h'.2 e
  refine ⟨(List.cons.inj e).1, (List.cons.inj e).2, fun g a l x hx => ?_⟩
  obtain ⟨s, hs, e1, -, -, -, e5⟩ := auditing_at l
  obtain ⟨u, i, c⟩ := h.2 s hs
  obtain ⟨-, -, -, -, e2, -⟩ := run_closes i c
  rw [e1, e5] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [q s hs _ (List.mem_append_left _ (List.mem_of_getElem? e2)), q s hs _ (List.mem_append_right _ hx)]
/-- A digest fixes the view under all choices, and the choice on the batches that the view names. -/
theorem pick_unique (h : X.Leads (picked m σ) T u) (h' : X.Leads (picked m σ') T u') (e : u.g = u'.g) : u = u' ∧ Agrees σ σ' u := by
  rcases h with h | ⟨w, ws, g, d, c, s⟩ <;> rcases h' with h' | ⟨w', ws', g', d', c', s'⟩
  · obtain ⟨e, q⟩ := pick_run G p p' h h' e
    refine ⟨e, fun a l x hx => ?_⟩
    obtain ⟨r, -, k, -, -, n⟩ := run_names h
    simp only [Sight.count, gates, k, Sum.elim_inl] at l hx
    rw [(n a _ (List.getElem?_eq_getElem l)).1] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [q r k _ (List.mem_append_left _ (List.getElem_mem l)), q r k _ (List.mem_append_right _ hx)]
  · obtain ⟨r, pl, d, n, c, s⟩ := h
    have := (path_eq G.tidy s s' ⟨_, _, c, rfl, nofun⟩ ⟨_, _, c', rfl, nofun⟩ e).1
    cases G.tidy.calls _ _ _ _ _ c c' rfl (congrArg some this.symm)
  · obtain ⟨r, pl, d, n, c', s'⟩ := h'
    have := (path_eq G.tidy s s' ⟨_, _, c, rfl, nofun⟩ ⟨_, _, c', rfl, nofun⟩ e).1
    cases G.tidy.calls _ _ _ _ _ c c' rfl (congrArg some this.symm)
  · obtain ⟨e₀, k⟩ := path_eq G.tidy s s' ⟨_, _, c, rfl, nofun⟩ ⟨_, _, c', rfl, nofun⟩ e
    obtain ⟨rfl, rfl, q⟩ := pick_due G p p' d d' (Hash.audit.inj (G.tidy.calls _ _ _ _ _ c c' rfl (congrArg some e₀.symm)))
    obtain rfl : g = g' := Option.some.inj (c.symm.trans c')
    exact ⟨k rfl, (q g).after (path_after s)⟩
omit p' in
/-- Two choices that agree on the batches of a view give it the same values. -/
theorem pick_alike (h : Sourced (picked m σ) T u) (q : Agrees σ σ' u) (D) :
    Alike u (guess μ m st.values σ D) (guess μ m st.values σ' D) := by
  refine alike_of G p h (fun x k => ?_) fun _ _ => rfl
  have e : source m σ D x.1 = source m σ' D x.1 := by
    rcases k with k | ⟨i, l, x', k, e⟩
    · simp only [source, if_neg k]
    · simp only [source, ← e, q i l x' k]
  simp only [merge, e, and_self]
end Picks
end ExactSeeds.Robust.Proof.Setup.Luck
