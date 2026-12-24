import ExactSeeds.Robust.Proof.Facts
/-! How paths and completed places stay as the table and the public memory grow. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u u' v w : X.G.Sight} {a : ℕ} {x : X.G.Spot} {m m' m'' : X.Mem} {T T' T'' : X.Tb} {p p' : X.Pub} {pend : X.Pend}
  {i j : X.G.H} {z : X.G.Hash} {y : z.Ans} {g : X.G.Dg} {pl : List X.G.Lay} {V : X.Vals}

/-! ## The table and the memory grow -/

/-- The calls on names and chains, the digests and the requests have grown, and the new state is tidy. -/
structure Later (m : X.Mem) (T : X.Tb) (m' : X.Mem) (T' : X.Tb) : Prop where
  table : ∀ z y, gives z y ≠ none → T z = some y → T' z = some y
  digest : ∀ b g, m.digest b = some g → m'.digest b = some g
  reqs : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?
  tidy : X.Tidy m' T'
namespace Later
theorem refl (t : X.Tidy m T) : Later m T m T := ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => rfl, t⟩
theorem going (l : Later m T m' T') {b} (h : m.digest b ≠ none) : m'.digest b ≠ none := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h
  simp [l.digest _ _ hg]
theorem trans (l : Later m T m' T') (l' : Later m' T' m'' T'') : Later m T m'' T'' :=
  ⟨fun _ _ n h => l'.table _ _ n (l.table _ _ n h), fun _ _ h => l'.digest _ _ (l.digest _ _ h),
    fun b h => (l'.reqs b (l.going h)).trans (l.reqs b h), l'.tidy⟩
/-- A step that keeps digests and requests and adds no offer. -/
theorem same (t : X.Tidy m T) (d : m'.digest = m.digest) (r : m'.reqs = m.reqs) (o : ∀ g y, m'.offers g = some y → m.offers g = some y) :
    Later m T m' T :=
  ⟨fun _ _ _ => id, fun _ _ h => d ▸ h, fun _ _ => r ▸ rfl, t.calls, d ▸ t.batches, fun b g y h k => t.offers b g y (d ▸ h) (o g y k)⟩
/-- One more request for a batch. -/
theorem request (t : X.Tidy m T) (h : ∀ b, m.digest b ≠ none → b < m.reqs.length) (r) : Later m T { m with reqs := m.reqs ++ [r] } T :=
  ⟨fun _ _ _ => id, fun _ _ => id, fun b k => List.getElem?_append_left (h b k), t.calls, t.batches, t.offers⟩
/-- An offer under a digest of no batch. -/
theorem offer (t : X.Tidy m T) (c : ¬ X.ClashDraw m T g) (o) : Later m T (m.offer g o) T :=
  ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => rfl, t.calls, t.batches, fun b g' o' h k => by
    have e : g' ≠ g := fun e => c (.inl ⟨b, e ▸ h⟩)
    exact t.offers b g' o' h (by simpa [Mem.offer, e] using k)⟩
/-- A batch goes on under an offer. -/
theorem go (t : X.Tidy m T) {o} (h : m.offers g = some o) (n : m.digest o.b = none) :
    Later m T { m with digest := update m.digest o.b (some g) } T := by
  have new b : m.digest b ≠ some g := fun k => by simp [t.offers b g o k h, k] at n
  refine ⟨fun _ _ _ => id, fun b g' k => ?_, fun _ _ => rfl, t.calls, fun b b' g' k k' => ?_, fun b g' o' k k' => ?_⟩
  · have : b ≠ o.b := fun e => by simp [← e, k] at n
    simpa [this] using k
  · by_cases e : b = o.b <;> by_cases e' : b' = o.b <;> simp only [e, e', update_self, update_of_ne, ne_eq, not_false_iff] at k k' ⊢
    · cases k; exact (new _ k').elim
    · cases k'; exact (new _ k).elim
    · exact t.batches _ _ _ k k'
  · by_cases e : b = o.b <;> simp only [e, update_self, update_of_ne, ne_eq, not_false_iff] at k ⊢
    · cases k; cases h.symm.trans k'; rfl
    · exact t.offers _ _ _ k k'
end Later
theorem update_keeps (n : ∀ v, T z = some v → y = v) (z' y') (h : T z' = some y') : update T z (some y) z' = some y' := by
  by_cases e : z' = z
  · subst e; rw [update_self, n _ h]
  · rwa [update_of_ne e]
theorem update_cases {z' y'} (h : update T z (some y) z' = some y') : (z' ≠ z ∧ T z' = some y') ∨ ∃ e : z' = z, e ▸ y' = y := by
  by_cases e : z' = z
  · subst e; rw [update_self] at h; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inl ⟨e, by rwa [update_of_ne e] at h⟩
/-- A call of the oracle, answered from the table or afresh with no clash. -/
theorem Later.call (t : X.Tidy m T) (o : ∀ v, T z = some v → y = v) (c : T z = none → ¬ X.ClashCall T z y) :
    Later m T m (update T z (some y)) := by
  rcases k : T z with _ | v
  · refine ⟨fun z' y' _ => update_keeps o z' y', fun _ _ => id, fun _ _ => rfl, fun z₁ z₂ y₁ y₂ d h₁ h₂ e₁ e₂ => ?_, t.batches, t.offers⟩
    rcases update_cases h₁ with ⟨-, k₁⟩ | ⟨rfl, rfl⟩ <;> rcases update_cases h₂ with ⟨-, k₂⟩ | ⟨rfl, rfl⟩
    exacts [t.calls _ _ _ _ d k₁ k₂ e₁ e₂, (c k ⟨d, e₂, .inl ⟨_, _, k₁, e₁⟩⟩).elim, (c k ⟨d, e₁, .inl ⟨_, _, k₂, e₂⟩⟩).elim, rfl]
  · rw [o v k, ← k, update_eq_self]; exact .refl t

/-! ## Calls that give no digest of a view -/

/-- The table has grown by calls that are on no name and no chain. -/
structure Aside (T T' : X.Tb) : Prop where
  up : ∀ z y, T z = some y → T' z = some y
  down : ∀ z y, gives z y ≠ none → T' z = some y → T z = some y
namespace Aside
theorem refl (T : X.Tb) : Aside T T := ⟨fun _ _ => id, fun _ _ _ => id⟩
theorem trans (h : Aside T T') (h' : Aside T' T'') : Aside T T'' :=
  ⟨fun _ _ k => h'.up _ _ (h.up _ _ k), fun _ _ n k => h.down _ _ n (h'.down _ _ n k)⟩
theorem call (n : gives z y = none) (o : ∀ v, T z = some v → y = v) : Aside T (update T z (some y)) :=
  ⟨update_keeps o, fun _ _ k h => (update_cases h).elim (·.2) fun ⟨e, e'⟩ => by subst e; subst e'; exact (k n).elim⟩
variable (h : Aside T T')
include h
theorem steps : X.Steps T' u v ↔ X.Steps T u v := ⟨(·.mono h.down), (·.mono fun _ _ _ => h.up _ _)⟩
theorem path : ReflTransGen (X.Steps T') u v ↔ ReflTransGen (X.Steps T) u v := ⟨path_mono h.down, path_mono fun _ _ _ => h.up _ _⟩
theorem closes {s} : X.Closes T' u s ↔ X.Closes T u s := ⟨(·.mono h.down), (·.mono fun _ _ _ => h.up _ _)⟩
theorem given (n : gives z y ≠ none) : T' z = some y ↔ T z = some y := ⟨h.down _ _ n, h.up _ _⟩
variable (d : m'.digest = m.digest) (r : m'.reqs = m.reqs)
include d r
theorem inRun : X.InRun m' T' u ↔ X.InRun m T u :=
  ⟨(·.mono h.down (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl), (·.mono (fun _ _ _ => h.up _ _) (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl)⟩
theorem due {l} : X.Due m' T' l ↔ X.Due m T l :=
  ⟨(·.mono h.down (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl), (·.mono (fun _ _ _ => h.up _ _) (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl)⟩
theorem leads : X.Leads m' T' u ↔ X.Leads m T u :=
  ⟨(·.mono h.down (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl), (·.mono (fun _ _ _ => h.up _ _) (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl)⟩
theorem before : X.Before m' T' u v ↔ X.Before m T u v :=
  ⟨(·.mono h.down (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl), (·.mono (fun _ _ _ => h.up _ _) (fun _ _ k => d ▸ k) fun _ _ => r ▸ rfl)⟩
theorem safe : X.Safe m' T' V ↔ X.Safe m T V :=
  ⟨fun k => ⟨fun u e y a b c => k.1 u e y ((h.leads d r).2 a) b (h.up _ _ c), fun z zs g a b => k.2 z zs g ((h.due d r).2 a) (h.up _ _ b)⟩,
    fun k => ⟨fun u e y a b c => k.1 u e y ((h.leads d r).1 a) b (h.down _ _ (Option.some_ne_none _) c),
      fun z zs g a b => k.2 z zs g ((h.due d r).1 a) (h.down _ _ (Option.some_ne_none _) b)⟩⟩
theorem later (t : X.Tidy m T) (o : ∀ g y, m'.offers g = some y → m.offers g = some y) : Later m T m' T' :=
  ⟨fun _ _ _ => h.up _ _, fun _ _ k => d ▸ k, fun _ _ => r ▸ rfl,
    fun z z' y y' c a b e e' => t.calls z z' y y' c (h.down _ _ (by simp [e]) a) (h.down _ _ (by simp [e']) b) e e', d ▸ t.batches,
    fun b g y k k' => t.offers b g y (d ▸ k) (o g y k')⟩
/-- A bad step stays bad if the table then grows by such calls. -/
theorem breaks {m₀ T₀ c} (k : X.Break m₀ T₀ c m T V) : X.Break m₀ T₀ c m' T' V :=
  k.imp (fun ⟨z, y, a, b, c⟩ => ⟨z, y, a, h.up _ _ b, c⟩) (Or.imp_right (mt (h.safe d r).1))
end Aside

/-! ## Which views are new -/

/-- A digest that comes with no clash is that of no old view. -/
theorem Leads.not_fresh (h : X.Leads m T u) (c : ¬ X.ClashCall T z y) : gives z y ≠ some u.g :=
  fun e => let ⟨z', y', k, e'⟩ := h.given; c ⟨_, e, .inl ⟨z', y', k, e'⟩⟩
/-- No call of a chain goes on from a digest that comes with no clash. -/
theorem no_call (c : ¬ X.ClashCall T z y) (q : gives z y = some g) (r e) : update T z (some y) (.chain r g e) = none := by
  by_contra k
  obtain ⟨y', k⟩ := Option.ne_none_iff_exists'.1 k
  rcases update_cases k with ⟨-, k⟩ | ⟨k, -⟩
  exacts [c ⟨g, q, .inr (.inl ⟨r, e, .inl (by simp [k])⟩)⟩, c ⟨g, q, .inr (.inl ⟨r, e, .inr k.symm⟩)⟩]

/-! ## Old views in the new state -/

namespace Later
variable (l : Later m T m' T')
include l
theorem leads (h : X.Leads m T u) : X.Leads m' T' u := h.mono l.table l.digest l.reqs
theorem inRun (h : X.InRun m T u) : X.InRun m' T' u := h.mono l.table l.digest l.reqs
theorem due {k} (h : X.Due m T k) : X.Due m' T' k := h.mono l.table l.digest l.reqs
theorem before (h : X.Before m T u v) : X.Before m' T' u v := h.mono l.table l.digest l.reqs
theorem closes {s} (h : X.Closes T u s) : X.Closes T' u s := h.mono l.table
theorem steps (h : X.Steps T u v) : X.Steps T' u v := h.mono l.table
theorem path (h : ReflTransGen (X.Steps T) u v) : ReflTransGen (X.Steps T') u v := path_mono l.table h
theorem named {r} (h : X.Named m r) : X.Named m' r ∧ m'.naming r pl = m.naming r pl ∧ ∀ g, m'.first r pl g = m.first r pl g :=
  ⟨h.mono l.digest l.reqs, h.naming l.digest, h.first_eq l.digest l.reqs⟩
/-- A view with the digest of an old view is this view. -/
theorem eq_old (h : X.Leads m' T' u) (h' : X.Leads m T u') (e : u.g = u'.g) : u = u' := h.unique l.tidy (l.leads h') e
/-- The view before an old view is old. -/
theorem steps_old (h : X.Leads m T v) (h' : X.Leads m' T' u) (s : X.Steps T' u v) : X.Leads m T u ∧ X.Steps T u v := by
  rcases h.back with r | ⟨w, k, s'⟩
  · exact absurd (s.round.symm.trans r) (Nat.succ_ne_zero _)
  · obtain rfl := h'.parent l.tidy (l.leads k) s (l.steps s')
    exact ⟨k, s'⟩
theorem path_old (h : X.Leads m T v) (h' : X.Leads m' T' u) (s : ReflTransGen (X.Steps T') u v) :
    X.Leads m T u ∧ ReflTransGen (X.Steps T) u v := by
  induction s with
  | refl => exact ⟨h, .refl⟩
  | tail q s ih =>
    obtain ⟨k, s⟩ := l.steps_old h (h'.path q) s
    exact ⟨(ih k).1, (ih k).2.tail s⟩
theorem before_old (h : X.Leads m T v) (h' : X.Leads m' T' u) (s : X.Before m' T' u v) : X.Leads m T u ∧ X.Before m T u v := by
  by_cases q : v.round = 0
  · rcases h.zero q with ⟨r, pl, d, -, -, rfl⟩ | ⟨z, zs, g, n, c, rfl⟩
    · exact (not_before_first s).elim
    · obtain ⟨w, k, e⟩ := s.audit l.tidy (l.due n) (l.table _ _ (Option.some_ne_none _) c)
      obtain ⟨u', a, b⟩ := n.2 w k
      obtain rfl := e.same l.tidy (l.closes b) (h'.inRun (key_au e.key)) (l.inRun a) rfl
      exact ⟨a.leads, .inr ⟨z, zs, g, n, c, rfl, w, k, b⟩⟩
  · exact (l.steps_old h h' (s.steps q)).imp_right .inl
end Later

/-! ## More parties have sent -/

theorem Pub.heard_mono (s : ∀ j, p.said u.g j → p'.said u.g j) : p.heard u ⊆ p'.heard u := monotone_filter_right _ fun j _ => s j
/-- A place stays complete where more parties have sent. -/
theorem Pub.Done.mono (h : p.Done u a x) (l : p'.Leads u) (s : ∀ j, p.said u.g j → p'.said u.g j) : p'.Done u a x :=
  ⟨l, h.2.1, h.2.2.1.imp s, h.2.2.2.trans (card_le_card (Pub.heard_mono s))⟩
theorem Pub.Whole.mono (h : p.Whole u) (l : p'.Leads u) (s : ∀ j, p.said u.g j → p'.said u.g j) : p'.Whole u :=
  ⟨l, h.2.1, fun j k => s j (h.2.2 j k)⟩
section Pub
variable (l : Later p.m p.T p'.m p'.T)
include l
/-- A view under whose digest a party has sent is old. -/
theorem Order.old (o : Order p pend) (h : p'.Leads u) (s : p.said u.g j) : p.Leads u := by
  obtain ⟨u', k, e, -⟩ := o.said _ _ s
  rwa [l.eq_old h k e.symm]
section Up
variable (s : ∀ g j, p.said g j → p'.said g j)
include s
theorem Pub.Whole.later (h : p.Whole u) : p'.Whole u := h.mono (l.leads h.1) (s _)
theorem Pub.Done.later (h : p.Done u a x) : p'.Done u a x := h.mono (l.leads h.1) (s _)
theorem Pub.Came.later (h : p.Came j u) (k : p.Leads u) (t : ∀ g, p.tally.tight g → p'.tally.tight g) : p'.Came j u := fun u' k' q =>
  let ⟨k', q⟩ := l.before_old k k' q; ⟨s _ _ (h u' k' q).1, fun c => ⟨((h u' k' q).2 c).1.later l s, t _ ((h u' k' q).2 c).2⟩⟩
end Up
section Down
variable (o : Order p pend) (s : ∀ g j, p'.said g j → p.said g j)
include o s
theorem Pub.Whole.earlier (h : p'.Whole u) : p.Whole u := let ⟨j, k⟩ := honest h.2.1; h.mono (o.old l h.1 (s _ _ (h.2.2 j k))) (s _)
theorem Pub.Done.earlier (h : p'.Done u a x) : p.Done u a x := let ⟨_, k⟩ := h.2.2.1; h.mono (o.old l h.1 (s _ _ k)) (s _)
end Down
theorem Pub.Newest.later (h : p.Newest j u) (o : Order p pend) (s : ∀ g, p'.said g j → p.said g j) : p'.Newest j u :=
  fun u' k c e => l.path (h u' (o.old l k (s _ c)) (s _ c) e)
end Pub
end ExactSeeds.Robust.Proof.Setup
