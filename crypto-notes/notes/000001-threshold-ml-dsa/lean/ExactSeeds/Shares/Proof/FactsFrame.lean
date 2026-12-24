import ExactSeeds.Shares.Proof.Facts
/-! How paths, completed places and the order of acts stay as the table and the public memory grow. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (hintOf HasSent Has Keeps Going Passed Reach Extends)
variable {X : Setup} {u u' v w : X.G.Sight} {a : ℕ} {x : X.G.Spot} {m m' m'' : X.Mem} {T T' T'' : X.Tb} {p p' : X.Pub} {pend : X.Pend}
  {i j : X.G.H} {z : X.G.Hash} {y : z.Ans} {g : X.G.Dg}

/-! ## The table and the memory grow -/

/-- The table, the digests and the requests have grown, and the new state is tidy. -/
structure Later (m : X.Mem) (T : X.Tb) (m' : X.Mem) (T' : X.Tb) : Prop where
  table : ∀ z y, T z = some y → T' z = some y
  digest : ∀ b g, m.digest b = some g → m'.digest b = some g
  reqs : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?
  tidy : X.Tidy m' T'
namespace Later
theorem refl (t : X.Tidy m T) : Later m T m T := ⟨fun _ _ => id, fun _ _ => id, fun _ _ => rfl, t⟩
theorem going (l : Later m T m' T') {b} (h : m.digest b ≠ none) : m'.digest b ≠ none := by
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 h
  simp [l.digest _ _ hg]
theorem trans (l : Later m T m' T') (l' : Later m' T' m'' T'') : Later m T m'' T'' :=
  ⟨fun _ _ h => l'.table _ _ (l.table _ _ h), fun _ _ h => l'.digest _ _ (l.digest _ _ h),
    fun b h => (l'.reqs b (l.going h)).trans (l.reqs b h), l'.tidy⟩
/-- A step that keeps digests and requests and adds no offer. -/
theorem same (t : X.Tidy m T) (d : m'.digest = m.digest) (r : m'.reqs = m.reqs) (o : ∀ g y, m'.offers g = some y → m.offers g = some y) :
    Later m T m' T :=
  ⟨fun _ _ => id, fun _ _ h => d ▸ h, fun _ _ => r ▸ rfl, t.calls, d ▸ t.batches, fun b g y h k => t.offers b g y (d ▸ h) (o g y k)⟩
theorem put (t : X.Tidy m T) (i n x) : Later m T (m.put i n x) T := same t rfl rfl fun _ _ => id
theorem name (t : X.Tidy m T) (b x) : Later m T (m.name b x) T := same t rfl rfl fun _ _ => id
theorem join (t : X.Tidy m T) (b : ℕ) : Later m T { m with offers := fun g => (m.offers g).filter (·.b ≠ b) } T :=
  same t rfl rfl fun _ _ h => (Option.filter_eq_some_iff.1 h).1
/-- One more request for a batch. -/
theorem request (t : X.Tidy m T) (h : ∀ b, m.digest b ≠ none → b < m.reqs.length) (r) : Later m T { m with reqs := m.reqs ++ [r] } T :=
  ⟨fun _ _ => id, fun _ _ => id, fun b k => List.getElem?_append_left (h b k), t.calls, t.batches, t.offers⟩
/-- An offer under a digest of no batch. -/
theorem offer (t : X.Tidy m T) (c : ¬ X.ClashDraw m T g) (o) : Later m T (m.offer g o) T :=
  ⟨fun _ _ => id, fun _ _ => id, fun _ _ => rfl, t.calls, t.batches, fun b g' o' h k => by
    have e : g' ≠ g := fun e => c (.inl ⟨b, e ▸ h⟩)
    exact t.offers b g' o' h (by simpa [Mem.offer, e] using k)⟩
/-- A batch goes on under an offer. -/
theorem go (t : X.Tidy m T) {o} (h : m.offers g = some o) (n : m.digest o.b = none) :
    Later m T { m with digest := update m.digest o.b (some g) } T := by
  have new b : m.digest b ≠ some g := fun k => by simp [t.offers b g o k h, k] at n
  refine ⟨fun _ _ => id, fun b g' k => ?_, fun _ _ => rfl, t.calls, fun b b' g' k k' => ?_, fun b g' o' k k' => ?_⟩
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
  · refine ⟨update_keeps o, fun _ _ => id, fun _ _ => rfl, fun z₁ z₂ y₁ y₂ h₁ h₂ e => ?_, t.batches, t.offers⟩
    rcases update_cases h₁ with ⟨-, k₁⟩ | ⟨rfl, rfl⟩ <;> rcases update_cases h₂ with ⟨-, k₂⟩ | ⟨rfl, rfl⟩
    exacts [t.calls _ _ _ _ k₁ k₂ e, (c k (.inl ⟨_, _, k₁, e⟩)).elim, (c k (.inl ⟨_, _, k₂, e.symm⟩)).elim, rfl]
  · rw [o v k, ← k, update_eq_self]; exact .refl t

/-! ## Which views are new -/

theorem leads_congr (d : m'.digest = m.digest) (r : ∀ b, m.digest b ≠ none → m'.reqs[b]? = m.reqs[b]?) :
    X.Leads m' T u ↔ X.Leads m T u :=
  ⟨fun h => h.mono (fun _ _ => id) (fun _ _ k => d ▸ k) fun b k => (r b (d ▸ k)).symm,
    fun h => h.mono (fun _ _ => id) (fun _ _ k => d ▸ k) r⟩
theorem leads_put {n x} : X.Leads (m.put i n x) T u ↔ X.Leads m T u := Iff.rfl
theorem leads_name {b x} : X.Leads (m.name b x) T u ↔ X.Leads m T u := Iff.rfl
theorem leads_offer {o} : X.Leads (m.offer g o) T u ↔ X.Leads m T u := Iff.rfl
theorem leads_request (h : ∀ b, m.digest b ≠ none → b < m.reqs.length) {r} :
    X.Leads { m with reqs := m.reqs ++ [r] } T u ↔ X.Leads m T u := leads_congr rfl fun b k => List.getElem?_append_left (h b k)
/-- A view that is new as a batch goes on names this batch. -/
theorem Leads.after_go {b} (h : X.Leads { m with digest := update m.digest b (some g) } T u) :
    X.Leads m T u ∨ ∃ x ∈ u.req.attempts ++ u.req.gates, x.1 = b := by
  refine or_iff_not_imp_right.2 fun n => ?_
  have ne (x) (k : x ∈ u.req.attempts ++ u.req.gates) : x.1 ≠ b := fun e => n ⟨x, k, e⟩
  have tag (x) (k : x ∈ u.req.attempts ++ u.req.gates) : Mem.tag { m with digest := update m.digest b (some g) } x = m.tag x := by
    simp only [Mem.tag, update_of_ne (ne x k)]
  obtain ⟨d, c, q⟩ := h.called
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := h.named
  refine ⟨u.req, d, ⟨n₁, n₂, n₃, fun x k => ⟨(n₄ x k).1, by simpa [ne x k] using (n₄ x k).2⟩, n₅⟩, ?_, ?_⟩
  · simp only [Mem.naming] at c ⊢
    rwa [List.map_congr_left fun x k => tag x (List.mem_append_left _ k),
      List.map_congr_left fun x k => tag x (List.mem_append_right _ k)] at c
  · convert q using 1
    simp only [Mem.first]
    congr 1
    funext a
    rcases k : u.req.attempts[a]? with _ | x
    · rfl
    · simp only [Option.map_some, tag x (List.mem_append_left _ (List.mem_of_getElem? k))]
/-- A digest that comes with no clash is that of no old view. -/
theorem Leads.not_fresh (h : X.Leads m T u) (c : ¬ X.ClashCall T z y) : u.g ≠ gives z y :=
  fun e => let ⟨z', y', k, e'⟩ := h.given; c (.inl ⟨z', y', k, e'.trans e⟩)
/-- No call goes on from a digest that comes with no clash. -/
theorem no_call (c : ¬ X.ClashCall T z y) (r e) : update T z (some y) (.chain r (gives z y) e) = none := by
  by_contra k
  obtain ⟨y', k⟩ := Option.ne_none_iff_exists'.1 k
  rcases update_cases k with ⟨-, k⟩ | ⟨k, -⟩
  exacts [c (.inr ⟨r, e, .inl (by simp [k])⟩), c (.inr ⟨r, e, .inr k.symm⟩)]
/-- After one call with no clash, a view is old or has the new digest. -/
theorem Leads.after_call (c : ¬ X.ClashCall T z y) (h : X.Leads m (update T z (some y)) u) : X.Leads m T u ∨ u.g = gives z y := by
  refine h.induction (P := fun u => X.Leads m T u ∨ u.g = gives z y) (fun r d n k => ?_) fun w e y' _ t k ih => ?_
  · rcases update_cases k with ⟨-, k⟩ | ⟨rfl, rfl⟩
    exacts [.inl (.start n k), .inr rfl]
  · rcases ih with ih | ih
    · rcases update_cases k with ⟨-, k⟩ | ⟨rfl, rfl⟩
      exacts [.inl (ih.step ⟨e, y', t, k, rfl⟩), .inr rfl]
    · rw [ih, no_call c] at k; cases k
/-- A view from which a call goes on is old. -/
theorem Leads.old_of_call (c : ¬ X.ClashCall T z y) (h : X.Leads m (update T z (some y)) u) {r e y'}
    (k : update T z (some y) (.chain r u.g e) = some y') : X.Leads m T u :=
  (h.after_call c).resolve_right fun e => by rw [e, no_call c] at k; cases k
/-- After a call for a name, the new view is the first view of the request with this name. -/
theorem Leads.after_name {x : X.G.Named} (c : ¬ X.ClashCall T (.name x) g) (h : X.Leads m (update T (.name x) (some g)) u) :
    X.Leads m T u ∨ ∃ r, X.Named m r ∧ m.naming r = x ∧ u = m.first r g := by
  rcases h.cases with ⟨r, d, n, k, rfl⟩ | ⟨w, e, y', l, t, k, rfl⟩
  · by_cases e : m.naming r = x
    · subst e; rw [update_self] at k; cases k; exact .inr ⟨r, n, rfl, rfl⟩
    · exact .inl (.start n (by rwa [update_of_ne (by simpa using e)] at k))
  · exact .inl ((l.old_of_call c k).step ⟨e, y', t, by rwa [update_of_ne (by simp)] at k, rfl⟩)
/-- After a call of the chain, the new view follows the old view with the digest of the call. -/
theorem Leads.after_chain {r e} {y : X.G.Dg × X.G.Coins} (c : ¬ X.ClashCall T (.chain r g e) y)
    (h : X.Leads m (update T (.chain r g e) (some y)) u) :
    X.Leads m T u ∨ ∃ w, X.Leads m T w ∧ w.round + 1 = r ∧ w.g = g ∧ X.Takes w e y ∧ u = X.next w e y := by
  rcases h.cases with ⟨r', d, n, k, rfl⟩ | ⟨w, e', y', l, t, k, rfl⟩
  · exact .inl (.start n (by rwa [update_of_ne (by simp)] at k))
  · have o := l.old_of_call c k
    by_cases q : Hash.chain (w.round + 1) w.g e' = .chain r g e
    · cases q; rw [update_self] at k; cases k; exact .inr ⟨w, o, rfl, rfl, t, rfl⟩
    · exact .inl (o.step ⟨e', y', t, by rwa [update_of_ne q] at k, rfl⟩)

/-! ## Old views in the new state -/

namespace Later
variable (l : Later m T m' T')
include l
theorem leads (h : X.Leads m T u) : X.Leads m' T' u := h.mono l.table l.digest l.reqs
theorem steps (h : X.Steps T u v) : X.Steps T' u v := h.mono l.table
theorem path (h : ReflTransGen (X.Steps T) u v) : ReflTransGen (X.Steps T') u v := path_mono h l.table
theorem named {r} (h : X.Named m r) : X.Named m' r ∧ m'.naming r = m.naming r ∧ ∀ g, m'.first r g = m.first r g :=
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
end Later

section Pub
variable (l : Later p.m p.T p'.m p'.T)
include l
/-- A view under whose digest a party has sent is old. -/
theorem Order.old (o : Order p pend) (h : p'.Leads u) (s : p.said u.g j) : p.Leads u := by
  obtain ⟨u', k, e, -⟩ := o.said _ _ s
  rwa [l.eq_old h k e.symm]
/-- A first view under whose digest a party has sent MACs is old. -/
theorem Order.old_maced (o : Order p pend) (h : p'.Leads u) (s : p.maced u.g j) : p.Leads u := by
  obtain ⟨r, k, c, -⟩ := (o.maced _ _).1 s
  have f := Leads.start (o.named j r k).1 c
  rwa [l.eq_old h f rfl]
section Up
variable (s : ∀ g j, p.said g j → p'.said g j)
include s
theorem Pub.Whole.later (h : p.Whole u) : p'.Whole u := ⟨l.leads h.1, h.2.1, fun j k => s _ _ (h.2.2 j k)⟩
theorem Pub.Done.later (h : p.Done u a x) : p'.Done u a x :=
  ⟨l.leads h.1, h.2.1, h.2.2.1.imp fun _ => s _ _, fun j k => s _ _ (h.2.2.2 j k)⟩
theorem Pub.Came.later (h : p.Came j u) (k : p.Leads u) : p'.Came j u := fun u' k' q =>
  let ⟨k', q⟩ := l.steps_old k k' q; ⟨s _ _ (h u' k' q).1, fun c => ((h u' k' q).2 c).later l s⟩
end Up
section Down
variable (o : Order p pend) (s : ∀ g j, p'.said g j → p.said g j)
include o s
theorem Pub.Whole.earlier (h : p'.Whole u) : p.Whole u :=
  let ⟨j, k⟩ := honest h.2.1; ⟨o.old l h.1 (s _ _ (h.2.2 j k)), h.2.1, fun j k => s _ _ (h.2.2 j k)⟩
theorem Pub.Done.earlier (h : p'.Done u a x) : p.Done u a x :=
  let ⟨_, k⟩ := h.2.2.1; ⟨o.old l h.1 (s _ _ k), h.2.1, h.2.2.1.imp fun _ => s _ _, fun j k => s _ _ (h.2.2.2 j k)⟩
end Down
theorem Pub.Newest.later (h : p.Newest j u) (o : Order p pend) (s : ∀ g, p'.said g j → p.said g j) : p'.Newest j u :=
  fun u' k c e => l.path (h u' (o.old l k (s _ c)) (s _ c) e)
end Pub
end ExactSeeds.Shares.Proof.Setup
