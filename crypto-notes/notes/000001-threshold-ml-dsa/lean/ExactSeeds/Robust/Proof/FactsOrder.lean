import ExactSeeds.Robust.Proof.FactsAudit
import ExactSeeds.Robust.Proof.FactsOwner
/-! What the order of acts gives. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
variable {X : Setup} {u u' v : X.G.Sight} {a a' : ℕ} {z : X.G.Spot} {x x' : X.G.Test} {r : Request X.Γ} {T : X.Tb} {p : X.Pub}
  {pend : X.Pend} {j : X.G.H}

theorem few (X : Setup) : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
/-- Two sets of honest parties that reach `2f + 1` with the corrupt ones meet. -/
theorem meet {A B : Finset X.G.H} (a : Disjoint A X.C) (b : Disjoint B X.C) (a' : 2 * X.Γ.f + 1 ≤ #A + #X.C)
    (b' : 2 * X.Γ.f + 1 ≤ #B + #X.C) : ∃ j, j ∈ A ∧ j ∈ B := by
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_of_disjoint (disjoint_union_left.2 ⟨a, b⟩)
  have h₃ : #(A ∪ B ∪ X.C) ≤ X.Γ.N := (card_le_univ _).trans (Fintype.card_fin _).le
  have h₄ := X.few
  have h₅ := X.fits.profile.holders
  obtain ⟨j, k⟩ := card_pos.1 (show 0 < #(A ∩ B) by omega)
  exact ⟨j, mem_inter.1 k⟩
theorem honest (h : Fit u) : ∃ j, j ∈ u.O \ X.C :=
  let ⟨j, a, b⟩ := exists_honest X.few (P := u.O) (by unfold Fit at h; omega); ⟨j, mem_sdiff.2 ⟨a, b⟩⟩
/-- Two large online sets share an honest member. -/
theorem Fit.meet (h : Fit u) (h' : Fit u') : ∃ j, j ∈ u.O \ X.C ∧ j ∈ u'.O \ X.C :=
  Setup.meet sdiff_disjoint sdiff_disjoint (h.trans card_le_card_sdiff_add_card) (h'.trans card_le_card_sdiff_add_card)
/-- What holds of a view on which a party has sent. -/
theorem Order.of_said (o : Order p pend) (h : p.Leads u) (s : p.said u.g j) :
    j ∈ u.O \ X.C ∧ Fit u ∧ Entered p.st j u ∧ u.step X.t ≠ .stop ∧ p.Came j u := by
  obtain ⟨u', l, e, k⟩ := o.said _ _ s
  rwa [Leads.unique o.tidy h l e.symm]
/-- A party that has sent on a view has sent on all views before it. -/
theorem Order.said_back (o : Order p pend) (h : p.said v.g j) (l : p.Leads u) (s : ReflTransGen (X.Before p.m p.T) u v) : p.said u.g j := by
  have lead {w} (s : ReflTransGen (X.Before p.m p.T) u w) : p.Leads w := by
    induction s with
    | refl => exact l
    | tail _ s ih => exact Leads.onward ih s
  induction s with
  | refl => exact h
  | tail q s ih => exact ih ((o.of_said (lead (q.tail s)) h).2.2.2.2 _ (lead q) s).1
theorem Order.said_before (o : Order p pend) (h : p.said v.g j) (l : p.Leads u) (_ : p.Leads v) (s : ReflTransGen (X.Before p.m p.T) u v)
    (_ : ∀ w, ReflTransGen (X.Before p.m p.T) u w → ReflTransGen (X.Before p.m p.T) w v → p.Leads w) : p.said u.g j := o.said_back h l s
theorem Order.said_path (o : Order p pend) (h : p.said v.g j) (l : p.Leads u) (s : ReflTransGen (X.Steps p.T) u v) : p.said u.g j :=
  o.said_back h l (ReflTransGen.mono (fun _ _ => Or.inl) u v s)
/-- All views before a view on which all have sent are such views too, also across the start of an audit. -/
theorem Order.whole_back (o : Order p pend) (h : p.Whole v) (l : p.Leads u) (s : ReflTransGen (X.Steps p.T) u v) : p.Whole u :=
  ⟨l, by unfold Fit; exact path_O s ▸ h.2.1, fun j k => o.said_path (h.2.2 j (path_O s ▸ k)) l s⟩
theorem Order.whole_before (o : Order p pend) (h : p.Whole v) (l : p.Leads u) (s : X.Before p.m p.T u v) : p.Whole u :=
  ⟨l, by unfold Fit; exact s.O ▸ h.2.1, fun j k => o.said_back (h.2.2 j (s.O ▸ k)) l (.single s)⟩
theorem Entered.run {st : X.St} (h : Entered st j u) (q : u.key = .inl r) : HasSent st j r u.view := by
  unfold Entered at h; rwa [q] at h
theorem Entered.audit {st : X.St} {l} (h : Entered st j u) (q : u.key = .inr l) : l ∈ (st.party j).audits := by
  unfold Entered at h; rwa [q] at h
theorem Order.sent (o : Order p pend) (h : p.Whole u) (q : u.key = .inl r) : Sent X.C p.st r u.view :=
  fun j a b => (o.of_said h.1 (h.2.2 j (mem_sdiff.2 ⟨key_O q ▸ a, b⟩))).2.2.1.run q
theorem Pub.Whole.heard (h : p.Whole u) : p.heard u = u.O \ X.C := filter_true_of_mem h.2.2
theorem Pub.Whole.done (h : p.Whole u) (q : u.Holds X.t a z) : p.Done u a z :=
  ⟨h.1, q, (honest h.2.1).imp h.2.2, h.heard ▸ (need_bounds h.2.1 (Leads.grown h.1) q).2.1⟩
/-- Two lists with one name are one list, if no name stands twice in all lists. -/
theorem list_once {α β : Type} {f : α → β} {L : List (List α)} (n : (L.flatten.map f).Nodup) {l l' : List α} (h : l ∈ L) (h' : l' ∈ L)
    {w w'} (k : w ∈ l) (k' : w' ∈ l') (e : f w = f w') : l = l' := by
  induction L with
  | nil => cases h
  | cons t L ih =>
    rw [List.flatten_cons, List.map_append, List.nodup_append] at n
    rcases List.mem_cons.1 h with rfl | b <;> rcases List.mem_cons.1 h' with rfl | b'
    · rfl
    · exact (n.2.2 _ (List.mem_map_of_mem k) _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨_, b', k'⟩)) e).elim
    · exact (n.2.2 _ (List.mem_map_of_mem k') _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨_, b, k⟩)) e.symm).elim
    · exact ih n.2.1 b b'
/-- Two views of one kind on which one honest party has sent, and which name one attempt, belong to one task and lie on one path. -/
theorem Order.shared (o : Order p pend) (h : p.Leads u) (h' : p.Leads u') (s : p.said u.g j) (s' : p.said u'.g j) (k : u.au = u'.au)
    (l : a < u.count) (l' : a' < u'.count) (e : (u.seen a).name = (u'.seen a').name) :
    a = a' ∧ (ReflTransGen (X.Steps p.T) u u' ∨ ReflTransGen (X.Steps p.T) u' u) := by
  have n := (o.of_said h s).2.2.1
  have n' := (o.of_said h' s').2.2.1
  have key : u.key = u'.key := by
    rcases q : u.key with r | t <;> rcases q' : u'.key with r' | t'
    · exact congrArg _ ((o.reach.runs j).one (n.run q).has (n'.run q').has (List.mem_of_getElem? ((Leads.grown h).name q (key_count q ▸ l)))
        (e ▸ List.mem_of_getElem? ((Leads.grown h').name q' (key_count q' ▸ l'))))
    · simp [key_au q, (key_list q').2.1] at k
    · simp [key_au q', (key_list q).2.1] at k
    · rw [(key_list q).2.2] at l
      rw [(key_list q').2.2] at l'
      refine congrArg _ (list_once (o.reach.audits j).once (n.audit q) (n'.audit q') (List.getElem_mem l) (List.getElem_mem l') ?_)
      rw [← (Leads.grown h).listed q _ (List.getElem?_eq_getElem l), e, (Leads.grown h').listed q' _ (List.getElem?_eq_getElem l')]
  have w := o.line j u u' h h' s s' key
  refine ⟨?_, w⟩
  rcases w with w | w
  · exact (Leads.grown h).name_inj l (path_count w ▸ l') (e.trans (after_names (path_after w) a').1)
  · exact (Leads.grown h').name_inj (path_count w ▸ l) l' ((after_names (path_after w) a).1.symm.trans e)
/-- All that completes with all online parties on an attempt lies on one path. -/
theorem Order.chain (o : Order p pend) (h : p.Whole u) (h' : p.Whole u') (k : u.au = u'.au) (l : a < u.count) (l' : a' < u'.count)
    (e : (u.seen a).name = (u'.seen a').name) : a = a' ∧ (ReflTransGen (X.Steps p.T) u u' ∨ ReflTransGen (X.Steps p.T) u' u) :=
  let ⟨j, b, b'⟩ := h.2.1.meet h'.2.1; o.shared h.1 h'.1 (h.2.2 j b) (h'.2.2 j b') k l l' e
/-- After a commit or a reveal, one view goes on. -/
theorem Steps.forced (h : X.Grown u) (q : u.check X.t ≠ none ∨ u.Reveals X.t) (s : X.Steps T u v) (s' : X.Steps T u u')
    (n : v.step X.t ≠ .stop) (n' : u'.step X.t ≠ .stop) : v = u' := by
  obtain ⟨e, y, k, c, rfl⟩ := s
  obtain ⟨e', y', k', c', rfl⟩ := s'
  obtain rfl := Setup.forced h q k n
  obtain rfl := Setup.forced h q k' n'
  obtain rfl : y = y' := Option.some.inj (c.symm.trans c')
  rfl
theorem long_step {w} (h : u.Holds X.t a (.plain .long w)) : (∃ a g, u.step X.t = .low a g) ∨ (∃ a g D, u.step X.t = .band a g D) ∨
    ∃ a, u.step X.t = .release a := by
  cases w
  exacts [.inl ⟨a, h⟩, .inr (.inl (let ⟨g, D, k, _⟩ := h; ⟨a, g, D, k⟩)), .inr (.inr ⟨a, h⟩)]
/-- A party sends Low, Band or Release only after a reveal of all honest online parties. -/
theorem came_check (h : p.Leads v) (c : p.Came j v) (n : v.au = false) (q : (∃ a g, v.step X.t = .low a g) ∨
    (∃ a g D, v.step X.t = .band a g D) ∨ ∃ a, v.step X.t = .release a) :
    ∃ u, p.Whole u ∧ X.Steps p.T u v ∧ u.Reveals X.t ∧ p.tally.tight u.prev := by
  rcases (Leads.inRun h n).cases with ⟨r, l, d, k, -, rfl⟩ | ⟨u, e, y, l, k, t, rfl⟩
  · simp [(k.opening d).step.2] at q
  · have s : X.Steps p.T u _ := ⟨e, y, k, t, rfl⟩
    have k := after_check l.grown s.follows q
    exact ⟨u, ((c u l.leads (.inl s)).2 k).1, s, k, ((c u l.leads (.inl s)).2 k).2⟩
/-- Views that hold one place are of one kind. -/
theorem holds_au (h : X.Grown u) (h' : X.Grown u') (q : u.Holds X.t a z) (q' : u'.Holds X.t a' z) : u.au = u'.au := by
  rcases z with ⟨c, w⟩ | _ | _
  · rw [Bool.eq_false_iff.2 fun k => ((h.holds_lt q).2.2.2 k).2.2 c w rfl, Bool.eq_false_iff.2 fun k => ((h'.holds_lt q').2.2.2 k).2.2 c w rfl]
  all_goals exact q.1.symm.trans q'.1
/-- A place completes on one view only, and so does a tally on one position of blinds. -/
theorem Order.done_once (o : Order p pend) (h : p.Done u a z) (h' : p.Done u' a' z) (e : (u.seen a).name = (u'.seen a').name) :
    u = u' ∧ a = a' := by
  have g := Leads.grown h.1
  have g' := Leads.grown h'.1
  have l := (g.holds_lt h.2.1).1
  have l' := (g'.holds_lt h'.2.1).1
  have au := holds_au g g' h.2.1 h'.2.1
  have far {u u' : X.G.Sight} (h : p.Done u a z) (h' : p.Done u' a z) (s : ReflTransGen (X.Steps p.T) u u') : u = u' :=
    (reflTransGen_iff_eq_or_transGen.1 s).elim Eq.symm fun s => (once (Leads.grown h.1) (trans_follows s) h.2.1 h'.2.1).elim
  obtain ⟨j, s⟩ := h.2.2.1
  obtain ⟨j', s'⟩ := h'.2.2.1
  obtain ⟨-, f, -, ns, c⟩ := o.of_said h.1 s
  obtain ⟨-, f', -, ns', c'⟩ := o.of_said h'.1 s'
  by_cases w : ∀ w, z ≠ .plain .long w
  · have big {u a} (h : p.Done u a z) (f : Fit u) : 2 * X.Γ.f + 1 ≤ #(p.heard u) + #X.C :=
      ((need_bounds f (Leads.grown h.1) h.2.1).2.2 w).trans (Nat.add_le_add h.2.2.2 (card_le_card inter_subset_left))
    have apart (u) : Disjoint (p.heard u) X.C := sdiff_disjoint.mono_left (filter_subset _ _)
    obtain ⟨i, t, t'⟩ := meet (apart u) (apart u') (big h f) (big h' f')
    obtain ⟨rfl, s | s⟩ := o.shared h.1 h'.1 (mem_filter.1 t).2 (mem_filter.1 t').2 au l l' e
    exacts [⟨far h h' s, rfl⟩, ⟨(far h' h s).symm, rfl⟩]
  obtain ⟨x, rfl⟩ : ∃ x, z = .plain .long x := by simpa using w
  have run : u.au = false := Bool.eq_false_iff.2 fun k => ((g.holds_lt h.2.1).2.2.2 k).2.2 _ x rfl
  obtain ⟨w, hw, k, q, -⟩ := came_check h.1 c run (long_step h.2.1)
  obtain ⟨w', hw', k', q', -⟩ := came_check h'.1 c' (au ▸ run) (long_step h'.2.1)
  have onward {u u' w w' : X.G.Sight} (hw : p.Whole w) (k : X.Steps p.T w u) (k' : X.Steps p.T w' u') (q : w.Reveals X.t)
      (ns : u.step X.t ≠ .stop) (ns' : u'.step X.t ≠ .stop) (s : ReflTransGen (X.Steps p.T) w w') :
      ReflTransGen (X.Steps p.T) u u' := by
    rcases s.cases_head with rfl | ⟨x, k₁, s⟩
    · rw [k.forced (Leads.grown hw.1) (.inr q) k' ns ns']
    · have nx : x.step X.t ≠ .stop := by
        rcases s.cases_head with rfl | ⟨_, k₂, -⟩
        exacts [k'.goes.1, k₂.goes.1]
      rw [k.forced (Leads.grown hw.1) (.inr q) k₁ ns nx]
      exact s.tail k'
  obtain ⟨rfl, s | s⟩ := o.chain hw hw' (by rw [← path_au (.single k), ← path_au (.single k'), au]) (path_count (.single k) ▸ l)
    (path_count (.single k') ▸ l') (by rw [← (after_names (.single k.follows) a).1, ← (after_names (.single k'.follows) a').1, e])
  exacts [⟨far h h' (onward hw k k' q ns ns' s), rfl⟩, ⟨(far h' h (onward hw' k' k q' ns' ns s)).symm, rfl⟩]
/-- The first attempt of the test of a commit is an attempt of the view. -/
theorem check_lead (h : X.Grown u) (q : u.check X.t = some x) : ∃ a < u.count, x.seen 0 = u.seen a := by
  obtain ⟨-, k, a, l, rfl, n, -⟩ := h.check q
  refine ⟨a, l, ?_⟩
  rcases e : u.key with r | t
  · obtain ⟨_, e⟩ := key_task e
    simp only [Sight.test, e]
  · obtain rfl := (n (key_list e).2.1).1
    simp only [Sight.test, (key_list e).1]; rfl
theorem Order.tally_once (o : Order p pend) (h : p.Whole u) (h' : p.Whole u') (q : u.check X.t = some x) (q' : u'.check X.t = some x')
    (e : (u.frame x).blind = (u'.frame x').blind) : u = u' := by
  obtain ⟨e₁, e₂⟩ : (x.seen 0).tag = (x'.seen 0).tag ∧ x.use = x'.use := Prod.mk.inj e
  obtain ⟨a, l, k⟩ := check_lead (Leads.grown h.1) q
  obtain ⟨a', l', k'⟩ := check_lead (Leads.grown h'.1) q'
  have n := tag_inj o.tidy h.1 h'.1 l l' (k ▸ k' ▸ e₁)
  have au : u.au = u'.au := Bool.eq_iff_iff.2 (by rw [← use_audit q, ← use_audit q', e₂])
  have n' : (x.seen 0).name = (x'.seen 0).name := by rw [k, k', n]
  obtain ⟨-, s | s⟩ := o.chain h h' au l l' n
  exacts [check_once (Leads.grown h.1) (path_after s) q q' ⟨n', e₂⟩,
    (check_once (Leads.grown h'.1) (path_after s) q' q ⟨n'.symm, e₂.symm⟩).symm]
/-- The attempt still owns its kept part while an honest party is about to send Shift or Mark on it. -/
theorem Order.owner (o : Order p pend) {i n} (e : pend = some (i, n, v)) (k : v.key = .inl r)
    (s : ∃ side, v.step X.t = .shift side ∨ v.step X.t = .mark side) (q : v.Active a) : ∃ y, p.st.owner y = some (r.name a) := by
  obtain ⟨hi, -, -, l, -, -, -, -, -, hx⟩ := o.pend i n v e
  obtain ⟨live, hx, lv⟩ := hx r k
  obtain rfl : live = true := lv.2 (by obtain ⟨_, s | s⟩ := s <;> simp [Sight.Goes, s])
  replace q := (active_key k).1 q
  rw [(Leads.grown l).step k] at s
  refine live_owner X.fits.profile X.few o.reach (mem_sdiff.1 hi).2 hx q.1 ?_
  obtain ⟨_ | _, s | s⟩ := s
  · obtain ⟨w, k⟩ := step_shift_false.1 s
    exact .inl (by simp [k])
  · obtain ⟨w, x, k⟩ := step_mark_false.1 s
    exact .inl (by simp [k])
  · obtain ⟨w, x, φ, k, -⟩ := step_shift_true.1 s
    exact .inr ⟨w, x, φ, by simp [k], q.2 φ (by simp [k])⟩
  · obtain ⟨w, x, φ, x', k, -⟩ := step_mark_true.1 s
    exact .inr ⟨w, x, φ, by simp [k], q.2 φ (by simp [k])⟩
/-- The run of the party to which an attempt of an entered view belongs. -/
theorem Order.source (o : Order p pend) (h : p.Leads u) (s : Entered p.st j u) (l : a < u.count) : ∃ r, Has p.st j r ∧
    (u.seen a).name ∈ r.attempts ∧ (u.key.elim (·.gates) fun l => (l[a]?.map (·.req.gates)).getD []) = r.gates := by
  rcases e : u.key with r | t
  · exact ⟨r, (s.run e).has, List.mem_of_getElem? ((Leads.grown h).name e (key_count e ▸ l)), rfl⟩
  · rw [(key_list e).2.2] at l
    have := (o.reach.audits j).audits t (s.audit e) _ (List.getElem_mem l)
    exact ⟨_, this.1.has, (Leads.grown h).listed e _ (List.getElem?_eq_getElem l) ▸ this.name, by simp [l]⟩
/-- The parts that a view names are those of the values, and all that it reads comes from batches that have passed. -/
theorem Order.parts (o : Order p pend) (f : Filled p.st) (h : p.Leads u) (s : Entered p.st j u) (l : a < u.count) :
    p.st.values.parts (u.seen a).name = ((u.seen a).kept, (u.seen a).fresh) ∧
      ∀ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: u.key.elim (·.gates) fun l => (l[a]?.map (·.req.gates)).getD [],
        p.m.passed x.1 := by
  obtain ⟨q, hq, mem, gates⟩ := o.source h s l
  have S := (o.reach.runs j).has hq
  obtain ⟨-, -, -, k⟩ := Leads.seen h l
  obtain ⟨ps, ⟨r, hr, lr⟩, d⟩ := S.attempt _ mem
  have k' : ((u.seen a).kept, (u.seen a).fresh) = r.attempts.getD (u.seen a).name.2 default := by
    rw [k, o.reqs, List.getElem?_map]
    rw [reqOf] at hr
    rw [hr, Option.bind_some, List.getD_eq_getElem?_getD]
  obtain ⟨pk, pf⟩ := part_of hr lr
  rw [← k'] at pk pf
  refine ⟨(f.parts _ r (o.reach.batches.passed ps) hr).trans k'.symm, fun x hx => (o.passed _).2 ?_⟩
  simp only [List.mem_cons, gates] at hx
  rcases hx with rfl | rfl | rfl | hx
  exacts [ps, ((o.reach.items j).part d ps pk).2, ((o.reach.items j).part d ps pf).2, (S.gate x hx).2.1]
end ExactSeeds.Robust.Proof.Setup
