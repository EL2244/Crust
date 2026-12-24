import ExactSeeds.SlotRuns.Proof.FactsPaths
import ExactSeeds.SlotRuns.Proof.FactsOwner
/-! What the order of acts gives. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

variable {m m' : X.Mem} {T T' : X.Tb} {V : X.Vals} {p : X.Pub} {pend : X.Pend} {j : X.G.H}
  {pl pl' : X.G.Plan}
theorem corrupt_le (X : Setup) : #X.C ≤ X.Γ.f := (card_le_card X.fits.corrupt).trans X.G.plus.2.le
/-- A set of the size of an online set has an honest member. -/
theorem honest {O : Finset X.G.H} (h : #O = X.Γ.T) : ∃ j, j ∈ O \ X.C :=
  let ⟨j, a, b⟩ := ExactSeeds.Proof.exists_honest X.corrupt_le (P := O) (by have := X.fits.profile.online; omega); ⟨j, mem_sdiff.2 ⟨a, b⟩⟩
/-- What holds of a view on which a party has sent. -/
theorem Order.of_said (o : Order p pend) (h : p.Leads u) (s : p.said u.g j) :
    j ∉ X.C ∧ HasSent X.Γ p.st j u.req u.view ∧ u.step X.t ≠ .stop ∧ p.Came j u := by
  obtain ⟨u', l, e, k⟩ := o.said _ _ s
  rwa [h.unique o.tidy l e.symm]
theorem _root_.ExactSeeds.Proof.HasSent.hasRun {st : X.St} {r w} (h : HasSent X.Γ st j r w) : Has st j r :=
  let ⟨x, a, b, _⟩ := h; ⟨x, a, b⟩
theorem Order.has_fit (o : Order p pend) {r} (h : Has p.st j r) : Fit r ∧ j ∈ r.O :=
  let S := (o.reach.runs j).has h; ⟨⟨S.card, S.sub, S.approvers⟩, S.mem⟩
theorem Order.fit (o : Order p pend) (h : p.Leads u) (s : p.said u.g j) : Fit u.req ∧ j ∈ u.req.O \ X.C :=
  let k := o.of_said h s; let f := o.has_fit k.2.1.hasRun; ⟨f.1, mem_sdiff.2 ⟨f.2, k.1⟩⟩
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
theorem Pub.Done.all (h : p.Done u a z) (n : ¬ z.Packed) : ∀ j ∈ u.senders X.t a z \ X.C, p.said u.g j := (if_neg n).mp h.2.2.2
theorem Pub.Done.many (h : p.Done u a z) (n : z.Packed) : #(u.req.O \ X.C) < #(p.heard u) + X.G.kappa := (if_pos n).mp h.2.2.2
/-- A place stays complete where more parties have sent. -/
theorem Pub.Done.mono {p' : X.Pub} (h : p.Done u a z) (l : p'.Leads u) (s : ∀ j, p.said u.g j → p'.said u.g j) : p'.Done u a z := by
  refine ⟨l, h.2.1, h.2.2.1.imp s, ?_⟩
  split_ifs with n
  · exact (h.many n).trans_le (Nat.add_le_add_right (card_le_card (monotone_filter_right _ fun j _ => s j)) _)
  · exact fun j k => s j (h.all n j k)
/-- A place at which all online parties send under pads has completed only if all honest ones have sent. -/
theorem Order.done_whole (o : Order p pend) (h : p.Done u a z) (n : ¬ z.Packed)
    (w : X.Masked z ∨ ∃ s, z = .plain .short (.shift s) ∨ z = .plain .two (.mark s)) : p.Whole u :=
  let ⟨_, s⟩ := h.2.2.1; ⟨h.1, (o.fit h.1 s).1.1, fun j k => h.all n j (senders_all h.2.1 w ▸ k)⟩
/-- Two completions of a packed place on one attempt share an honest sender, so they lie on one path. -/
theorem Order.packed_chain (o : Order p pend) (h : p.Done u a z) (h' : p.Done u' a' z) (n : z.Packed)
    (e : (u.seen a).name = (u'.seen a').name) :
    a = a' ∧ (ReflTransGen (X.Steps p.T) u u' ∨ ReflTransGen (X.Steps p.T) u' u) := by
  have l := ((Leads.grown h.1).holds_lt h.2.1).1
  have q := (Leads.grown h.1).name l
  have q' := (Leads.grown h'.1).name ((Leads.grown h'.1).holds_lt h'.2.1).1
  have x := List.mem_of_getElem? q
  have x' := List.mem_of_getElem? (e ▸ q')
  obtain ⟨i, s⟩ := h.2.2.1
  obtain ⟨i', s'⟩ := h'.2.2.1
  have S := (o.reach.runs i).has (o.of_said h.1 s).2.1.hasRun
  have S' := (o.reach.runs i').has (o.of_said h'.1 s').2.1.hasRun
  have sp := spare_of n
  have same : u'.req.O = u.req.O := by
    obtain ⟨P, sub, fr⟩ := S.source
    obtain ⟨P', sub', fr'⟩ := S'.source
    obtain ⟨b, hb, rfl, -⟩ := ExactSeeds.Proof.from_iff.1 (fr _ (List.mem_append_left _ x))
    obtain ⟨b', hb', rfl, -⟩ := ExactSeeds.Proof.from_iff.1 (fr' _ (List.mem_append_left _ x'))
    rw [hb] at hb'; cases hb'
    obtain ⟨b', hb', c, -⟩ := o.reach.batches.going (o.reach.batches.passed (S.attempt _ x).1)
    rw [hb] at hb'; cases hb'
    rw [eq_of_subset_of_card_le sub (by rw [c, S.card, sp.all]), eq_of_subset_of_card_le sub' (by rw [c, S'.card, sp.all])]
  have big := h.many n
  have big' := h'.many n
  have sub : p.heard u ∪ p.heard u' ⊆ u.req.O \ X.C := union_subset (filter_subset _ _) (same ▸ filter_subset _ _)
  have : 0 < #(p.heard u ∩ p.heard u') := by
    have := card_union_add_card_inter (p.heard u) (p.heard u')
    have := card_le_card sub
    have := le_card_sdiff X.C u.req.O
    have := X.corrupt_le
    have := S.card
    have := sp.all
    have := sp.room
    have := sp.few
    rw [same] at big'
    omega
  obtain ⟨j, hj⟩ := card_pos.1 this
  have t := (mem_filter.1 (mem_inter.1 hj).1).2
  have t' := (mem_filter.1 (mem_inter.1 hj).2).2
  have r := (o.reach.runs j).one (o.of_said h.1 t).2.1.hasRun (o.of_said h'.1 t').2.1.hasRun x x'
  exact ⟨(List.getElem?_inj l S.nodup).1 (by rw [q, e, r, q']), o.line j u u' h.1 h'.1 t t' r⟩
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
  by_cases pk : z.Packed
  · obtain ⟨rfl, s | s⟩ := o.packed_chain h h' pk e
    exacts [⟨far h h' s, rfl⟩, ⟨(far h' h s).symm, rfl⟩]
  by_cases w : X.Masked z ∨ ∃ s, z = .plain .short (.shift s) ∨ z = .plain .two (.mark s)
  · obtain ⟨rfl, s | s⟩ := o.chain (o.done_whole h pk w) (o.done_whole h' pk w) l l' e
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
end ExactSeeds.SlotRuns.Proof.Setup
