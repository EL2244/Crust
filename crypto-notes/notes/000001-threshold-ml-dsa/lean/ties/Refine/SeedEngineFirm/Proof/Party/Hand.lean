import Refine.SeedEngineFirm.Proof.Party.Works
import Refine.SeedEngine.Proof.Run.Prepare
/-! # Firm parties: the steps before a message -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open seed_engine.program.firm (Test Tallied Last)
variable {r : run.Run} {x : Member} {s : run.firm.State} {P : Plan}

/-- A loop that follows a fold which may halt. -/
theorem halts_loop {α σ τ : Type} (l : List α) (f : τ → α → Halts τ) (Rel : σ → τ → Prop) (body : Span × σ → Result (ControlFlow (Span × σ) σ))
    (n : Usize) (u : σ) {a b : τ} (hn : n.val = l.length) (h0 : Rel u a) (e : l.foldlM f a = .ok b)
    (hs : ∀ (i : Usize) it it' u a a' (hi : i.val < l.length), nextOf it = ok (some i, it') → Rel u a → f a l[i.val] = .ok a' →
      body (it, u) ⦃ o => ∃ u', o = .cont (it', u') ∧ Rel u' a' ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) ⦃ o => o = .done u ⦄) : loop body (⟨0#usize, n⟩, u) ⦃ o => Rel o b ⦄ := by
  refine index_loop body (fun k u => ∃ c, Rel u c ∧ (l.drop k).foldlM f c = .ok b) _ _ _ u (by simp) ⟨a, h0, e⟩ ?_ ?_
  · rintro i it it' u hi nx ⟨c, hc, g⟩
    rw [List.drop_eq_getElem_cons (hn ▸ hi), List.foldlM_cons] at g
    obtain ⟨c', g1, g⟩ := halts_bind.1 g
    exact spec_mono (hs i it it' u c c' (hn ▸ hi) nx hc g1) fun _ ⟨u', q, h⟩ => ⟨u', q, c', h, g⟩
  · rintro it it' u nx ⟨c, hc, g⟩
    rw [hn, List.drop_length, List.foldlM_nil, halts_pure] at g
    exact spec_mono (hd it it' u nx) fun _ q => ⟨u, q, g ▸ hc⟩

theorem _root_.Refine.SeedEngineFirm.Acts.core (F : FirmOk x.plan) (R : Acts r x) : Core r x.toParty :=
  ⟨R.fixed, ⟨R.view.1, R.view.2.2.1, R.view.2.2.2.2⟩, R.store, R.panels, F.targets ▸ R.bounds.1⟩
theorem _root_.Refine.SeedEngineFirm.Acts.waits (R : Acts r x) : HoldsWaiting r x.toParty :=
  have ld : x.done < x.waiting.length := by have := R.bounds.2.1; have := R.waiting.2.1; omega
  ⟨R.waiting.1, ld, (R.waiting.2.2.2 _ (by rw [getElem!_pos x.waiting _ ld]; exact List.getElem_mem ld)).2⟩
/-- A change of the store. -/
theorem _root_.Refine.SeedEngineFirm.Acts.put (R : Acts r x) {u m} (S : Stands x.plan u m) : Acts { r with store := u } { x with mem := m } := by
  obtain ⟨⟨s, e, T⟩, d⟩ := R.firm
  exact ⟨R.fixed, R.view, S, R.link, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.seals,
    ⟨⟨s, e, T.fixed, T.logs, T.tally, T.works⟩, d⟩, R.crew, R.logs, R.joining⟩

theorem tallies_eq (B : Below) (P : Plan) : ∃ l, program.firm.Plan.tallies P = ok l ∧ l.val = tallies P := spec_imp_exists (B.reads P).2.2.1
theorem test_in (F : FirmOk P) {c i : ℕ} (hc : c < (tallies P).length) (hi : i < (ringsOf P c).length) :
    TestIn P (tallies P)[c]! (testAt P c i) := by
  have hi : i < (tallies P)[c]!.tests.val.length := by simpa [ringsOf] using hi
  refine (F.tallies.2 _ (by rw [getElem!_pos _ c hc]; exact List.getElem_mem hc)).tests _ ?_
  rw [testAt, getElem!_pos _ i hi]; exact List.getElem_mem hi
/-- The reads of a test. -/
theorem test_read (B : Below) (c i : Usize) (hc : c.val < (tallies P).length) (hi : i.val < (ringsOf P c.val).length) :
    ∃ l, program.firm.Plan.tallies P = ok l ∧ l.index_usize c = ok (tallies P)[c.val]! ∧
      (tallies P)[c.val]!.tests.index_usize i = ok (testAt P c.val i.val) := by
  obtain ⟨l, e, hl⟩ := tallies_eq B P
  have hi : i.val < (tallies P)[c.val]!.tests.val.length := by simpa [ringsOf] using hi
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (Slice.index_usize_spec l c (by simpa [hl] using hc))
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (cell_spec (tallies P)[c.val]!.tests i hi)
  exact ⟨l, e, by rw [ea, ha, getElem!_pos (tallies P) _ hc]; simp [hl], by rw [testAt, ← hb]; exact eb⟩

/-- Only the claims in work have changed. -/
def Worked (r : run.Run) (x : Member) (s : run.firm.State) (u : run.firm.State) (y : Member) : Prop :=
  u = { s with spreads := u.spreads } ∧ y = { x with works := y.works } ∧ List.Forall₂ (IsWork x.plan) u.spreads.val y.works ∧ y.works.length < cap

theorem weigh_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (e : r.firm = some s) (c : Usize)
    (hc : c.val < (tallies x.plan).length) {u y z} (h : Worked r x s u y)
    (g : (List.range (ringsOf x.plan c.val).length).foldlM (fun v i => v.weigh c.val i) y = .ok z) :
    run.firm.weigh u r.plan r.store (c, r.done) r.without ⦃ u' => Worked r x s u' z ⦄ := by
  obtain ⟨l, el, hl⟩ := tallies_eq B x.plan
  have um := umax W
  simp only [run.firm.weigh, R.fixed.1, el, bind_tc_ok]
  step as ⟨T, hT⟩
  have hT : T = (tallies x.plan)[c.val]! := by rw [hT, getElem!_pos (tallies x.plan) _ hc]; simp [hl]
  unfold run.firm.weigh_loop
  refine halts_loop _ _ (Worked r x s) _ _ u (by simp [ringsOf, hT]) h g ?_ ?_
  · rintro i it it' u y z hi nx ⟨h1, h2, h3, h4⟩ g
    rw [List.length_range] at hi
    obtain ⟨l, e1, e2, e3⟩ := test_read B c i hc hi
    simp only [run.firm.weigh_loop.body, nx, e1, e2, e3, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    rw [h2] at g
    simp only [List.getElem_range, Member.weigh] at g
    have d := R.view.2.2.1
    split <;> rename_i q
    · rw [if_pos (by rw [q, d])] at g
      obtain ⟨nd, g⟩ := need_bind.1 g
      obtain ⟨σ, g1, g⟩ := draws_bind.1 g
      obtain rfl := halts_pure.1 g
      have z : (if r.done > 0#usize then do let i ← rule.WEIGHTS; rule.off r.without i else ok false) = ok false := by
        split
        · obtain ⟨b, e, rfl⟩ := spec_imp_exists (show (do let i ← rule.WEIGHTS; rule.off r.without i) ⦃ b => b = false ⦄ by
            unfold rule.WEIGHTS; step; step; assumption)
          exact e
        · rfl
      have cf : (UScalar.cast_fromBool .Usize false).val = 0 := by rw [UScalar.cast_fromBool_val_eq]; rfl
      simp only [z, bind_tc_ok, lift]
      step as ⟨j, hj⟩
      have hj : j.val = x.done := by simpa [d, cf] using hj
      rw [h1]
      step with view_at R e j hj.le as ⟨v, hv⟩
      step with coins_spec as ⟨st, hs⟩
      rw [hv, hj] at hs
      step with first_spec B W F (test_in F hc hi) R.store nd.1 hs g1 as ⟨a, st', ha⟩
      have := h3.length_eq; have := cap_eq; have := nd.2
      step as ⟨v', hv'⟩
      exact ⟨_, rfl, rfl, rfl, hv' ▸ List.rel_append h3 (.cons ⟨rfl, rfl, hc, hi, ha⟩ .nil), by simpa using nd.2⟩
    · rw [if_neg fun a => q (UScalar.eq_of_val_eq (by rw [a, d])), halts_pure] at g
      exact (spec_ok _).2 ⟨_, rfl, h1, by rw [← g], by rwa [← g], by rwa [← g]⟩
  · intro it it' u nx
    simp [run.firm.weigh_loop.body, nx]

theorem hand_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) {a w} (h : IsWork x.plan a w) {u m m'} (S : Stands x.plan u m)
    (g : x.handIn m w = .ok m') : run.firm.hand x.plan (testAt x.plan w.check w.ring) a.2.2 u (r.done, r.me) ⦃ u' => Stands x.plan u' m' ⦄ := by
  obtain ⟨-, -, hc, hi, H⟩ := h
  have T := test_in F hc hi
  have um := umax W
  have d := R.view.2.2.1
  have me : r.me.val < x.plan.terms.n.val := R.fixed.2.1 ▸ me_lt F.toFramed R.remains
  have m32 : r.me.val < 32 := R.fixed.2.1 ▸ (me_bit R.remains).1
  have dr : x.done < 256 := lt_of_le_of_lt R.bounds.2.1 F.kind.2.2.2.2.2
  simp only [Member.handIn, ite_bind] at g
  generalize testAt x.plan w.check w.ring = t at *
  have ll : t.levels.val.length = t.blocks.val.length := by rcases T.rules with q | q | q | ⟨-, q⟩ <;> exact q.levels.1
  obtain ⟨n1, g⟩ := need_bind.1 g
  rw [← bind_assoc, ite_bind] at g
  obtain ⟨m1, g1, g⟩ := halts_bind.1 g
  unfold run.firm.hand
  step as ⟨l, hl⟩
  have hl : l.val = x.done - t.weighed.val := by rw [hl, d]
  refine spec_bind (Pₘ := fun u1 => Stands x.plan u1 m1) ?_ fun u1 S1 => ?_
  · split <;> rename_i q
    · have q : l.val < t.blocks.val.length := by simpa [nums, ll] using q
      rw [if_pos (by omega)] at g1
      obtain ⟨n2, g1⟩ := need_bind.1 g1
      obtain rfl := halts_pure.1 g1
      rw [← hl] at n2 ⊢
      refine values_spec B W F T S l r.me (n2.1 ▸ H) q n2.2 me fun v hv => ?_
      obtain ⟨⟨⟨p1, -, p2, p3⟩, -⟩, -⟩ := T.levels l.val q
      step as ⟨p, hp⟩
      have hp : p.val = (nats t.levels.val)[l.val]! := by simp [hp, nats, ll, q]
      have := S.handed.1
      step as ⟨o, back, _, hb⟩
      rw [← hp, ← R.fixed.2.1]
      exact S.set_handed (by rw [hp, p2, p3]; exact hv) (by simp [hb])
    · rw [if_neg (by simpa [nums, hl] using q), halts_pure] at g1
      exact (spec_ok _).2 (g1 ▸ S)
  unfold run.firm.hand_loop
  refine halts_loop _ _ (Stands x.plan) _ _ u1 (by simp) S1 g ?_ ?_
  · intro i it it' u m m' hi nx S g
    obtain ⟨⟨⟨p1, -, p2, p3⟩, -⟩, -⟩ := T.lasts _ (List.getElem_mem hi)
    simp only [run.firm.hand_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    subst hk
    step as ⟨j, hj⟩
    step as ⟨j1, hj1⟩
    have no (c : ¬ ((step x.plan t.lasts.val[i.val].place.val).round.val = x.done + 1 ∧ Sends (step x.plan t.lasts.val[i.val].place.val) x.me)) :
        (ok (.cont (it', u)) : Result (ControlFlow (Span × store.Store) store.Store)) ⦃ o => ∃ u', o = .cont (it', u') ∧ Stands x.plan u' m' ⦄ := by
      rw [if_neg c, halts_pure] at g
      exact (spec_ok _).2 ⟨_, rfl, g ▸ S⟩
    split <;> rename_i q
    swap
    · exact no fun c => q (UScalar.eq_of_val_eq (by rw [hj, hj1, c.1, d]))
    step with step_at as ⟨st, hst⟩
    step as ⟨b, hb⟩
    step as ⟨b1, hb1⟩
    have bit := bit_one hb hb1
    split <;> rename_i q1
    swap
    · exact no fun c => q1 (UScalar.eq_of_val_eq (by rw [bit, hst, R.fixed.2.1, show _ = true from c.2]; rfl))
    rw [if_pos ⟨by rw [← hj, q, hj1, d], by
      rw [Sends, ← hst, ← R.fixed.2.1]; cases c : st.senders.val.testBit r.me.val <;> simp_all⟩] at g
    obtain ⟨n2, g⟩ := need_bind.1 g
    obtain rfl := halts_pure.1 g
    step as ⟨k, hk⟩
    subst hk
    refine left_spec B W F T S (n2 ▸ H) (List.getElem_mem hi) fun v hv => ?_
    have := S.handed.1
    step as ⟨o, back, _, hb⟩
    exact ⟨_, rfl, S.set_handed (by rw [p2, p3]; exact hv) (by simp [hb])⟩
  · intro it it' u nx
    simp [run.firm.hand_loop.body, nx]

theorem weigh_keeps {y z : Member} {c i : ℕ} (g : y.weigh c i = .ok z) : z = { y with works := z.works } := by
  simp only [Member.weigh] at g
  split at g
  · obtain ⟨-, g⟩ := need_bind.1 g
    obtain ⟨_, -, g⟩ := draws_bind.1 g
    rw [← halts_pure.1 g]
  · rw [← halts_pure.1 g]

theorem prepare_firm_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) {z m}
    (g : (List.range (tallies x.plan).length).foldlM (init := x) (fun u c =>
      (List.range (ringsOf x.plan c).length).foldlM (init := u) fun v i => v.weigh c i) = .ok z) (g' : z.works.foldlM z.handIn z.mem = .ok m) :
    run.firm.Run.prepare_firm r ⦃ r' => Acts r' { z with mem := m } ∧ z = { x with works := z.works } ⦄ := by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  obtain ⟨l, el, hl⟩ := tallies_eq B x.plan
  simp only [run.firm.Run.prepare_firm, e, R.fixed.1, el, bind_tc_ok]
  refine spec_bind (Pₘ := fun u => Worked r x s u z) ?_ ?_
  · unfold run.firm.Run.prepare_firm_loop0
    refine halts_loop _ _ (Worked r x s) _ _ s (by simp [hl]) ⟨rfl, rfl, S.works, R.logs.2.2.2.2.2.2.2⟩ g ?_ ?_
    · intro i it it' u y y' hi nx h g
      simp only [run.firm.Run.prepare_firm_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      rw [List.getElem_range] at g
      step with R.fixed.1 ▸ weigh_spec B W F R e i (by simpa using hi) h g as ⟨u', hu⟩
      exact ⟨_, rfl, hu⟩
    · intro it it' u nx
      simp [run.firm.Run.prepare_firm_loop0.body, nx]
  rintro u ⟨h1, h2, h3, h4⟩
  have A : Acts { r with firm := some u } z := by
    rw [h1, h2]
    have := R.turn e (ph := s.phase) S.tally h3 h4 S.logs.2.2 R.logs.2.2.2.2.2.2.1 (S.fixed.2.1 ▸ id)
    rwa [S.fixed.2.1, show ({ s with phase := x.phase, pending := s.pending, spreads := u.spreads, passed := s.passed } : run.firm.State) =
      { s with spreads := u.spreads } by rw [← S.fixed.2.1]] at this
  have p : z.plan = x.plan := by rw [h2]
  refine spec_bind (Pₘ := fun v => Stands x.plan v m) ?_ fun v V => (spec_ok _).2 ⟨by simpa [R.fixed.1] using A.put (p ▸ V), h2⟩
  unfold run.firm.Run.prepare_firm_loop1
  refine halts_loop _ _ (Stands x.plan) _ _ r.store (by simp [h3.length_eq]) (by rw [h2]; exact R.store) g' ?_ ?_
  · intro i it it' v a a' hi nx V g
    have li : i.val < u.spreads.val.length := h3.length_eq ▸ hi
    have w := List.forall₂_iff_get.1 h3 |>.2 i.val li hi
    simp only [List.get_eq_getElem] at w
    simp only [run.firm.Run.prepare_firm_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    obtain ⟨⟨c, j, d⟩, e0, q⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec u.spreads i li)
    rw [← q] at w
    obtain ⟨l, e1, e2, e3⟩ := test_read B c j (w.1 ▸ w.2.2.1) (w.1 ▸ w.2.1 ▸ w.2.2.2.1)
    simp only [alloc.vec.Vec.index_slice_index, e0, e1, e2, e3, bind_tc_ok, Std.uncurry_apply_pair]
    have H := hand_spec B W (p ▸ F) A (p ▸ w) (p ▸ V) g
    simp only [p, ← w.1, ← w.2.1] at H
    step with H as ⟨v', hv⟩
    exact ⟨_, rfl, hv⟩
  · intro it it' u nx
    simp [run.firm.Run.prepare_firm_loop1.body, nx]

end Refine.SeedEngineFirm.Proof
