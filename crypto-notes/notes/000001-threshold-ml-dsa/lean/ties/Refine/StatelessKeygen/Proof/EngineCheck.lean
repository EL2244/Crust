import Refine.StatelessKeygen.Proof.EngineCheckEnds
/-! # The check -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

theorem pair_val (p : Std.Array Usize 2#usize) : p.val = [p.val[0]!, p.val[1]!] := by
  have : p.val.length = 2 := by simp
  match h : p.val, this with | [_, _], _ => rfl
@[step] theorem failed_spec (pv : Slice Usize) (v : RustVectors) (h4 : ∀ h ∈ pv.val, h.val < 4) (hv : LowVectors v) :
    engine.failed pv v ⦃ r => r.map (nats ·.val) = failedOf (nats pv.val) (toVectors v) ∧
      ∀ l ∈ r, l.val.length ≤ 4 ∧ ∀ h ∈ l.val, h.val < 4 ⦄ := by
  unfold engine.failed
  step as ⟨o, eo, ho⟩
  rcases o with _ | ⟨pair, on⟩
  · exact (spec_ok _).2 ⟨by rw [failedOf, ← eo]; rfl, by simp⟩
  obtain ⟨lt, l4, -⟩ := ho _ rfl
  dsimp only at lt l4 ⊢
  step with read_array pair 0#usize (by simp) as ⟨a, ea, _⟩
  have ea : a = pair.val[0]! := ea
  step with read_array v a (by rw [ea]; simp only [UScalar.ofNatCore_val_eq]; omega) as ⟨x, _, mx, ex⟩
  step with read_array pair 1#usize (by simp) as ⟨b, eb, _⟩
  have eb : b = pair.val[1]! := eb
  step with read_array v b (by rw [eb]; exact l4) as ⟨y, _, my, ey⟩
  rw [failedOf, ← eo, Option.map_some, Option.bind_some, ← ea, ← eb]
  rcases x with _ | x
  · exact (spec_ok _).2 ⟨by simp [toVectors, ex], by simp⟩
  rcases y with _ | y
  · exact (spec_ok _).2 ⟨by simp [toVectors, ex, ey], by simp⟩
  refine spec_mono (failed_on_spec pv pair a b x.deref y.deref (by rw [ea, eb]; exact pair_val pair) (by rw [ea]; omega)
    (by rw [eb]; exact l4) h4 (by simpa using hv x mx) (by simpa using hv y my)) fun r h => ⟨?_, h.2⟩
  rw [h.1]; simp [toVectors, ex, ey]
theorem all_provers_spec (pv : Slice Usize) (windows : Slice engine.Window) (hs : ∀ w ∈ windows.val.map toWindow, w.Sound) :
    engine.all_provers pv windows ⦃ r => r = true ↔ nats pv.val = provers (windows.val.map toWindow) ⦄ := by
  have p4 := parties
  have big := usize_big
  have : engine.all_provers_loop ⟨0#usize, params.PARTIES⟩ windows (alloc.vec.Vec.new Usize) ⦃ o =>
      nats o.val = provers (windows.val.map toWindow) ⦄ := by
    unfold engine.all_provers_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => o.val.length ≤ k ∧ nats o.val =
      (List.range k).filter fun h => ∃ w ∈ windows.val.map toWindow, h ∈ w.parties) _ _ _ _ (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
    · rintro k it it' o hk e ⟨h1, h2⟩
      rw [p4] at hk
      simp only [engine.all_provers_loop.body, e, bind_tc_ok]
      step as ⟨n, en⟩
      have pos := claimCount_pos hs k.val
      have mem : k.val ∈ provers (windows.val.map toWindow) ↔ ∃ w ∈ windows.val.map toWindow, k.val ∈ w.parties := by
        simp only [provers, List.mem_filter, List.mem_range, hk, true_and, decide_eq_true_eq]
      refine choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      · step as ⟨o', eo⟩
        refine ⟨_, rfl, by rw [eo]; simp; omega, ?_⟩
        rw [List.range_succ, List.filter_append, List.filter_singleton, eo, nats_append, h2,
          decide_eq_true (mem.1 (pos.1 (by scalar_tac)))]; rfl
      · rw [List.range_succ, List.filter_append, List.filter_singleton, h2,
          decide_eq_false (mt mem.2 (mt pos.2 (by scalar_tac)))]; simp
    · rintro it it' o e ⟨-, h2⟩
      simp only [engine.all_provers_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h2, p4]; rfl⟩
  unfold engine.all_provers
  step with this as ⟨o, eo⟩
  step with whole_vec o as ⟨s, es⟩
  refine spec_mono (scalars_eq _ (by simp) pv s) fun r e => ?_
  rw [e, es, ← eo]
  exact ⟨fun h => h ▸ rfl, fun h => List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) h⟩
theorem digest_spec [Outside] {C : Calls} (law : Laws C) (ctx : Std.Array U8 64#usize) (pv : Slice Usize)
    (proofs : Slice engine.Proof) (hp : pv.val.length ≤ 4) (h4 : ∀ h ∈ pv.val, h.val < 4)
    (hl : pv.val.length ≤ proofs.val.length) (hg : ∀ x ∈ proofs.val, GoodProof x) :
    engine.digest ctx pv proofs ⦃ r =>
      bytes r.val = C.proofsHash (bytes ctx.val) (nats pv.val) (proofs.val.map toProof) ⦄ := by
  have big := usize_big
  unfold engine.digest
  step as ⟨c0, e0⟩
  step as ⟨s, es⟩
  step with code_fixed_spec c0 s (by rw [e0, es]; simp; omega) as ⟨c1, e1, l1⟩
  have : engine.digest_loop ⟨0#usize, pv.len⟩ pv proofs c1 ⦃ c => c.bytes.val.length ≤ 64 + 2461 * 4 ∧ bytes c.bytes.val =
      bytes ctx.val ++ ((nats pv.val).zip (proofs.val.map toProof)).flatMap fun x => n4 x.1 ++ str8 x.2.bytes ⦄ := by
    unfold engine.digest_loop
    refine index_loop _ (fun k (c : bytes.Code) => c.bytes.val.length ≤ 64 + 2461 * k ∧ bytes c.bytes.val = bytes ctx.val ++
      (((nats pv.val).zip (proofs.val.map toProof)).take k).flatMap fun x => n4 x.1 ++ str8 x.2.bytes) _ _ _ _ (by simp)
      ⟨by rw [l1, e0, es]; simp, by rw [e1, e0, es]; simp⟩ ?_ ?_
    · rintro k it it' c hk e ⟨h1, h2⟩
      have hk : k.val < pv.val.length := by simpa using hk
      simp only [engine.digest_loop.body, e, bind_tc_ok]
      step as ⟨p, ep⟩
      step with proof_put_spec p (alloc.vec.Vec.new U8) (hg p (ep ▸ List.getElem_mem _))
        (show 0 + 2449 ≤ Usize.max by omega) as ⟨b, eb, lb⟩
      step as ⟨h, eh⟩
      have := h4 h (eh ▸ List.getElem_mem hk)
      step as ⟨n, en⟩
      step with code_number_spec c n (by omega) as ⟨d, ed, ld⟩
      simp only [alloc.vec.Vec.new, List.length_nil] at lb
      step with code_string_spec d b.deref (by simp at lb ⊢; omega) as ⟨f, ef, lf⟩
      refine ⟨_, rfl, by simp at lb lf; omega, ?_⟩
      rw [take_next _ (by simp; omega), List.flatMap_append, ef, ed, h2, deref_val, eb, en, ep, eh, n4, Stateless.le_cast]
      simp [nats]
    · rintro it it' c e ⟨h1, h2⟩
      simp only [engine.digest_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by simp at h1; omega, ?_⟩
      rw [h2, List.take_of_length_le (by simp)]
  step with this as ⟨c2, l2, e2⟩
  step as ⟨t, et⟩
  refine spec_mono (view_spec law t c2.bytes.deref (by rw [et]; simp) (by simp; omega)) fun r h => ?_
  rw [h "proofs" (by rw [et]; rfl), deref_val, e2]; rfl
theorem check_spec (me : Usize) (pv : Slice Usize) (proofs : Slice engine.Proof) (ends : RustVectors)
    (gamma : extension.Fq16) (windows : Slice engine.Window) (opened : Slice (alloc.vec.Vec U32)) (o : ℕ → List Fq)
    (hme : me.val < 4) (hp : nats pv.val = provers (windows.val.map toWindow)) (hg : ∀ x ∈ proofs.val, GoodProof x)
    (he : LowVectors ends) (hγ : Low gamma.val) (hw : GoodWindows windows.val) (ho : vectors opened.val = [o 0, o 1])
    (hl : ∀ v ∈ opened.val, Low v.val ∧ v.val.length = 5635) :
    engine.check me pv proofs ends gamma windows opened ⦃ r => r =
      if Passes me.val (elem gamma) (windows.val.map toWindow) (proofs.val.map toProof) (toVectors ends) o then .Ok ()
      else .Err .Proof ⦄ := by
  have big := usize_big
  have p4 := parties
  have two : opened.val.length = 2 := by simpa [vectors] using congrArg List.length ho
  have sizes : engine.check_loop ⟨0#usize, opened.len⟩ opened (alloc.vec.Vec.with_capacity Usize opened.len) ⦃ s =>
      nats s.val = [5635, 5635] ⦄ := by
    unfold engine.check_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => nats s.val = List.replicate k 5635) _ _ _ _ (by simp)
      (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro k it it' s hk e h
      have hk : k.val < opened.val.length := by simpa using hk
      have : s.val.length = k.val := by simpa using congrArg List.length h
      simp only [engine.check_loop.body, e, bind_tc_ok]
      step as ⟨v, ev⟩
      step as ⟨s', es⟩
      refine ⟨_, rfl, ?_⟩
      rw [es, nats_append, h, List.replicate_succ']
      simp [nats, (hl v (ev ▸ List.getElem_mem hk)).2]
    · intro it it' s e h
      simp only [engine.check_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h]; simp [two]⟩
  have no {x : Result (core.result.Result Unit Abort)} (e : x = ok (.Err .Proof)) (h : ¬ Passes me.val (elem gamma)
      (windows.val.map toWindow) (proofs.val.map toProof) (toVectors ends) o) : x ⦃ r => r = if Passes me.val (elem gamma)
        (windows.val.map toWindow) (proofs.val.map toProof) (toVectors ends) o then .Ok () else .Err .Proof ⦄ := by
    rw [e, if_neg h]; exact (spec_ok _).2 rfl
  have lp : pv.val.length = (provers (windows.val.map toWindow)).length := by simpa using congrArg List.length hp
  have h4 : ∀ h ∈ pv.val, h.val < 4 := fun h hh => by
    have : h.val ∈ provers (windows.val.map toWindow) := hp ▸ List.mem_map_of_mem hh
    exact List.mem_range.1 (List.mem_filter.1 this).1
  have l4 : pv.val.length ≤ 4 := lp ▸ (List.length_filter_le ..).trans (by simp)
  unfold engine.check
  step with sizes as ⟨s, es⟩
  step with covers_spec windows s.deref (by simpa using es) as ⟨b, eb⟩
  refine choose (fun c => ?_) fun c => no rfl fun h => c (eb.2 h.1)
  have cover := eb.1 c
  step with all_provers_spec pv windows cover.1 as ⟨b1, eb1⟩
  rw [if_pos (eb1.2 hp)]
  refine choose (fun d => no rfl fun h => absurd h.2.1 (by simp; scalar_tac)) fun d => ?_
  have d : (proofs.val.map toProof).length = (provers (windows.val.map toWindow)).length := by simp; scalar_tac
  step as ⟨f, ef, hf⟩
  refine spec_bind (Pₘ := fun own => own = true ↔ ∃ p ∈ fitted (toVectors ends), OnLine (toVectors ends) p.1 p.2 me.val) ?_
    fun own eown => ?_
  · rcases f with _ | ⟨pair, on⟩
    · exact (spec_ok _).2 (by rw [← ef]; simp)
    · refine choose (c := me < params.PARTIES) (x := Array.index_usize on me) (y := ok false) (fun _ => ?_) fun c =>
        absurd (by scalar_tac) c
      step with read_array on me hme as ⟨x, ex, _⟩
      rw [ex, (hf _ rfl).2.2 _ hme, ← ef]; simp
  step as ⟨g, eg, _⟩
  refine spec_bind (Pₘ := fun b => b = true ↔ failedOf (nats pv.val) (toVectors ends) = some []) ?_ fun proved ep => ?_
  · rcases g with _ | l
    · exact (spec_ok _).2 (by rw [← eg]; simp)
    · dsimp only
      step as ⟨x, ex⟩
      rw [← eg, ex]; simp [nats]
  have mid : (∃ p ∈ fitted (toVectors ends), OnLine (toVectors ends) p.1 p.2 me.val ∧ ∃ x ∈ toVectors ends p.1,
      ∃ y ∈ toVectors ends p.2, x.length = 48 * (provers (windows.val.map toWindow)).length ∧
      ∀ h ∈ (provers (windows.val.map toWindow)).zipIdx, EndsMeet p.1 x p.2 y h.1 h.2) ↔ own = true ∧ proved = true := by
    rw [eown, ep, failedOf, hp]
    constructor
    · rintro ⟨p, hp, on, x, hx, y, hy, l, all⟩
      refine ⟨⟨p, hp, on⟩, ?_⟩
      obtain ⟨x', hx', y', hy', -, -, same, -⟩ := on
      cases hx.symm.trans hx'; cases hy.symm.trans hy'
      rw [show fitted _ = some p from hp, Option.bind_some, show toVectors ends p.1 = some x from hx, Option.bind_some,
        show toVectors ends p.2 = some y from hy, Option.bind_some, if_pos ⟨lp ▸ l4, l, same.symm⟩]
      simpa using fun a b h => all (a, b) h
    · rintro ⟨⟨p, hp, on⟩, h⟩
      obtain ⟨x, hx, y, hy, rest⟩ := on
      rw [show fitted _ = some p from hp, Option.bind_some, show toVectors ends p.1 = some x from hx, Option.bind_some,
        show toVectors ends p.2 = some y from hy, Option.bind_some] at h
      split_ifs at h with k
      exact ⟨p, hp, ⟨x, hx, y, hy, rest⟩, x, hx, y, hy, k.2.1, fun a ha => by simp at h; exact h a.1 a.2 ha⟩
  refine choose (fun c1 => choose (fun c2 => ?_) fun c2 => no rfl fun h => c2 (mid.1 h.2.2.1).2) fun c1 =>
    no rfl fun h => c1 (mid.1 h.2.2.1).1
  step with sums_meet_spec proofs gamma windows opened o hg hγ cover ho (fun v hv => (hl v hv).1) as ⟨m, em⟩
  refine choose (fun c3 => (spec_ok _).2 (if_pos ⟨cover, d, mid.2 ⟨c1, c2⟩, em.1 c3⟩).symm) fun c3 =>
    no rfl fun h => c3 (em.2 h.2.2.2)

end Refine.StatelessKeygen
