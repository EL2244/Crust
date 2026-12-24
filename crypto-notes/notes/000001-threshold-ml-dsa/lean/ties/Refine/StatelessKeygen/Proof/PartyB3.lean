import Refine.StatelessKeygen.Proof.PartyB1
import Refine.StatelessKeygen.Proof.EngineProof
import Refine.StatelessKeygen.Proof.EngineCheck
import Refine.StatelessKeygen.Proof.Extension
/-! # Ends -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

abbrev RustShown := Usize × engine.Proof × Std.Array U8 32#usize × Option (alloc.vec.Vec U8)
theorem mapM_snoc {α β ε : Type} {f : α → Except ε β} {l es x y} (h : l.mapM f = .ok es) (hx : f x = .ok y) :
    (l ++ [x]).mapM f = .ok (es ++ [y]) := by
  rw [List.mapM_append, h, List.mapM_cons, hx]; rfl
theorem mapM_stop {α β ε : Type} {f : α → Except ε β} {l es x a r} (h : l.mapM f = .ok es) (hx : f x = .error a) :
    (l ++ x :: r).mapM f = .error a := by
  rw [List.mapM_append, h, List.mapM_cons, hx]; rfl
theorem values_loop [Outside] (e : Std.Array extension.Fq16 3#usize) (out : alloc.vec.Vec U32) (h : out.val.length ≤ 2 ^ 20) :
    keygen.Party.ends_loop0_loop1 ⟨0#usize, 3#usize⟩ out e ⦃ r =>
      r.val = out.val ++ e.val.flatMap (·.val) ∧ r.val.length = out.val.length + 48 ⦄ := by
  have big := usize_big
  unfold keygen.Party.ends_loop0_loop1
  refine index_loop _ (fun k r => r.val = out.val ++ (e.val.take k).flatMap (·.val) ∧ r.val.length = out.val.length + 16 * k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi ei ⟨a, b⟩
    have hi : i.val < 3 := by simpa using hi
    simp only [keygen.Party.ends_loop0_loop1.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨f, ef⟩
    refine spec_bind (fq_to_values_spec f r (by omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_, by rw [ey, List.length_append, b]; simp; omega⟩
    rw [ey, a, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ef]; simp
  · rintro it it' r ei ⟨a, b⟩
    simp only [keygen.Party.ends_loop0_loop1.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a, by simpa using b⟩

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
/-- Neither the MAC nor the signature of another prover's proof holds. -/
abbrev Unproved (E : Setting) (p : Party) (v : View) (x : Shown) : Prop :=
  x.1 ≠ p.disk.me ∧ (¬ ∃ key ∈ E.pair p v x.1, E.proofMac key v.ctx x.1 p.disk.me x.2.1 = x.2.2.1) ∧
    ¬ ∃ s ∈ x.2.2.2, E.Signed x.1 "proof" (v.ctx ++ str8 x.2.1.bytes) s
include law
theorem shown_proofs_spec (h : Holds E x p) {r v} (hv : IsView E p r v) (e : keygen.Party.run_ref x = ok (.Ok r))
    (l : Slice RustShown) (ll : l.val.length ≤ 4) (gl : ∀ y ∈ l.val, y.1.val < 4 ∧ GoodProof y.2.1) :
    keygen.Party.shown_proofs x l ⦃ y => let shown := l.val.map toShown
      if ∃ own ∈ v.proof, shown.map (·.1) = provers v.ws ∧ ∀ z ∈ shown, z.1 = p.disk.me → z.2.1 = own then
        ∃ a b, y = .Ok (a, b) ∧ a.val = l.val.map (·.2.1) ∧ nats b.val = (shown.filter (Unproved E p v ·)).map (·.1)
      else y = .Err .Order ⦄ := by
  have big := usize_big
  unfold keygen.Party.shown_proofs
  simp only [e, bind_tc_ok, branch_ok, core.option.Option.as_ref, ← hv.proofs.1]
  cases ep : r.proof with
  | none => exact (spec_ok _).2 (by simp)
  | some π =>
    have gp := hv.proofs.2.2 π (by simp [ep])
    obtain ⟨pv, -⟩ := hv.proved (by rw [← hv.proofs.1, ep]; simp)
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', ← pv]
    by_cases c1 : l.val.length = r.provers.val.length
    swap
    · rw [if_pos (show (l.len != r.provers.len) = true by simpa [UScalar.eq_equiv] using c1)]
      exact (spec_ok _).2 (by rw [if_neg fun z => c1 (by simpa using congrArg List.length z.1)])
    rw [if_neg (show ¬ (l.len != r.provers.len) = true by simpa [UScalar.eq_equiv] using c1)]
    refine spec_bind (in_place_spec l r.provers.deref x.me π (by simpa using c1) (fun y hy => (gl y hy).2) gp) fun b eb => ?_
    rw [vec_deref, h.me] at eb
    by_cases c2 : b = true
    swap
    · rw [if_neg c2]; exact (spec_ok _).2 (by rw [if_neg (mt eb.2 c2)])
    rw [if_pos c2]
    refine spec_bind (Pₘ := fun y => y.1.val = l.val.map (·.2.1) ∧
      nats y.2.val = ((l.val.map toShown).filter (Unproved E p v ·)).map (·.1)) ?_ ?_
    swap
    · rintro ⟨a, b⟩ z
      exact (spec_ok _).2 (by rw [if_pos (eb.1 c2)]; exact ⟨a, b, rfl, z⟩)
    unfold keygen.Party.shown_proofs_loop
    refine index_loop _ (fun k y => y.1.val = (l.val.take k).map (·.2.1) ∧ y.2.val.length ≤ k ∧
      nats y.2.val = (((l.val.take k).map toShown).filter (Unproved E p v ·)).map (·.1)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity, nats]) ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi ei ⟨ea, lb, eb⟩
      have hi : i.val < l.val.length := by simpa using hi
      have la : a.val.length = i.val := by rw [ea]; simp; omega
      simp only [keygen.Party.shown_proofs_loop.body, ei, bind_tc_ok, Std.uncurry_apply_pair] at ea lb eb ⊢
      have get : Slice.index_usize l i = ok l.val[i.val] := eq_ok_of_spec (spec_mono (Slice.index_usize_spec l i hi) fun _ z => z.symm)
      have g := gl _ (List.getElem_mem hi)
      rw [get, bind_tc_ok]
      refine spec_bind (unproved_spec law x.ids x.purpose x.me { r with proof := some π } l.val[i.val] h.purpose.1 h.purpose.2.1
        h.me_lt g.1 g.2) fun u eu => ?_
      simp only [hv.keys.2, hv.views.2.2.2.1, h.me] at eu
      replace eu : u = true ↔ Unproved E p v (toShown l.val[i.val]) := eu
      refine spec_bind (Pₘ := fun b' => b'.val.length ≤ i.val + 1 ∧
        nats b'.val = (((l.val.take (i.val + 1)).map toShown).filter (Unproved E p v ·)).map (·.1)) ?_ fun b' eb' => ?_
      · rw [List.take_succ_eq_append_getElem hi, List.map_append, List.filter_append, List.map_append, ← eb]
        by_cases c : u = true
        · rw [if_pos c, bind_tc_ok]
          refine spec_mono (alloc.vec.Vec.push_spec b l.val[i.val].1 (by omega)) fun y ey => ⟨by rw [ey]; simp; omega, ?_⟩
          rw [ey, List.map_singleton, List.filter_cons, if_pos (decide_eq_true (eu.1 c))]; simp [nats, toShown]
        · rw [if_neg c]
          exact (spec_ok _).2 ⟨by omega, by
            rw [List.map_singleton, List.filter_cons, if_neg fun z => c (eu.2 (of_decide_eq_true z))]; simp⟩
      rw [bind_tc_ok]
      show (engine.Proof.Insts.CoreCloneClone.clone l.val[i.val].2.1 >>= _) ⦃ _ ⦄
      rw [proof_copy, bind_tc_ok]
      step as ⟨a', ea'⟩
      exact ⟨_, rfl, by rw [ea', ea, List.take_succ_eq_append_getElem hi, List.map_append]; rfl, eb'⟩
    · rintro it it' ⟨a, b⟩ ei ⟨ea, -, eb⟩
      simp only [keygen.Party.shown_proofs_loop.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
      rw [List.take_of_length_le (by simp)] at ea eb
      exact (spec_ok _).2 ⟨_, rfl, ea, eb⟩

theorem party_ends_spec (h : Holds E x p) (l : Slice RustShown) (ll : l.val.length ≤ 4)
    (gl : ∀ y ∈ l.val, y.1.val < 4 ∧ GoodProof y.2.1) :
    keygen.Party.ends x l ⦃ r x' => Did E (E.onEnds p (l.val.map toShown)) r x' ⦄ := by
  have big := usize_big
  unfold keygen.Party.ends Setting.onEnds
  rcases run_cases law h with ⟨r, v, back, er, ev, hv, on, e, em, eb⟩ | ⟨back, on, e, -, -⟩
  swap
  · simp only [keygen.Party.shown_proofs, e, on, bind_tc_ok, branch_err, try_err]; exact (spec_ok _).2 (Did.refuse h _)
  refine spec_bind (shown_proofs_spec law h hv e l ll gl) fun y ey => ?_
  simp only [on] at ey ⊢
  by_cases c1 : ∃ own ∈ v.proof, (l.val.map toShown).map (·.1) = provers v.ws ∧
    ∀ z ∈ l.val.map toShown, z.1 = p.disk.me → z.2.1 = own
  swap
  · rw [if_neg c1] at ey
    simp only [ey, branch_err, try_err, bind_tc_ok, if_pos c1]
    exact (spec_ok _).2 (Did.refuse h _)
  rw [if_pos c1] at ey
  obtain ⟨a, b, rfl, ea, eb'⟩ := ey
  simp only [branch_ok, bind_tc_ok, if_neg (not_not.2 c1)]
  obtain ⟨own, eo, pv, -⟩ := c1
  have some : v.proof ≠ none := by rw [eo]; simp
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hv.proved some
  step as ⟨z, ez⟩
  show _ ⦃ r x' => Did E (if (l.val.map toShown).filter (Unproved E p v ·) ≠ [] then
    (.ok (.complain (((l.val.map toShown).filter (Unproved E p v ·)).map (·.1))), p) else _) r x' ⦄
  by_cases c2 : b.val = []
  swap
  · have n : (l.val.map toShown).filter (Unproved E p v ·) ≠ [] := fun n => c2 (by rw [n] at eb'; simpa [nats] using eb')
    rw [if_neg (by simpa [ez] using c2), if_pos n, ← eb']
    refine (spec_ok _).2 ⟨⟨rfl, ?_, fun u hu => ?_⟩, h⟩
    · have := congrArg List.length eb'
      have := List.length_filter_le (Unproved E p v ·) (l.val.map toShown)
      simp at *; omega
    · have : u.val ∈ ((l.val.map toShown).filter (Unproved E p v ·)).map (·.1) := eb' ▸ List.mem_map_of_mem hu
      simp only [List.mem_map, List.mem_filter] at this
      obtain ⟨_, ⟨⟨t, ht, rfl⟩, -⟩, et⟩ := this
      exact et ▸ (gl t ht).1
  have n : ¬ (l.val.map toShown).filter (Unproved E p v ·) ≠ [] := not_not.2 (List.map_eq_nil_iff.1 (by rw [← eb', c2]; rfl))
  rw [if_pos (by simpa [ez] using c2), if_neg n]
  simp only [em, bind_tc_ok, Std.uncurry_apply_pair]
  have la : a.val.length = l.val.length := by rw [ea]; simp
  have lp : r.provers.val.length = l.val.length := by simpa using congrArg List.length (k1.trans pv.symm)
  step as ⟨n48, _⟩
  unfold keygen.Party.ends_loop0
  set F := fun z : Shown => E.ends (E.seeds v) p.disk.me (E.rounds p.disk.me v) v.ctx v.ws z.1 z.2.1 with hF
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec U32) => Low o.val ∧ o.val.length = 48 * k ∧
    ∃ es, ((l.val.take k).map toShown).mapM F = .ok es ∧ vals o.val = es.flatten) _ _ _ _
    ⟨by simp [alloc.vec.Vec.with_capacity, Low], by simp [alloc.vec.Vec.with_capacity], [], rfl, rfl⟩ ?_ ?_
  · rintro i it it' o - hi ei ⟨lo, ln, es, ees, eo⟩
    have hi : i.val < l.val.length := by simpa [la] using hi
    simp only [keygen.Party.ends_loop0.body, ei, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, ej⟩
    step as ⟨π, eπ⟩
    have e1 : j.val = (toShown l.val[i.val]).1 := by
      have := congrArg (·[i.val]?) (k1.trans pv.symm)
      simpa [nats, hi, lp, ej] using this
    have e2 : π = l.val[i.val].2.1 := by simp [eπ, ea]
    refine spec_bind (ends_spec law r.seeds x.me j r.ctx r.gamma r.windows.deref r.products.deref π (k := E.seeds v)
      (R := E.rounds p.disk.me v) h.me_lt (h.me ▸ hv.keys.1) (by rw [k2, hv.views.2.2.2.1]) k3 (by simpa using hv.windows.2)
      (by rw [vec_deref, hv.windows.1]; exact k4) (by simpa using hv.two k5)
      (by rw [vec_deref, hv.windows.1, ← pv, e1]; exact List.mem_map_of_mem (List.mem_map_of_mem (List.getElem_mem hi)))
      (e2 ▸ (gl _ (List.getElem_mem hi)).2)) fun g eg => ?_
    rw [vec_deref, hv.windows.1, h.me, hv.views.2.2.2.1, e1, e2] at eg
    rcases eg.cases with ⟨t, u, rfl, eu, tu, lt⟩ | ⟨t, rfl, et⟩
    · simp only [branch_ok, bind_tc_ok]
      refine spec_bind (values_loop t o (by omega)) fun o' ⟨e3, l3⟩ => (spec_ok _).2 (.inl ⟨_, rfl, ?_, by omega, es ++ [u], ?_, ?_⟩)
      · intro y hy
        rw [e3, List.mem_append, List.mem_flatMap] at hy
        rcases hy with hy | ⟨f, hf, hy⟩
        exacts [lo y hy, lt f hf y hy]
      · rw [List.take_succ_eq_append_getElem hi, List.map_append]; exact mapM_snoc ees eu
      · rw [e3, List.flatten_append, ← eo, ← tu]; simp [vals, List.map_flatMap]
    · simp only [branch_err, try_err, bind_tc_ok, eb, ← er]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      have : (l.val.map toShown).mapM F = .error t := by
        rw [← List.take_append_drop i.val l.val, List.drop_eq_getElem_cons hi, List.map_append, List.map_cons]
        exact mapM_stop ees et
      simp only [this]
      exact Did.refuse h _
  · rintro it it' o ei ⟨lo, ln, es, ees, eo⟩
    simp only [keygen.Party.ends_loop0.body, ei, bind_tc_ok, Std.uncurry_apply_pair, vec_copy, eb]
    have mx : max (0#usize).val a.len.val = l.val.length := by simp [la]
    rw [mx] at ln ees
    rw [List.take_length] at ees
    have gp : ∀ y ∈ a.val, GoodProof y := by
      rw [ea]; intro y hy; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy; exact (gl t ht).2
    have go : GoodVector o := ⟨lo, by omega⟩
    refine spec_bind (digest_spec law r.ctx r.provers.deref a.deref (by simp; omega) (fun j hj => ?_) (by simp; omega)
      (by simpa using gp)) fun d ed => ?_
    · have : j.val ∈ provers v.ws := k1 ▸ List.mem_map_of_mem (by simpa using hj)
      simpa using (List.mem_filter.1 this).1
    have ep : a.val.map toProof = (l.val.map toShown).map (·.2.1) := by rw [ea]; simp [toShown]
    rw [vec_deref, vec_deref, hv.views.2.2.2.1, k1, ep] at ed
    refine spec_bind (tags_loop x.me r.pair (fun k j => keygen.ends_tag k r.ctx d x.me j o.deref)
      (fun key i => E.endsMac key (bytes r.ctx.val) (bytes d.val) x.me.val i (vals o.val)) fun k j hj =>
        by simpa using ends_tag_spec law k r.ctx d x.me j o.deref h.me_lt hj (by simpa using lo) (by simpa using go.2))
      fun t et => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [ees, ← eo]
    refine ⟨⟨by rw [toReply, et, hv.keys.2, h.me, ed, hv.views.2.2.2.1], go⟩, h.setView { hv with
      values := values_of ⟨hv.vals.1, rfl, hv.vals.2.2⟩ ⟨hv.good.1, go, hv.good.2.2⟩
      proofs := ⟨hv.proofs.1, ep, fun y hy => ?_⟩
      ended := fun _ => ⟨some, by simp [← pv]⟩ }⟩
    rcases List.mem_append.1 hy with hy | hy
    exacts [hv.proofs.2.2 y (List.mem_append_left _ hy), gp y hy]

end Refine.StatelessKeygen
