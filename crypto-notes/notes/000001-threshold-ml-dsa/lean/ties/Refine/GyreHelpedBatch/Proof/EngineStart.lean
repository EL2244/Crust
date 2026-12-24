import Refine.GyreHelpedBatch.Proof.EngineRun
/-! # The start of a batch and its two takes -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable [Wide] [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α P : Type} {w : Part g α} {I : shows.Program P}
  {Y : P → α → Prop} {x : engine.Helper P} {y : Helper g} {geo : pack.Geometry}
theorem own_default : deal.Own.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := by
  simp [deal.Own.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
theorem sentCount_lt (hv : Valid g) {c : Deal.Count} (h : c.random + c.cover ≤ 2 ^ 25) (i j : Fin g.M) : sentCount c i j < 2 ^ 32 := by
  have := sent_le hv c 0 i j
  unfold sentCount; omega
theorem Implements.counts {pub : (Fin g.κ → Fq) →ₗ[Fq] Fq} {z p c} (h : Implements (α := α) pub I z Y p c) :
    I.shows p ⦃ a => a.val[0]!.val = z.kept ∧ a.val[1]!.val = z.opened ⦄ :=
  WP.spec_mono h.shows fun a ha => by
    have l : a.val.length = 2 := by simp
    obtain ⟨u, v, e⟩ := List.length_eq_two.1 l
    rw [e] at ha ⊢
    simpa [nats] using ha
include hX
theorem echo_spec (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (hs : x.step = .Echo) (h : Inv O w I Y x y) (b : Slice U8)
    (hb : Small b.val) : x.echo I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨τ, cv, l, a, h, hE, hcs, hown, hplan⟩ := h
  have hc := h.core; have hn := h.named
  obtain ⟨k1, k2, -, m2, -⟩ := hc.valid.bounds
  have := hE.shows; have := hE.pairs
  have gk := hg.sizes.2.2.1
  obtain ⟨b1, b2⟩ := checkCounts_le k1 (pairsOf l)
  have hnode := node_eq O w y
  rw [h.held, hplan] at hnode
  unfold engine.Helper.echo out Helper.hear
  simp only [hnode, hcs, List.getLastD_cons, List.getLastD_nil, Helper.echoStage]
  step with ((hC ‹_›).2.1.2 _ _ h.log (by omega) (by omega)).1 as ⟨n, hn'⟩
  step with (((hC ‹_›).1 n (by omega)).2 geo.k (by omega) (by omega)).2 as ⟨nr, nc, hcn⟩
  rw [gk, hn'] at hcn
  obtain ⟨d1, d2, d3, d4⟩ := dealing hX hD hg hc (second g.κ l) x.rid hn.rid 1 engine.SECOND_PHASE (by simp [engine.SECOND_PHASE])
    nr nc (congrArg Prod.fst hcn) (congrArg Prod.snd hcn) (by simp only [second]; omega) (by simp only [second]; omega)
  step with d1 as ⟨dr, hr⟩
  step with d2 as ⟨dc, hc'⟩
  refine WP.spec_bind (echo_loop_spec geo x.m x.id dr dc _ hc.m m2 rfl (d3 dr dc hr hc').1) fun cs hcs' => ?_
  step with delivery_spec I x b cs.deref hc.m m2 (by rw [deref_val]; exact hcs') (fun i => sentCount_lt hc.valid
    (by simp only [second]; omega) _ _) hb as ⟨r, hr'⟩
  cases hd : readDelivery (fun i => sentCount (second g.κ l) i w.me) (bytes b.val) with
  | none =>
    rw [hd] at hr'
    cases r with
    | Ok a => exact hr'.elim
    | Err e => obtain rfl : e = .Malformed := hr'; simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
  | some vt =>
    obtain ⟨v, t⟩ := vt
    rw [hd] at hr'
    cases r with
    | Err e => exact hr'.elim
    | Ok a' =>
      obtain ⟨vals, macs⟩ := a'
      simp only [branch_Ok, bind_tc_ok, uncurry]
      step with test_macs_spec I hX x macs.deref 0#u32 hc hn (by rw [deref_val]; exact hr'.2) as ⟨r', e'⟩
      rw [e']
      split_ifs
      swap
      · simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
      simp only [branch_Ok, bind_tc_ok, core.mem.take, own_default, uncurry, Except.bind]
      step with d4 vals.deref v x.own (by rw [deref_val]; exact hr'.1) (fun i => (readDelivery_some hd i).1) hown as ⟨rs, cvs, e1, e2⟩
      simp only [wipe32, bind_tc_ok]
      obtain ⟨g0, eg⟩ := List.length_eq_one_iff.1 h.got
      generalize hy : ({ y.after [.echoed, .taken] with got := y.got ++ [v] } : Helper g) = y1
      have v1 : y1.view = y.view ++ [.echoed, .taken] := by subst hy; rfl
      have tk : takesIn y1.view = 2 := by rw [v1, takesIn_append, h.takes]; rfl
      have h0 : y1.held O w 0 = (τ, cv) := by
        rw [← h.held]; unfold Helper.held; rw [tk, h.takes]; subst hy
        simp only [Helper.after, Helper.streams, eg]; rfl
      have h1 : y1.held O w 1 = (Deal.tape g (y.streams O w 1) v w.me, Deal.covers g (second g.κ l) (y.streams O w 1) v w.me) := by
        unfold Helper.held; rw [tk]; subst hy
        simp only [Helper.after, Helper.streams, eg, hcs]; rfl
      have n1 : y1.node O w = .echo (opening w.pub (Deal.tape g (y.streams O w 1) v w.me) w.z.randoms τ l (.pass a)) := by
        rw [node_eq, h0, h1, v1, run_append, hplan]; rfl
      have nm : Named y1 x := by subst hy; exact ⟨hn.rid, hn.dg⟩
      have ec : echoesIn y1.view = 1 := by rw [v1, echoes_after, h.echoes]; rfl
      step with no_lists x.m hc.m as ⟨el, hel⟩
      step with dealt_stage as ⟨s, hs⟩
      refine WP.spec_bind (macs_spec I hX _ s { hc with } (show Named y1 _ from { nm with })) fun t' ht => ?_
      step with route_reply hc.valid hel small_nil ht as ⟨rep, hrep⟩
      rw [toss_eq (by simp [n1]), speak_echo n1]
      refine ⟨_, rfl, ?_, ⟨τ, _, _, l, a, ⟨{ hE with }, { hc with }, { nm with }, by subst hy; exact h.stage, tk, h1, e1, e2, h.tested⟩,
        h.chunk, ec, ?_, rfl, rfl, n1⟩, by simp⟩
      · rw [hs] at hrep; exact (stage_list.trans (if_pos ec)).symm ▸ hrep
      · rw [v1, show [Input.echoed, .taken] = [.echoed] ++ [.taken] from rfl, ← List.append_assoc, coversUsed_taken]

theorem first_spec (hD : Deals) (hC : Checks) (hg : IsGeometry geo g) (hs : x.step = .First) (h : Inv O w I Y x y) (b : Slice U8)
    (hb : Small b.val) : x.first I geo b ⦃ r x' => Agrees O w I Y x' r (out O w y (bytes b.val)) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨h, hn, st, cap, hv, hcs, hgot, hp, hown⟩ := h
  have hc := h.core
  obtain ⟨k1, k2, -, m2, -⟩ := hc.valid.bounds
  have := Wide.max
  have plan (τ τ') : w.planOf τ τ' = .deal w.z.randoms w.z.covers (.take ((w.c τ).plan (w.ending τ τ') [])) := if_neg (by omega)
  have hnode := node_eq O w y
  rw [plan, hv] at hnode
  replace hnode : _ = Plan.take _ := hnode
  unfold engine.Helper.first out Helper.hear
  simp only [hnode, hcs, List.getLastD_cons, List.getLastD_nil]
  unfold Sizes.randoms Sizes.covers at cap
  refine WP.spec_bind (Implements.counts h.program) fun a ⟨a0, a1⟩ => ?_
  step with array_get a 0#usize (by simp) as ⟨kp, e0⟩
  step with array_get a 1#usize (by simp) as ⟨op, e1⟩
  replace e0 : kp.val = w.z.kept := by rw [e0]; exact a0
  replace e1 : op.val = w.z.opened := by rw [e1]; exact a1
  refine WP.spec_bind h.program.fresh fun fr e2 => ?_
  step as ⟨nr, e3⟩
  step as ⟨nc, e4⟩
  obtain ⟨d1, d2, d3, d4⟩ := dealing hX hD hg hc w.first x.rid hn.rid 0 engine.FIRST_PHASE (by simp [engine.FIRST_PHASE])
    nr nc (by simp only [Part.first, Sizes.randoms]; omega) (by simp only [Part.first, Sizes.covers]; omega)
    (by simp only [Part.first, Sizes.randoms]; omega) (by simp only [Part.first, Sizes.covers]; omega)
  step with d1 as ⟨dr, hr⟩
  step with d2 as ⟨dc, hc'⟩
  refine WP.spec_bind (first_loop_spec geo x.m x.id dr dc _ hc.m m2 rfl (d3 dr dc hr hc').1) fun cs hcs' => ?_
  step with delivery_spec I x b cs.deref hc.m m2 (by rw [deref_val]; exact hcs') (fun i => sentCount_lt hc.valid
    (by simp only [Part.first, Sizes.randoms, Sizes.covers]; omega) _ _) hb as ⟨r, hr'⟩
  cases hd : readDelivery (fun i => sentCount w.first i w.me) (bytes b.val) with
  | none =>
    rw [hd] at hr'
    cases r with
    | Ok a => exact hr'.elim
    | Err e => obtain rfl : e = .Malformed := hr'; simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
  | some vt =>
    obtain ⟨v, t⟩ := vt
    rw [hd] at hr'
    cases r with
    | Err e => exact hr'.elim
    | Ok a' =>
      obtain ⟨vals, macs⟩ := a'
      simp only [branch_Ok, bind_tc_ok, core.mem.take, own_default, uncurry, Except.bind]
      step with d4 vals.deref v x.own (by rw [deref_val]; exact hr'.1) (fun i => (readDelivery_some hd i).1) hown as ⟨rs, cvs, f1, f2⟩
      have lr : rs.val.length = w.z.fresh + w.z.kept := by simpa [Part.first, Sizes.randoms] using f1.length
      step as ⟨s3, h3, h3'⟩
      step with to_vec32 s3 as ⟨fv, hfv⟩
      simp only [shows.Fresh.of, vec_clone32, bind_tc_ok]
      generalize hτ : Deal.tape g (y.streams O w 0) v w.me = τ at f1
      generalize hcv : Deal.covers g w.first (y.streams O w 0) v w.me = cv at f2
      generalize hy : ({ y.after [.taken] with got := y.got ++ [v] } : Helper g) = y1
      have v1 : y1.view = [.dealt, .taken] := by subst hy; simp only [Helper.after, hv]; rfl
      have R : Running O w
          { x with step := .Run, own := ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩, fresh := ⟨fv, 0#usize⟩, randoms := rs,
                   covers := cvs, at_random := fr, at_cover := 0#usize, tested := rs } y1 τ cv [] [] (w.c τ) :=
        { core := { hc with }
          named := by subst hy; exact ⟨hn.rid, hn.dg⟩
          stage := by subst hy; exact st
          cap := cap
          takes := by rw [v1]; rfl
          echoes := by rw [v1]; rfl
          got := by subst hy; simp only [hgot]; rfl
          held := by
            unfold Helper.held; rw [v1, ← hτ, ← hcv]; subst hy
            simp only [Helper.after, Helper.streams, hgot, hcs]; rfl
          tested := f1
          log := h.log
          small := by simp
          chunk := h.chunk
          step := rfl
          counts := by subst hy; exact hcs
          randoms := f1
          covers := f2
          logged := .nil
          pairs := by subst hy; exact hp
          used := by rw [v1]; rfl
          few := Nat.zero_le _
          tail := by rw [v1]; simp
          plan := fun τ' => by rw [v1, plan]; rfl }
      have tt : y1.toss O w = y1 := toss_eq fun t' k' e => by
        rw [R.node] at e
        cases hk : w.c τ with
        | ret a => rw [hk, Circ.plan, Part.ending, check] at e; split_ifs at e
        | ask _ _ => rw [hk, Circ.plan] at e; cases e
      rw [tt]
      refine ask_spec hX hD hC hg R (h.program.runs cap τ _ ?_ rfl) e2 rfl
      have := f1.slice 0 w.z.fresh
      rw [hfv, h3]
      simpa [Part.first, Sizes.randoms, ← List.map_take, List.take_range, e2, List.slice] using this

theorem deal_step_spec (hD : Deals) (hg : IsGeometry geo g) (hs : x.step = .Deal) (h : Inv O w I Y x y) (b : Slice U8)
    (hb : Small b.val) : x.deal I geo b ⦃ r x' => Agrees O w I Y x' r (if (bytes b.val).length ≠ 64 * g.M then .error .Malformed
      else if ((bytes b.val).drop (64 * w.me)).take 64 ≠ w.nonce O then .error .Rule else
        let rid := ofFn (O.digest (label "batch") [w.kid, w.task, bytes b.val])
        Helper.speak O w { y with stage := .running, rid := rid, dg := rid }) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨h, rfl⟩ := h
  have hc := h.core
  obtain ⟨k1, k2, -, m2, -⟩ := hc.valid.bounds
  have := Wide.max
  have hm := hc.m; have hid := hc.id; have me := w.me.2
  have sm := h.program.small
  unfold Sizes.randoms Sizes.covers at sm
  unfold engine.Helper.deal
  step as ⟨r, hr⟩
  step as ⟨n, en⟩
  step with bytes_spec' r n hr (by omega) as ⟨r1, r2, h1⟩
  cases r1 with
  | Err e => obtain ⟨rfl, h1⟩ := h1; simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; rw [if_pos (by omega)]; exact ⟨rfl, hc.keeps⟩
  | Ok s =>
    obtain ⟨e1, e2, ha2⟩ := h1
    simp only [branch_Ok, bind_tc_ok]
    step with end_spec r2 ha2 as ⟨z, hz⟩
    rw [hz]
    by_cases h0 : (bytes b.val).drop n.val = []
    swap
    · rw [if_neg h0, if_pos (by rw [List.drop_eq_nil_iff] at h0; omega)]
      simp only [branch_Err, bind_tc_ok, residual_Err, WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    rw [List.drop_eq_nil_iff] at h0
    rw [if_pos (List.drop_eq_nil_iff.2 h0), if_neg (by omega)]
    rw [List.take_of_length_le h0] at e1
    have ls : s.val.length = 64 * g.M := by rw [← bytes_length, e1]; omega
    simp only [branch_Ok, bind_tc_ok, Std.lift]
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨u, hu, hu'⟩
    step with same_spec u x.nonce.to_slice as ⟨sa, hsa⟩
    have eu : bytes u.val = ((bytes b.val).drop (64 * w.me)).take 64 := by
      rw [hu, ← e1, ← hid, ← f1, List.slice, show i3.val - i1.val = 64 by omega]; simp [bytes]
    have iff : sa = true ↔ ((bytes b.val).drop (64 * w.me)).take 64 = w.nonce O := by
      rw [hsa, ← eu, ← hc.nonce, to_slice_val]; exact ⟨congrArg _, fun e => bytes_injective e⟩
    split
    swap
    · rw [if_pos fun e => ‹¬ _› (iff.2 e), WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    rw [if_neg (not_not.2 (iff.1 ‹_›))]
    unfold hash.digest
    refine WP.spec_bind (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]; omega⟩) fun rid hrid => ?_
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, e1, hc.kid, hc.task] at hrid
    replace hrid : bytes rid.val = ofFn (O.digest (label "batch") [w.kid, w.task, bytes b.val]) := hrid
    simp only [← hrid]
    generalize hy : ({ ({ Helper.new g with stage := .nonces } : Helper g) with stage := .running, rid := bytes rid.val, dg := bytes rid.val } : Helper g) = y1
    have v1 : y1.view = [] := by subst hy; rfl
    refine WP.spec_bind (Implements.counts h.program) fun a ⟨a0, a1⟩ => ?_
    step with array_get a 0#usize (by simp) as ⟨kp, g0⟩
    step with array_get a 1#usize (by simp) as ⟨op, g1⟩
    replace g0 : kp.val = w.z.kept := by rw [g0]; exact a0
    replace g1 : op.val = w.z.opened := by rw [g1]; exact a1
    refine WP.spec_bind h.program.fresh fun fr g2 => ?_
    step as ⟨nr, g3⟩
    step as ⟨nc, g4⟩
    refine WP.spec_bind h.program.fresh fun fr' g5 => ?_
    have cap : engine.within_cap fr' (Array.make 2#usize [kp, op]) ⦃ c => c = true ↔ w.z.randoms + w.z.covers ≤ 2 ^ 24 ⦄ := by
      unfold engine.within_cap engine.MOST_RELATIONS Sizes.randoms Sizes.covers
      step as ⟨p0, q0⟩
      step as ⟨p1, q1⟩
      obtain rfl : p0 = kp := by simpa [made] using q0
      obtain rfl : p1 = op := by simpa [made] using q1
      step as ⟨j0, w0⟩
      step as ⟨j1, w1⟩
      step as ⟨j2, w2⟩
      step with shift_one 24#i32 24 rfl (by omega) as ⟨j3, w3⟩
      simp only [decide_eq_true_eq, UScalar.le_equiv]; omega
    step with cap as ⟨c, hcap⟩
    rw [Helper.speak, node_eq, v1, Part.planOf, batch]
    split
    swap
    · rw [if_pos (not_le.1 fun e => ‹¬ _› (hcap.2 e)), WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
    have cap := hcap.1 ‹_›
    rw [if_neg (not_lt.2 cap)]
    have cap' := cap
    unfold Sizes.randoms Sizes.covers at cap'
    obtain ⟨d1, d2, d3, -⟩ := dealing (y := y1) hX hD hg hc w.first rid (by subst hy; rfl) 0 engine.FIRST_PHASE (by simp [engine.FIRST_PHASE])
      nr nc (by simp only [Part.first, Sizes.randoms]; omega) (by simp only [Part.first, Sizes.covers]; omega)
      (by simp only [Part.first, Sizes.randoms]; omega) (by simp only [Part.first, Sizes.covers]; omega)
    step with d1 as ⟨dr, hr⟩
    step with d2 as ⟨dc, hc'⟩
    step with (d3 dr dc hr hc').2 as ⟨o, own, ho, hown⟩
    step with no_macs x.m hc.m as ⟨t, ht⟩
    step with route_spec o.deref t.deref (by rw [deref_val]; exact ho) (by rw [deref_val]; exact ht) m2 (fun j => by
      have := sent_le hc.valid w.first (y1.streams O w 0) w.me j
      simp only [Part.first] at this; unfold GyreHelped.Small; simp only [Part.first]; omega) as ⟨rep, hrep⟩
    subst hy
    exact ⟨_, rfl, hrep, ⟨{ h with core := { hc with } }, ⟨rfl, rfl⟩, rfl, cap, rfl, rfl, rfl, rfl, hown⟩, by simp⟩

omit hX in
theorem start_spec (hs : x.step = .Start) (h : Inv O w I Y x y) (b : Slice U8) : x.start I b ⦃ r x' => Agrees O w I Y x' r
    (if bytes b.val = w.task then .ok (1 :: w.nonce O, { y with stage := .nonces }) else .error .Rule) ⦄ := by
  rw [Inv, hs] at h
  obtain ⟨h, rfl⟩ := h
  have hc := h.core
  unfold engine.Helper.start
  simp only [Std.lift, bind_tc_ok]
  step with same_spec b x.task.to_slice as ⟨sa, hsa⟩
  have iff : sa = true ↔ bytes b.val = w.task := by
    rw [hsa, ← hc.task, to_slice_val]; exact ⟨congrArg _, fun e => bytes_injective e⟩
  split
  swap
  · rw [if_neg fun e => ‹¬ _› (iff.2 e), WP.spec_ok]; exact ⟨rfl, hc.keeps⟩
  rw [if_pos (iff.1 ‹_›)]
  step as ⟨wr, hw⟩
  step as ⟨j, hj⟩
  step with tag_spec wr 1#isize 1 (by simp) hw as ⟨w1, h1⟩
  simp only [ct.open_slice, bind_tc_ok]
  have l1 : w1.out.val.length = 1 := by rw [← bytes_length, h1]; rfl
  step with put_bytes_spec w1 x.nonce.to_slice (by omega) (by simp) as ⟨w2, h2⟩
  step as ⟨v, hv⟩
  refine ⟨_, rfl, ?_, ⟨{ h with core := { hc with } }, rfl⟩, by simp⟩
  rw [Sent, hv, h2]
  simp only [bytes, List.map_append] at h1 ⊢
  rw [h1, to_slice_val]; exact congrArg _ hc.nonce
end Refine.GyreHelpedBatch
