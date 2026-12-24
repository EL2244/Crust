import Refine.GyreHelpedBatch.Proof.EngineRead
/-! # Messages, MACs and digests of a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem zero_mac : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by
  simp [Std.Array.repeat, bytes]; rfl
theorem wipe_array {Z : Type} {N : Usize} {inst : zeroize.Zeroize Z} {d : Z} (h : ∀ x, inst.zeroize x = ok d) (a : Std.Array Z N) :
    _root_.Array.Insts.ZeroizeZeroize.zeroize inst a = ok (Array.repeat N d) := by
  have : ∀ l : List Z, zeroize.each inst.zeroize l = ok ⟨List.replicate l.length d, by simp⟩ := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [zeroize.each, h, ih, bind_tc_ok]; rfl
  simp only [_root_.Array.Insts.ZeroizeZeroize.zeroize, this, bind_tc_ok]
  congr 1
  exact Std.Array.ext _ _ (by simp [Std.Array.repeat])
theorem to_vec32 (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 s fun _ _ => rfl)
  simp [e]
theorem vec_clone32 (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem vec_ne_holds {x y} (a b : alloc.vec.Vec U32) (ha : Holds a.val x) (hb : Holds b.val y) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ x ≠ y ⦄ := by
  have key : ∀ u v : List U32, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  have iff : a.val = b.val ↔ x = y := ⟨fun e => ha.right_unique (e ▸ hb), fun e => ha.left_unique (e ▸ hb)⟩
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact (key _ _ ‹_›) ▸ (WP.spec_ok _).2 (decide_eq_true_iff.trans iff.not)
  · exact (WP.spec_ok _).2 ⟨fun _ h => ‹¬ _› (by simpa using congrArg List.length (iff.2 h)), fun _ => rfl⟩
theorem lanes_through {M κ : ℕ} (v : Fin M → Fq) : toLanes κ (throughPts v) = throughLanes κ univ v := by
  funext s
  simp only [toLanes, throughLanes, throughPts, GyreHelped.Engine.evalAt, LinearMap.pi_apply, Polynomial.leval_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, helperWeight, smul_eq_mul, prod_mul_distrib]
  exact sum_congr rfl fun a _ => by ring

variable [Wide] {M : ℕ}
/-- The tag at the head of a reply. -/
theorem tag_spec (w : wire.Writer) (i : Isize) (k : Fin 256) (hi : i.val = k.val) (hw : w.out.val = []) :
    wire.Writer.bytes w (Array.to_slice (Array.make 1#usize [IScalar.hcast .U8 (Isize.wrapping_add i 0#isize)])) ⦃ w' =>
      bytes w'.out.val = [k] ⦄ := by
  refine WP.spec_mono (put_bytes_spec w _ (by simp [hw]) (by simp)) fun w' h => ?_
  have e : (Isize.wrapping_add i 0#isize).val = k.val := by
    have := k.2
    rw [← hi]
    simp
    exact Int.bmod_eq_of_le (by cases System.Platform.numBits_eq <;> simp [*]) (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)
  rw [h, hw, to_slice_val, made]
  simp only [bytes_nil, List.nil_append, bytes_cons, List.cons.injEq, and_true]
  exact Fin.ext (by simp only [byte_val, IScalar.hcast_val_eq, e, UScalarTy.numBits]; omega)
theorem route_spec {v : Fin M → List Fq} {t : Fin M → Bytes} (values : Slice (alloc.vec.Vec U32)) (macs : Slice (Array U8 32#usize))
    (hv : Rows values.val (ofFn v)) (ht : Strings macs.val (ofFn t)) (hM : M ≤ 128) (hs : ∀ a, Small (v a)) :
    engine.route values macs ⦃ r => Sent r (2 :: le 4 M ++ routed v t) ⦄ := by
  have := Wide.max
  have hl : values.val.length = M := by simpa using hv.length
  unfold engine.route
  step as ⟨w, hw⟩
  step
  simp only [Std.lift, bind_tc_ok]
  step with tag_spec w 2#isize 2 (by simp) hw as ⟨w1, h1⟩
  have l1 : w1.out.val.length = 1 := by simpa using congrArg List.length h1
  step with put_number_spec w1 _ (by omega) as ⟨w2, h2⟩
  step
  have loop : engine.route_loop ⟨0#usize, values.len⟩ values macs w2 ⦃ w3 => bytes w3.out.val = 2 :: le 4 M ++ routed v t ⦄ := by
    unfold engine.route_loop
    refine index_loop _ (fun k (w : wire.Writer) => bytes w.out.val = 2 :: le 4 M ++ ((ofFn fun a => wire (v a) ++ t a).take k).flatten ∧
      w.out.val.length ≤ 5 + k * 2 ^ 36) _ _ _ _ (by simp) ⟨by rw [h2, h1]; simp [hl], ?_⟩ ?_ ?_
    · have := congrArg List.length h2
      simp [l1] at this; omega
    · rintro j it it' w hj e ⟨hw, hw'⟩
      have hj' : j.val < M := by simpa [hl] using hj
      simp only [engine.route_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get values j (by omega) as ⟨a, ha⟩
      step
      step with slice_get values j (by omega) as ⟨a', ha'⟩
      have sm := hs ⟨j, hj'⟩
      step with put_values_spec w a'.deref (by omega) (by rw [deref_val, ha']; exact hv.ofFn_get ⟨j, hj'⟩) sm as ⟨w1, g1⟩
      have m1 : w1.out.val.length ≤ 5 + j.val * 2 ^ 36 + 2 ^ 35 := by
        have := congrArg List.length g1
        unfold GyreHelped.Small at sm
        rw [List.length_append, wire_length, bytes_length, bytes_length] at this; omega
      obtain ⟨c1, c2⟩ := strings_get ht ⟨j, hj'⟩
      step with slice_get macs j c1 as ⟨d, hd⟩
      simp only [Std.lift, bind_tc_ok]
      step with put_bytes_spec w1 d.to_slice (by omega) (by simp) as ⟨w2, g2⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [g2, g1, hw, List.take_succ_eq_append_getElem (by simpa using hj'), to_slice_val, hd, c2]
        simp
      · have := congrArg List.length g2
        simp at this; omega
    · rintro it it' w e ⟨hw, -⟩
      simp only [engine.route_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hw, List.take_of_length_le (by simp [hl]), routed]
  step with loop as ⟨w3, h3⟩
  step as ⟨r, hr⟩
  rw [Sent, hr, h3]
theorem shown_spec {v} (values : Slice U32) (hv : Holds values.val v) (hs : Small v) :
    engine.shown values ⦃ r => Sent r (3 :: wire v) ⦄ := by
  unfold engine.shown
  step as ⟨w, hw⟩
  step
  simp only [Std.lift, bind_tc_ok]
  step with tag_spec w 3#isize 3 (by simp) hw as ⟨w1, h1⟩
  have l1 : w1.out.val.length = 1 := by simpa using congrArg List.length h1
  step
  step with put_values_spec w1 values (by omega) hv hs as ⟨w2, h2⟩
  step as ⟨r, hr⟩
  rw [Sent, hr, h2, h1]; rfl
theorem opened_spec {v} (values : Slice U32) (hv : Holds values.val v) (hs : Small v) :
    engine.opened values ⦃ r => Sent r (4 :: wire v) ⦄ := by
  unfold engine.opened
  step as ⟨w, hw⟩
  step
  simp only [Std.lift, bind_tc_ok]
  step with tag_spec w 4#isize 4 (by simp) hw as ⟨w1, h1⟩
  have l1 : w1.out.val.length = 1 := by simpa using congrArg List.length h1
  step
  step with put_values_spec w1 values (by omega) hv hs as ⟨w2, h2⟩
  step as ⟨r, hr⟩
  rw [Sent, hr, h2, h1]; rfl
theorem no_lists (m : Usize) (hm : m.val = M) : alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32) (alloc.vec.Vec.new U32) m
    ⦃ v => Rows v.val (ofFn fun _ : Fin M => []) ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec _ _ m (vec_clone32 _)) fun v h => ?_
  rw [h.1, List.ofFn_const, hm, rows_iff]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simpa using hi)]
  simp [Holds, nats]
theorem no_counts (m : Usize) (hm : m.val = M) : alloc.vec.from_elem core.clone.CloneUsize 0#usize m
    ⦃ v => nats v.val = ofFn (0 : Fin M → ℕ) ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec _ _ m rfl) fun v h => ?_
  rw [h.1, hm, show (0 : Fin M → ℕ) = fun _ => 0 from rfl, List.ofFn_const]
  simp [nats]
theorem no_macs (m : Usize) (hm : m.val = M) : alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
    (Array.repeat 32#usize 0#u8) m ⦃ v => Strings v.val (ofFn fun _ : Fin M => List.replicate 32 0) ⦄ := by
  refine WP.spec_mono (alloc.vec.from_elem_spec _ _ m (array_clone _)) fun v h => ?_
  rw [h.1, hm, List.ofFn_const, Strings, List.map_replicate, zero_mac]

variable {P : Type} (I : shows.Program P)
theorem forget_spec (x : engine.Helper P) : x.forget I ⦃ x' => x'.step = x.step ∧ x'.kid = x.kid ∧ x'.shape = x.shape ∧
    x'.rid = x.rid ∧ x'.dg = x.dg ∧ x'.program = x.program ⦄ := by
  have k : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x.keys = ok (alloc.vec.Vec.new _) :=
    wipe_list (d := Array.repeat 32#usize 0#u8) (fun a => wipe_array (d := 0#u8) (fun _ => rfl) a) _
  have c : Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize)) x.chunk =
      ok (Array.repeat 2#usize (Array.repeat 16#usize 0#u32)) := wipe_array (fun _ => rfl) _
  have z : _root_.zeroize.Zeroize.Blanket.zeroize (extension.Ext.Insts.ZeroizeDefaultIsZeroes 16#usize) x.z =
      ok (Array.repeat 16#usize 0#u32) := rfl
  have o : deal.Own.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := by
    simp [deal.Own.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  have l : check.Log.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
      alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := by
    simp [check.Log.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  unfold engine.Helper.forget
  simp only [k, c, z, o, l, wipe32, wipeCoins, shows.Fresh.of, bind_tc_ok]
  exact (WP.spec_ok _).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem take_randoms_spec {τ : ℕ → Fq} {nr : ℕ} (x : engine.Helper P) (n : Usize) (h : Holds x.randoms.val ((List.range nr).map τ))
    (hn : x.at_random.val + n.val ≤ nr) (hr : nr < 2 ^ 32) : x.take_randoms I n ⦃ r x' => ∃ v i, r = .Ok v ∧
      Holds v.val ((List.range n.val).map fun t => τ (x.at_random.val + t)) ∧ i.val = x.at_random.val + n.val ∧
      x' = { x with at_random := i } ⦄ := by
  have := Wide.max
  have hl : x.randoms.val.length = nr := by simpa using h.length
  unfold engine.Helper.take_randoms
  step as ⟨i, hi⟩
  split
  · scalar_tac
  · step as ⟨j, hj⟩
    step as ⟨s, hs, hs'⟩
    step with to_vec32 s as ⟨o, ho⟩
    step as ⟨k, hk⟩
    refine ⟨o, k, rfl, ?_, hk, rfl⟩
    have := h.slice x.at_random.val n.val
    rw [ho, hs, List.slice, hj, Nat.add_sub_cancel_left]
    convert this using 1
    refine List.ext_getElem (by simp; omega) fun i _ _ => by simp
theorem opened_lanes_spec (hR : Reads) {geo g} (hg : IsGeometry geo g) {L : Fin g.M → List Fq} (all : Slice (alloc.vec.Vec U32)) (n : Usize)
    (ha : Rows all.val (ofFn L)) (hL : ∀ a, (L a).length = n.val) (hn : n.val ≤ 64) : engine.opened_lanes geo all n ⦃ lanes fits =>
      Holds lanes.val ((polysOf g.M n.val L).flatMap fun Q => ofFn (toLanes g.κ Q)) ∧
      (fits = true ↔ ∀ i < n.val, FitsOn univ g.D₀ fun a => (L a).getD i 0) ⦄ := by
  have := Wide.max
  obtain ⟨hm, -, hk, hd⟩ := hg.sizes
  obtain ⟨-, hκ, -, hM, -⟩ := hg.valid.bounds
  have hD : g.D₀ < g.M := by have := hg.valid.1.2.2.1; omega
  have hl : all.val.length = g.M := by simpa using ha.length
  have column (c : Usize) (hc : c.val < n.val) (col : alloc.vec.Vec U32) (h : col.val.length = g.M) :
      engine.opened_lanes_loop0_loop0 ⟨0#usize, geo.m⟩ all col c ⦃ r => Holds r.val (ofFn fun a => (L a).getD c.val 0) ⦄ := by
    unfold engine.opened_lanes_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = g.M ∧
      ∀ j (hj : j < g.M), j < k → Is r.val[j]! ((L ⟨j, hj⟩).getD c.val 0)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
    · rintro j it it' r hj e ⟨h1, h2⟩
      have hj' : j.val < g.M := by omega
      simp only [engine.opened_lanes_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step with slice_get all j (by omega) as ⟨v, hv⟩
      have hv' : Holds v.val (L ⟨j, hj'⟩) := hv ▸ ha.ofFn_get ⟨j, hj'⟩
      have lv : v.val.length = n.val := hv'.length.trans (hL _)
      step with vec_get v c (by omega) as ⟨u, hu⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, h1], fun i hi hi' => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq]
      rw [get_set (by omega)]
      split_ifs with c'
      · subst c'; exact hu ▸ hv'.getD (by omega)
      · exact h2 i hi (by omega)
    · rintro it it' r e ⟨h1, h2⟩
      simp only [engine.opened_lanes_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (WP.spec_ok _).2 ⟨_, rfl, holds_ofFn h1 fun i => h2 i i.2 (by omega)⟩
  unfold engine.opened_lanes
  have hn' : n.val * geo.k.val ≤ 64 * 128 := Nat.mul_le_mul hn (by omega)
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 geo.m rfl as ⟨col, _, lc⟩
  unfold engine.opened_lanes_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) => s.2.1.val.length = g.M ∧
    Holds s.1.val ((polysOf g.M k L).flatMap fun Q => ofFn (toLanes g.κ Q)) ∧ s.1.val.length ≤ k * 128 ∧
    (s.2.2 = true ↔ ∀ i < k, FitsOn univ g.D₀ fun a => (L a).getD i 0)) _ _ _ _ (by simp)
    ⟨by simpa [hm] using lc, by simp [polysOf, Holds, nats], by simp, by simp⟩ ?_ ?_
  · rintro c it it' ⟨lanes, cl, fits⟩ hc e ⟨h1, h2, h3, h4⟩
    simp only [engine.opened_lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair] at *
    step with column c hc cl h1 as ⟨cl1, g1⟩
    obtain ⟨r1, r2⟩ := (hR geo g hg).1 cl1.deref _ (by rwa [deref_val])
    step with r2 geo.d (by omega) as ⟨b, hb⟩
    have flag : (if b = true then ok fits else ok false : Result Bool) = ok (b && fits) := by cases b <;> rfl
    simp only [flag, bind_tc_ok]
    step with r1 as ⟨v, hv⟩
    have lv : v.val.length = g.κ := by simpa using hv.length
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) lanes v.deref (by rw [deref_val]; omega) as ⟨l1, hl1⟩
    refine ⟨_, rfl, by simpa using g1.length, ?_, by simp [hl1]; omega, ?_⟩
    · simp only [hl1, deref_val, polysOf, List.range_succ, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton]
      exact h2.append (by rwa [lanes_through])
    · rw [Bool.and_eq_true, hb, h4, hd, Nat.forall_lt_succ_right, and_comm]
  · rintro it it' ⟨lanes, cl, fits⟩ e ⟨-, h2, -, h4⟩
    simp only [engine.opened_lanes_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (WP.spec_ok _).2 ⟨_, rfl, h2, h4⟩

variable [X : Streams] {O : Oracles} (hX : Draws X O) {g : Geometry} {α : Type} {w : Part g α} {y : Helper g}
theorem coin_loop {s : X.Stream} {f : ℕ → Fq} (h : Yields X s f) :
    engine.Helper.read_coin_loop ⟨0#usize, 16#usize⟩ s (Array.repeat 16#usize 0#u32) ⦃ a => IsCoin a fun c => f c ⦄ := by
  unfold engine.Helper.read_coin_loop
  refine index_loop _ (fun k (s : X.Stream × Array U32 16#usize) => Yields X s.1 (fun n => f (n + k)) ∧
    ∀ j < k, Is s.2.val[j]! (f j)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s1, a⟩ hj e ⟨h1, h2⟩
    have hj' : j.val < 16 := by simpa using hj
    simp only [engine.Helper.read_coin_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have draw := Yields.next (X := X) (s := s1) (f := f) (k := j.val) h1
    step with draw as ⟨v, s2, g1, g2⟩
    step as ⟨a', ha⟩
    refine ⟨_, rfl, g2, fun i hi => ?_⟩
    simp only [ha, Array.set_val_eq]
    rw [get_set (by simpa using hj')]
    split_ifs with c
    · simpa [c] using g1
    · exact h2 i (by omega)
  · rintro it it' ⟨s1, a⟩ e ⟨-, h2⟩
    simp only [engine.Helper.read_coin_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (WP.spec_ok _).2 ⟨_, rfl, holds_ofFn (by simp) fun i => h2 i (by simp)⟩
theorem coin_loop' {s : X.Stream} {f : ℕ → Fq} (h : Yields X s f) :
    engine.Helper.last_points_loop0 ⟨0#usize, 16#usize⟩ s (Array.repeat 16#usize 0#u32) ⦃ a => IsCoin a fun c => f c ⦄ := by
  unfold engine.Helper.last_points_loop0
  refine index_loop _ (fun k (s : X.Stream × Array U32 16#usize) => Yields X s.1 (fun n => f (n + k)) ∧
    ∀ j < k, Is s.2.val[j]! (f j)) _ _ _ _ (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s1, a⟩ hj e ⟨h1, h2⟩
    have hj' : j.val < 16 := by simpa using hj
    simp only [engine.Helper.last_points_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have draw := Yields.next (X := X) (s := s1) (f := f) (k := j.val) h1
    step with draw as ⟨v, s2, g1, g2⟩
    step as ⟨a', ha⟩
    refine ⟨_, rfl, g2, fun i hi => ?_⟩
    simp only [ha, Array.set_val_eq]
    rw [get_set (by simpa using hj')]
    split_ifs with c
    · simpa [c] using g1
    · exact h2 i (by omega)
  · rintro it it' ⟨s1, a⟩ e ⟨-, h2⟩
    simp only [engine.Helper.last_points_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (WP.spec_ok _).2 ⟨_, rfl, holds_ofFn (by simp) fun i => h2 i (by simp)⟩
include hX
theorem mac_spec (k : Array U8 32#usize) (rid : Array U8 64#usize) (i j : Usize) (s : U32) (dg : Array U8 64#usize) (hi : i.val < 2 ^ 32)
    (hj : j.val < 2 ^ 32) : engine.mac k rid (i, j) s dg ⦃ r => bytes r.val =
      ofFn (O.short (label "echo") [bytes k.val, bytes rid.val, le 4 i.val, le 4 j.val, le 4 s.val, bytes dg.val]) ⦄ := by
  have narrow (u : Usize) (h : u.val < 2 ^ 32) : (UScalar.cast .U32 u).val = u.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
  unfold engine.mac hash.short
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_mono (hX.short _ _ ⟨by simp [GyreHelped.Small, Array.make], by simp [GyreHelped.Small, Array.make]⟩) fun r hr => ?_
  rw [hr]
  simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, u32_to_le, narrow i hi, narrow j hj]
  congr 2
theorem absorb_spec (x : engine.Helper P) (b : Slice U8) (hb : Small b.val) : x.absorb I b ⦃ x' => ∃ a, x' = { x with dg := a } ∧
    bytes a.val = ofFn (O.digest (label "common") [bytes x.dg.val, bytes b.val]) ⦄ := by
  unfold engine.Helper.absorb hash.digest
  simp only [Std.lift, bind_tc_ok]
  refine WP.spec_bind (hX.digest _ _ ⟨by simp [GyreHelped.Small, Array.make], ?_⟩) fun r hr => (WP.spec_ok _).2 ⟨r, rfl, ?_⟩
  · simpa [GyreHelped.Small, Array.make] using hb
  · rw [hr]
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val]
    congr 2
theorem macs_spec (x : engine.Helper P) (s : U32) (hc : Core O w x) (hn : Named y x) : x.macs I s ⦃ v =>
    Strings v.val (ofFn fun j => if j = w.me then List.replicate 32 0 else y.mac O w w.me j s.val) ⦄ := by
  have := Wide.max
  obtain ⟨-, -, -, hM, -⟩ := hc.valid.bounds
  have hm := hc.m
  unfold engine.Helper.macs engine.Helper.macs_loop
  refine WP.spec_mono (push_loop _ (fun j a => ∀ h : j < g.M, bytes a.val =
    if (⟨j, h⟩ : Fin g.M) = w.me then List.replicate 32 0 else y.mac O w w.me ⟨j, h⟩ s.val) _ _ rfl ?_ ?_) ?_
  · intro j it it' o hj e ho
    simp only [engine.Helper.macs_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step as ⟨o', ho'⟩
      refine ⟨_, _, fun h => ?_, ho', rfl⟩
      rw [if_pos (Fin.ext (by simp only [← hc.id]; scalar_tac)), zero_mac]
    · obtain ⟨c1, c2⟩ := strings_get hc.keys ⟨j, by omega⟩
      step with vec_get x.keys j c1 as ⟨k, hk⟩
      step with mac_spec hX k x.rid x.id j s x.dg (by have := hc.id; have := w.me.2; omega) (by omega) as ⟨a, ha⟩
      step as ⟨o', ho'⟩
      refine ⟨_, _, fun h => ?_, ho', rfl⟩
      rw [if_neg fun c => by have := congrArg Fin.val c; have := hc.id; scalar_tac, ha, hk, c2, hn.rid, hn.dg, hc.id, Helper.mac, if_pos rfl]
  · intro it it' o e
    simp [engine.Helper.macs_loop.body, e]
  · rintro v ⟨h1, h2⟩
    refine List.ext_getElem (by simp [h1, hm]) fun i _ hi => ?_
    have hi' : i < g.M := by simpa using hi
    rw [List.getElem_map, List.getElem_ofFn, ← getElem!_pos v.val i (by omega)]
    exact h2 i (by omega) hi'
theorem test_macs_spec {t : Fin g.M → Bytes} (x : engine.Helper P) (macs : Slice (Array U8 32#usize)) (s : U32) (hc : Core O w x)
    (hn : Named y x) (ht : Strings macs.val (ofFn t)) : x.test_macs I macs s ⦃ r =>
      r = if ∀ i, i ≠ w.me → t i = y.mac O w i w.me s.val then .Ok () else .Err .Echo ⦄ := by
  have := Wide.max
  obtain ⟨-, -, -, hM, -⟩ := hc.valid.bounds
  have hm := hc.m
  have loop : engine.Helper.test_macs_loop ⟨0#usize, x.m⟩ x.id x.keys x.rid x.dg macs s true ⦃ b =>
      b = true ↔ ∀ i, i ≠ w.me → t i = y.mac O w i w.me s.val ⦄ := by
    unfold engine.Helper.test_macs_loop
    refine WP.spec_mono (all_loop _ (fun j => ∀ h : j < g.M, (⟨j, h⟩ : Fin g.M) ≠ w.me → t ⟨j, h⟩ = y.mac O w ⟨j, h⟩ w.me s.val)
      _ _ _ (by simp) ?_ ?_) ?_
    · intro j it it' b _ hj e
      have hj' : j.val < g.M := by omega
      simp only [engine.Helper.test_macs_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have ne : (⟨j, hj'⟩ : Fin g.M) ≠ w.me := fun c => by have := congrArg Fin.val c; have := hc.id; scalar_tac
        obtain ⟨c1, c2⟩ := strings_get hc.keys ⟨j, hj'⟩
        obtain ⟨d1, d2⟩ := strings_get ht ⟨j, hj'⟩
        step with slice_get macs j d1 as ⟨d, hd⟩
        simp only [Std.lift, bind_tc_ok]
        step with vec_get x.keys j c1 as ⟨k, hk⟩
        step with mac_spec hX k x.rid j x.id s x.dg (by omega) (by have := hc.id; have := w.me.2; omega) as ⟨a, ha⟩
        step with same_spec d.to_slice a.to_slice as ⟨z, hz⟩
        have e1 : bytes a.val = y.mac O w ⟨j, hj'⟩ w.me s.val := by
          rw [ha, hk, c2, hn.rid, hn.dg, hc.id, Helper.mac, if_neg ne]
        rw [to_slice_val, to_slice_val, ← bytes_inj, hd, d2, e1] at hz
        split
        · exact (WP.spec_ok _).2 ⟨_, rfl, fun h => ⟨h, fun _ _ => hz.1 ‹_›⟩, fun h => h.1⟩
        · exact (WP.spec_ok _).2 ⟨_, rfl, fun h => by simp at h, fun h => absurd (hz.2 (h.2 hj' ne)) ‹_›⟩
      · refine (WP.spec_ok _).2 ⟨_, rfl, fun h => ⟨h, fun _ c => absurd (Fin.ext ?_) c⟩, fun h => h.1⟩
        simp only [← hc.id]; scalar_tac
    · intro it it' o e
      simp [engine.Helper.test_macs_loop.body, e]
    · intro b hb
      rw [hb]
      exact ⟨fun h i => h.2 i (by simp) (by omega) i.2, fun h => ⟨rfl, fun j _ _ _ => h _⟩⟩
  unfold engine.Helper.test_macs
  step with loop as ⟨b, hb⟩
  split
  · rw [WP.spec_ok, if_pos (hb.1 ‹_›)]
  · rw [WP.spec_ok, if_neg fun c => ‹¬ _› (hb.2 c)]
/-- The lists of a coin, their tests and the coin. -/
theorem read_coin_spec (hR : Reads) (hC : Counts) {geo} (hg : IsGeometry geo g) {v : List Fq} (x : engine.Helper P) (b : Slice U8) (i : U32)
    (hc : Core O w x) (hv : Holds x.sent.val v) (hl : v.length = coinShares g.κ) (hb : Small b.val) :
    x.read_coin I geo b i ⦃ r x' => match readLists g.M v.length (bytes b.val) with
      | none => r = .Err .Malformed ∧ x' = x
      | some L => if L w.me ≠ v then r = .Err .Echo ∧ x' = x
        else if ∀ c < v.length, FitsOn univ g.D₀ fun a => (L a).getD c 0 then ∃ a c, r = .Ok c ∧ x' = { x with dg := a } ∧
          bytes a.val = ofFn (O.digest (label "common") [bytes x.dg.val, bytes b.val]) ∧
          IsCoin c fun k => O.values (label "coin") [bytes a.val, le 4 i.val,
            three ((polysOf g.M v.length L).flatMap fun Q => ofFn (toLanes g.κ Q))] k
        else r = .Err .Fit ∧ x' = x ⦄ := by
  have := Wide.max
  obtain ⟨hm, -, hk, hd⟩ := hg.sizes
  obtain ⟨hκ1, hκ, -, hM, -⟩ := hg.valid.bounds
  have h16 : coinShares g.κ ≤ 16 := by unfold coinShares; exact Nat.div_le_of_le_mul (by omega)
  unfold engine.Helper.read_coin
  step with ((hC 0#usize (by simp)).2 geo.k (by omega) (by omega)).1 as ⟨n, hn⟩
  rw [hk, ← hl] at hn
  step as ⟨r, hr⟩
  step with lists_whole r x.m n hr hc.m hM (by omega) as ⟨z, r2, hz⟩
  cases z with
  | Err e =>
    obtain ⟨rfl, h2⟩ := hz
    simp only [branch_Err, bind_tc_ok, residual_Err, ← hn, h2]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  | Ok a =>
    obtain ⟨L, rest, e1, e2, e3, e4⟩ := hz
    simp only [branch_Ok, bind_tc_ok]
    step with end_spec r2 e3 as ⟨z, hz⟩
    rw [hn] at e2 e4
    split_ifs at hz e4 with h0
    swap
    · simp only [hz, branch_Err, bind_tc_ok, residual_Err, e4]
      exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
    simp only [hz, branch_Ok, bind_tc_ok, e4]
    have la : a.val.length = g.M := by simpa using e1.length
    step with vec_get a x.id (by have := hc.id; have := w.me.2; omega) as ⟨u, hu⟩
    have hu' : Holds u.val (L w.me) := by rw [hu, hc.id]; exact e1.ofFn_get w.me
    step with vec_ne_holds u x.sent hu' hv as ⟨c, hc'⟩
    split
    · rw [WP.spec_ok]; simp only [WP.uncurry']; rw [if_pos (hc'.1 ‹_›)]; simp
    have own : ¬ L w.me ≠ v := fun h => ‹¬ _› (hc'.2 h)
    simp only [if_neg own]
    step with opened_lanes_spec hR hg a.deref n (by rwa [deref_val]) (by rwa [hn]) (by omega) as ⟨lanes, fits, f1, f2⟩
    rw [hn] at f1 f2
    split
    swap
    · rw [WP.spec_ok]; simp only [WP.uncurry']; rw [if_neg fun h => ‹¬ _› (f2.2 h)]; simp
    simp only [if_pos (f2.1 ‹_›)]
    refine WP.spec_bind (absorb_spec I hX x b hb) ?_
    rintro x1 ⟨d, rfl, hd'⟩
    simp only [Std.lift, bind_tc_ok]
    have ll : ((polysOf g.M v.length L).flatMap fun Q => ofFn (toLanes g.κ Q)).length ≤ 16 * 128 := by
      rw [← List.flatMap_map (f := fun Q => toLanes g.κ Q) (g := ofFn), lanes_length, List.length_map, polysOf, List.length_map,
        List.length_range, mul_comm]
      exact Nat.mul_le_mul (by omega) hκ
    step with bytes_of_spec lanes.deref (by rwa [deref_val]) (by unfold GyreHelped.Small; omega) as ⟨t, ht⟩
    have lt : t.val.length ≤ 3 * (16 * 128) := by rw [← bytes_length, ht, three_length]; omega
    unfold hash.stream
    refine WP.spec_bind (hX.stream _ _ ⟨by simp [GyreHelped.Small, Array.make], ?_⟩) fun s hs => ?_
    · simp [GyreHelped.Small, Array.make]; omega
    step with coin_loop hs as ⟨c, hc⟩
    refine ⟨d, c, rfl, rfl, hd', ?_⟩
    simp only [made, parts, List.map_cons, List.map_nil, to_slice_val, deref_val, ht, u32_to_le] at hc
    exact hc
end Refine.GyreHelpedBatch
