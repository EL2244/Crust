import Refine.GlazeProof.Proof.SystemSums
import Refine.GlazeProof.Proof.SystemPairs
/-! # relation::system builds the constraints of the specification -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical

variable {l : relation.Layout}

theorem word_at (a : Array Usize 10#usize) (x : List ℕ) (h : nats a.val = x) (i : Usize) (hi : i.val < 10) :
    Array.index_usize a i ⦃ y => y.val = x.getD i.val 0 ⦄ := by
  have len : a.val.length = 10 := by simp
  step as ⟨y, hy⟩
  rw [← h, hy]
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]

theorem digit_rows_is (hl : LayoutIs l) (par : alloc.vec.Vec lppc.Parallel) (Ps) (h : List.Forall₂ ParallelIs par.val Ps)
    {block : Usize} {a : ℕ} (hb : Blk block a) (N : ℕ) (hN : [68, 1, 8, 25, 4, 2, 2, 2, 17, 17].getD block.val 0 = N)
    (hi : a + N ≤ 146) (cap : Ps.length ≤ 200) : relation.digit_rows l par block ⦃ v =>
      List.Forall₂ ParallelIs v.val (Ps ++ (List.range N).map fun r v => isDigit (v (a + r))) ⦄ := by
  unfold relation.digit_rows relation.digit_rows_loop
  step with word_at _ _ hl.count block hb.1 as ⟨n, hn⟩
  refine append_loop ParallelIs _ _ _ N (hn.trans hN) _ _ h (by omega) ?_ ?_
  · intro r it it' v hr e hv
    simp only [relation.digit_rows_loop.body, e, bind_tc_ok]
    step with word_at _ _ hl.first block hb.1 as ⟨x, hx⟩
    rw [hb.2] at hx
    step as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, _, rfl, hv1, by omega, by rw [hy, hx]⟩
  · intro it it' v e
    simp [relation.digit_rows_loop.body, e]

theorem bit_rows_is (hl : LayoutIs l) (par : alloc.vec.Vec lppc.Parallel) (Ps) (h : List.Forall₂ ParallelIs par.val Ps)
    {block : Usize} {a : ℕ} (hb : Blk block a) (N : ℕ) (hN : [68, 1, 8, 25, 4, 2, 2, 2, 17, 17].getD block.val 0 = N)
    (hi : a + N ≤ 146) (cap : Ps.length ≤ 200) : relation.bit_rows l par block ⦃ v =>
      List.Forall₂ ParallelIs v.val (Ps ++ (List.range N).map fun r v => v (a + r) * (v (a + r) - 1)) ⦄ := by
  unfold relation.bit_rows relation.bit_rows_loop
  step with word_at _ _ hl.count block hb.1 as ⟨n, hn⟩
  refine append_loop ParallelIs _ _ _ N (hn.trans hN) _ _ h (by omega) ?_ ?_
  · intro r it it' v hr e hv
    simp only [relation.bit_rows_loop.body, e, bind_tc_ok]
    step with word_at _ _ hl.first block hb.1 as ⟨x, hx⟩
    rw [hb.2] at hx
    step as ⟨y, hy⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, _, rfl, hv1, by omega, by rw [hy, hx]⟩
  · intro it it' v e
    simp [relation.bit_rows_loop.body, e]

theorem parallels_is (hl : LayoutIs l) : relation.parallels l ⦃ v => List.Forall₂ ParallelIs v.val parallels ⦄ := by
  unfold relation.parallels relation.parallels_loop
  step with digit_rows_is hl (alloc.vec.Vec.new _) [] (by simp) blkAD 68 (by simp [relation.AD]) (by omega) (by simp) as ⟨p1, h1⟩
  step with digit_rows_is hl _ _ h1 blkKD 25 (by simp [relation.KD]) (by omega) (by simp) as ⟨p2, h2⟩
  step with digit_rows_is hl _ _ h2 blkDIGITS 4 (by simp [relation.DIGITS]) (by omega) (by simp) as ⟨p3, h3⟩
  step with bit_rows_is hl _ _ h3 blkJB 2 (by simp [relation.JB]) (by omega) (by simp) as ⟨p4, h4⟩
  step with bit_rows_is hl _ _ h4 blkJT 2 (by simp [relation.JT]) (by omega) (by simp) as ⟨p5, h5⟩
  step with word_at _ _ hl.count _ blkHB.1 as ⟨n, hn⟩
  refine spec_mono (append_loop ParallelIs _ (fun r v => v (110 + r) * (1 - v (108 + r))) _ 2 (by rw [hn]; simp [relation.HB]) _ _ h5
    (by simp) ?_ ?_) fun v hv => ?_
  · intro r it it' v hr e hv
    simp only [relation.parallels_loop.body, e, bind_tc_ok]
    step with word_at _ _ hl.first _ blkHB.1 as ⟨x, hx⟩
    rw [blkHB.2] at hx
    step as ⟨y, hy⟩
    step with word_at _ _ hl.first _ blkJT.1 as ⟨z, hz⟩
    rw [blkJT.2] at hz
    step as ⟨w, hw⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, _, rfl, hv1, by omega, by omega, by rw [hy, hx, hw, hz]⟩
  · intro it it' v e
    simp [relation.parallels_loop.body, e]
  · convert hv using 1
    simp only [parallels, List.map_append, List.range'_eq_map_range, List.map_map, List.nil_append, List.append_assoc]
    rfl

theorem snoc {α β : Type} {Is : α → β → Prop} {v w : List α} {Gs : List β} {g : α} {G : β} (h : List.Forall₂ Is v Gs)
    (e : w = v ++ [g]) (hg : Is g G) : List.Forall₂ Is w (Gs ++ [G]) := e ▸ List.rel_append h (.cons hg .nil)

theorem fps_get (a : Array field.Fp 4#usize) (j : ℕ) (hj : j < a.val.length) : (a.val.map fp).getD j 0 = fp a.val[j] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem push_is {v : alloc.vec.Vec lppc.Global} {Gs g G} (h1 : List.Forall₂ GlobalIs v.val Gs) (h2 : Gs.length < 4096)
    (h3 : GlobalIs g G) : alloc.vec.Vec.push v g ⦃ w => List.Forall₂ GlobalIs w.val (Gs ++ [G]) ⦄ := by
  have := h1.length_eq
  step as ⟨w, hw⟩
  exact snoc h1 hw h3

variable {gl : alloc.vec.Vec lppc.Global} {Gs : List Global}
theorem keys_are (h : LayoutIs l) (hg : List.Forall₂ GlobalIs gl.val Gs) (cap : Gs.length ≤ 1000) :
    relation.key_constraints l gl ⦃ v => List.Forall₂ GlobalIs v.val (Gs ++ (List.range 128).map fun t => ⟨fun r => r.one (key t) -
      if t = 0 then r.digits keyDigit 0 5 else r.digits keyDigit (5 + 3 * (t - 1)) 3, 0⟩) ⦄ := by
  refine append_loop GlobalIs _ _ _ 128 vNK _ _ hg (by omega) ?_ ?_
  · intro t it it' v ht e hv
    simp only [relation.key_constraints_loop.body, e, bind_tc_ok]
    step with kappa_digits_is h t ht as ⟨g, hg⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, g, rfl, hv1, hg⟩
  · intro it it' v e
    simp [relation.key_constraints_loop.body, e]

theorem products_are (h : LayoutIs l) (hg : List.Forall₂ GlobalIs gl.val Gs) (cap : Gs.length ≤ 1000) (c : Array I8 256#usize) :
    relation.product_constraints l gl c ⦃ v => List.Forall₂ GlobalIs v.val (Gs ++ (List.range 256).map fun t =>
      ⟨fun r => r.one (vecK t) - ∑ m ∈ range 256, turned (ints c.val) m t * r.kappa m, 0⟩) ⦄ := by
  unfold relation.product_constraints
  step with kappa_c_has c as ⟨kc, hkc⟩
  have lkc : kc.val.length = 256 := by simpa using hkc.length_eq
  refine append_loop GlobalIs _ _ _ 256 rfl _ _ hg (by omega) ?_ ?_
  · intro t it it' v ht e hv
    simp only [relation.product_constraints_loop.body, e, bind_tc_ok]
    step as ⟨row, er⟩
    have hr : RowIs row (coefficient (ints c.val) t.val) := by
      have := List.forall₂_iff_get.1 hkc |>.2 t.val (by omega) (by simpa using ht)
      rw [er]; simpa using this
    step with product_is h row _ t ht hr as ⟨g, hg⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, g, rfl, hv1, hg⟩
  · intro it it' v e
    simp [relation.product_constraints_loop.body, e]

theorem rotations_are (h : LayoutIs l) (hg : List.Forall₂ GlobalIs gl.val Gs) (cap : Gs.length ≤ 1000) (rot : Slice I16)
    (hr : rot.val.length = 257 * 257) : relation.rotation_constraints l gl rot ⦃ v => List.Forall₂ GlobalIs v.val
      (Gs ++ (List.range 257).map fun t =>
        ⟨fun r => r.one (vecF t) - ∑ i ∈ range 257, (ints rot.val).getD (257 * t + i) 0 * r.a i, 0⟩) ⦄ := by
  refine append_loop GlobalIs _ _ _ 257 rfl _ _ hg (by omega) ?_ ?_
  · intro t it it' v ht e hv
    simp only [relation.rotation_constraints_loop.body, e, bind_tc_ok]
    step with rotated_is h _ hr t ht as ⟨g, hg⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, g, rfl, hv1, hg⟩
  · intro it it' v e
    simp [relation.rotation_constraints_loop.body, e]

theorem links_are (h : LayoutIs l) (hg : List.Forall₂ GlobalIs gl.val Gs) (cap : Gs.length ≤ 1000) (a b : Array field.Fp 4#usize)
    (ca : ∀ w ∈ a.val, Canon w) (cb : ∀ w ∈ b.val, Canon w) : relation.link_constraints l gl a b ⦃ v =>
      List.Forall₂ GlobalIs v.val (Gs ++ (List.range 4).map fun j => ⟨fun r => r.one (tail (3 + j)) +
        (a.val.map fp).getD j 0 * r.one (tail 2), (b.val.map fp).getD j 0⟩) ⦄ := by
  refine append_loop GlobalIs _ _ _ 4 rfl _ _ hg (by omega) ?_ ?_
  · intro j it it' v hj e hv
    have l1 : a.val.length = 4 := by simp
    have l2 : b.val.length = 4 := by simp
    simp only [relation.link_constraints_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with link_is h j hj x y (ca _ (hx ▸ List.getElem_mem _)) (cb _ (hy ▸ List.getElem_mem _)) as ⟨g, hg⟩
    step as ⟨v1, hv1⟩
    exact ⟨v1, g, rfl, hv1, by rw [fps_get _ _ (by omega), fps_get _ _ (by omega), ← hx, ← hy]; exact hg⟩
  · intro it it' v e
    simp [relation.link_constraints_loop.body, e]

theorem GlobalIs.same {g : lppc.Global} {φ ψ : Reading → F} {τ : F} (h : GlobalIs g ⟨φ, τ⟩) (e : ∀ r, φ r = ψ r) :
    GlobalIs g ⟨ψ, τ⟩ := ⟨h.1, h.2.1, h.2.2.1, fun r => (h.2.2.2 r).trans (e r)⟩

theorem square_spec (x : U64) (hx : x.val < 2 ^ 16) :
    (UScalar.hcast .I64 x * UScalar.hcast .I64 x : Result I64) ⦃ y => y.val = x.val ^ 2 ⦄ := by
  have hc : (UScalar.hcast .I64 x).val = x.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  have bb : (x.val : ℤ) * x.val < 2 ^ 32 := by
    have : x.val * x.val < 2 ^ 32 := by nlinarith
    exact_mod_cast this
  have b0 : 0 ≤ (x.val : ℤ) * x.val := by positivity
  step as ⟨y, hy⟩
  rw [hy, hc, sq]

theorem new_is (h : LayoutIs l) {par : alloc.vec.Vec lppc.Parallel} (hpar : List.Forall₂ ParallelIs par.val parallels) {s : Input}
    (all : List.Forall₂ GlobalIs gl.val (globals s)) : lppc.System.new l.s l.rows par gl ⦃ y => SystemIs y s ⦄ := by
  have len := all.length_eq
  rw [globals_length] at len
  refine spec_mono (system_new_spec l.s l.rows par gl (by omega) fun g hg => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have := List.forall₂_iff_get.1 all |>.2 i hi (by rw [globals_length]; omega)
    exact ⟨this.1, this.2.1⟩
  · rintro y ⟨y1, y2, y3, y4, y5, y6⟩
    exact ⟨y1 ▸ h.s, y2 ▸ h.rows, y3 ▸ hpar, y4 ▸ all, y4 ▸ y5, y6⟩

theorem shift_at (a : Array U8 2#usize) (i : Usize) (hi : i.val < 2) :
    Array.index_usize a i ⦃ y => (nats a.val).getD i.val 0 = y.val ⦄ := by
  have len : a.val.length = 2 := by simp
  step as ⟨y, hy⟩
  rw [hy]
  simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]

@[step] theorem system_spec (l : relation.Layout) (h : LayoutIs l) (st : relation.Statement) (hs : InputOk st)
    (hw : WellFormed (input st)) : relation.system l st ⦃ sys => SystemIs sys (input st) ⦄ := by
  obtain ⟨-, w2, w3, w4, -, w6, -⟩ := hw
  replace w2 : st.rotation.val.length = 257 * 257 := by simpa [input] using w2
  replace w6 : st.b_scaled.val < 2 ^ 16 := w6
  have c := hs.1
  simp only [List.mem_append, List.mem_cons] at c
  have c1 : Canon st.sent := c _ (.inr (.inl rfl))
  have c2 : Canon st.half_b2 := c _ (.inr (.inr (.inl rfl)))
  have c3 : ∀ w ∈ st.link_challenge.val, Canon w := fun w hw => c w (.inl (.inl (.inl hw)))
  have c4 : ∀ w ∈ st.links.val, Canon w := fun w hw => c w (.inl (.inl (.inr hw)))
  have ix : relation.INDEX.val = 0 := by simp [relation.INDEX]
  unfold relation.system
  step with parallels_is h as ⟨par, hpar⟩
  step with keys_are (Gs := []) (gl := alloc.vec.Vec.new _) h (by simp) (by simp) as ⟨gl, h0⟩
  step with norm_is h as ⟨g, hg⟩
  step with push_is h0 (by simp) hg as ⟨gl1, h1⟩
  step with one_hot_is h blkJB (by omega) as ⟨g, hg⟩
  step with push_is h1 (by simp) hg as ⟨gl2, h2⟩
  step with shift_at st.shifts 0#usize (by simp) as ⟨s0, e0⟩
  replace e0 : (input st).shifts.getD 0 0 = s0.val := e0
  step with shifted_is h blkJB (by omega) s0 (e0 ▸ w3) _ 0 ix (by omega) as ⟨g, hg⟩
  step with push_is h2 (by simp) hg as ⟨gl3, h3⟩
  step with one_hot_is h blkJT (by omega) as ⟨g, hg⟩
  step with push_is h3 (by simp) hg as ⟨gl4, h4⟩
  step with shift_at st.shifts 1#usize (by simp) as ⟨s1, e1⟩
  replace e1 : (input st).shifts.getD 1 0 = s1.val := e1
  step as ⟨i2, hi2⟩
  step with shifted_is h blkJT (by omega) s1 (e1 ▸ w4) i2 1 (by rw [hi2, ix]) (by omega) as ⟨g, hg⟩
  step with push_is h4 (by simp) hg as ⟨gl5, h5⟩
  step with top_part_is h as ⟨g, hg⟩
  step with push_is h5 (by simp) hg as ⟨gl6, h6⟩
  step with neg_spec _ one_canon as ⟨f, cf, ef⟩
  step with plan_has l as ⟨dp, p0, p1, p2⟩
  step with within_is h st.low f cf _ 8 p1 (by omega) as ⟨g, hg⟩
  replace hg := hg.same (ψ := fun r => r.one (vecK 257) - r.shellEnd (nats st.low.val) - r.digits digit 8 4)
    fun r => by rw [ef, one_fp]; ring
  step with push_is h6 (by simp) hg as ⟨gl7, h7⟩
  step with plan_has l as ⟨dp, p0, p1, p2, p3⟩
  step with within_is h st.high _ one_canon _ 12 p2 (by omega) as ⟨g, hg⟩
  replace hg := hg.same (ψ := fun r => r.shellEnd (nats st.high.val) - r.one (vecK 257) - r.digits digit 12 4)
    fun r => by rw [one_fp]; ring
  step with push_is h7 (by simp) hg as ⟨gl8, h8⟩
  step with products_are h h8 (by simp) st.challenge as ⟨gl9, h9⟩
  step with varsigma_is h as ⟨g, hg⟩
  step with push_is h9 (by simp) hg as ⟨gl10, h10⟩
  simp only [lift, bind_tc_ok]
  step with square_spec _ w6 as ⟨b2, hb2⟩
  step with pad_low_is h b2 _ hb2 w6 as ⟨g, hg⟩
  step with push_is h10 (by simp) hg as ⟨gl11, h11⟩
  step with pad_high_is h b2 _ hb2 w6 as ⟨g, hg⟩
  step with push_is h11 (by simp) hg as ⟨gl12, h12⟩
  step with rotations_are h h12 (by simp) _ w2 as ⟨gl13, h13⟩
  step with cut_is h as ⟨g, hg⟩
  step with push_is h13 (by simp) hg as ⟨gl14, h14⟩
  step with top_of_cut_is h as ⟨g, hg⟩
  step with push_is h14 (by simp) hg as ⟨gl15, h15⟩
  step with score_is h st.multiplier st.sent st.half_b2 c1 c2 as ⟨g, hg⟩
  step with push_is h15 (by simp) hg as ⟨gl16, h16⟩
  step with links_are h h16 (by simp) _ _ c3 c4 as ⟨gl17, h17⟩
  refine new_is h hpar ?_
  rw [← e0, ← e1] at h17
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h17
  simp only [globals, List.append_assoc, List.cons_append, List.nil_append]
  exact h17

@[step] theorem challenges_spec (sys : lppc.System) (s : Input) (h : SystemIs sys s) :
    lppc.System.challenges sys ⦃ n => n.val = 762 ⦄ := by
  unfold lppc.System.challenges
  have a := h.parallel.length_eq
  have b := h.global.length_eq
  rw [parallels_length] at a
  rw [globals_length] at b
  step as ⟨n, hn⟩
  simp at hn; omega

end Refine.Glaze.Argument
