import Refine.GlazeLasting.Proof.Setup.Rows.Tables
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The rows that a prover commits to, and the hashes for its verifiers -/
noncomputable section
namespace Refine.GlazeLasting.Setup.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64 F)
open Refine.MoulinUnaided (secret_push secret_extend Stores RowsOf)
open MoulinUnaided.Ring (big)
open Trees (slot_lt sec_deref sec_mut sec_new arr_at vec_at)

variable [X : glaze_lasting.Ext] [Arith.Laws] [Streams.Laws]
theorem near_loop {R first} {S : RowsOf 1 8204} (hS : Stores R first S) (g : alloc.vec.Vec moulin_mpc.ring.int192.I192) (lg : g.val.length = 12)
    (small : ∀ x ∈ g.val, |big x| < 2 ^ 190) (n : Usize) (hn : n.val = 8192) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    setup.rows.Own.new_loop0 ⟨0#usize, params.TIE_LANES⟩ R g n v ⦃ r =>
      AreZ r.val ((g.val.map big).zipIdx.map fun (x, l) => (Draws.near x (S.mask 0 (.ofNat _ (8192 + l))) : ZQ)) ⦄ := by
  unfold setup.rows.Own.new_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val ((((g.val.map big).zipIdx).take k).map
    fun (x, l) => (Draws.near x (S.mask 0 (.ofNat _ (8192 + l))) : ZQ))) _ _ _ _ (by simp) (by simp [hv, AreZ.empty]) ?_ ?_
  · intro l it it' r hl e hr
    rw [lanes12] at hl
    have lr : r.val.length = l.val := by rw [hr.length]; simp; omega
    have := big32
    simp only [setup.rows.Own.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref]
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    refine spec_bind (MoulinUnaided.rows_mask hS (r := 0#usize) (k := i) (by decide) (by omega)) fun f hf => ?_
    refine spec_bind (Streams.Laws.near x hf (small _ (hx ▸ List.getElem_mem _))) fun y hy => ?_
    step as ⟨z, hz⟩
    refine spec_bind (secret_push _ r z (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', List.take_succ_eq_append_getElem (by simp; omega), List.map_append]
    refine hr.push (hz.congr ?_)
    have ei : (⟨i.val, by omega⟩ : Fin 8204) = .ofNat _ (8192 + (0 + l.val)) := Fin.ext (by simp; omega)
    rw [hy, List.getElem_zipIdx, List.getElem_map, ← hx, ei, show (⟨(0#usize).val, by decide⟩ : Fin 1) = 0 from rfl]
  · intro it it' r e hr
    simp only [setup.rows.Own.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes12, List.take_of_length_le (by simp [lg])] at hr⟩

omit [Arith.Laws] [Streams.Laws] in
theorem join_loop {low T} (h : IsTable low T) (lT : T.length = 685) {m : zeroize.Zeroizing (Std.Array zq.Zq 31#usize)} {M} (hm : IsCols m.val M)
    (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) : setup.rows.Own.new_loop1 ⟨0#usize, params.COLUMNS⟩ m low v ⦃ r => Columns r.val 686 31 (T ++ [M]) ⦄ := by
  unfold setup.rows.Own.new_loop1
  refine index_loop _ (fun k (v : alloc.vec.Vec zq.Zq) => Columns v.val 686 k (T ++ [M])) _ _ _ _ (by simp) (hv ▸ Columns.nil ..) ?_ ?_
  · intro c it it' v hc e hv
    rw [columns_val] at hc
    have := big32; have e1 := h.1; have e2 := h.2.1; have := hv.1
    simp only [setup.rows.Own.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref, arr_at m.val c (show c.val < (31#usize).val from hc),
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    rw [lT] at e1 e2
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [e1] at hi h2
    step with alloc.vec.Vec.index_Range_spec low.data ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ low.data.val.length; omega) as ⟨s, s1, s2⟩
    have s2 : s.val.length = 685 := by have : s.val.length = i2.val - i.val := s2; omega
    refine spec_bind (secret_extend _ (fun _ => rfl) v s (by omega)) fun v1 hv1 => spec_bind (secret_push _ v1 _ (by simp [hv1]; omega)) fun v2 hv2 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hv2, hv1, List.append_assoc]
    refine hv.push hc (by simp [s2]) fun r hr => ?_
    by_cases lt : r < 685
    · rw [List.getElem!_append_left _ _ _ (by omega), List.getElem!_append_left _ _ _ (by omega), s1, hi, ← lT]
      exact column_part h hc le_rfl (by rw [lT, h2, h1, Nat.succ_mul]) (by omega)
    · rw [List.getElem!_append_right _ _ _ (by omega), List.getElem!_append_right _ _ _ (by omega), s2, lT, show r - 685 = 0 by omega]
      exact hm.get' hc
  · intro it it' v e hv
    simp only [setup.rows.Own.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, columns_val ▸ hv⟩

omit X [Arith.Laws] [Streams.Laws] in
theorem laid {α : Type} (z : α) (a b c : List α) (la : a.length = 8192) (lb : b.length = 12) (lc : c.length = 12) :
    (((List.replicate 8220 z).setSlice! 0 a).setSlice! 8196 b).setSlice! 8208 c = a ++ List.replicate 4 z ++ b ++ c := by
  have e : List.replicate 8220 z = List.replicate 8192 z ++ (List.replicate 4 z ++ (List.replicate 12 z ++ List.replicate 12 z)) := by
    simp only [List.replicate_append_replicate]
  have put (x y y' w : List α) (h : y'.length = y.length) : (x ++ (y ++ w)).setSlice! x.length y' = x ++ (y' ++ w) := by
    simp [List.setSlice!, h, List.drop_append]
  have p1 := put [] (List.replicate 8192 z) a (List.replicate 4 z ++ (List.replicate 12 z ++ List.replicate 12 z)) (by rw [la, List.length_replicate])
  have p2 := put (a ++ List.replicate 4 z) (List.replicate 12 z) b (List.replicate 12 z) (by rw [lb, List.length_replicate])
  have p3 := put (a ++ List.replicate 4 z ++ b) (List.replicate 12 z) c [] (by rw [lc, List.length_replicate])
  simp only [List.nil_append, List.length_nil, List.length_append, la, lb, List.length_replicate, List.append_assoc, List.append_nil] at p1 p2 p3 ⊢
  rw [e, p1, p2, p3]

omit [Arith.Laws] [Streams.Laws] in
theorem pad_on [Streams.Wide] {p π l t v} (dg : Std.Array U8 64#usize) (x : Slice zq.Zq) (hp : PairsIs p π) (hl : Spells t l) (hx : AreZ x.val v) (few : v.length ≤ 2 ^ 24) :
    Runs (p.add_zero_q t (Array.make 1#usize [dg.to_slice]).to_slice x) (π.padQ l [bytes dg.val] v) fun r y => AreZ r.val y ∧ y.length = v.length := by
  have := Streams.Wide.add_zero_q (Array.make 1#usize [dg.to_slice]).to_slice x hp hl (by simp [Parts]) hx few
  rwa [show parts (Array.make 1#usize [dg.to_slice]).to_slice.val = [bytes dg.val] by simp [parts]] at this
variable {s : setup.shape.Shape} {a : Ask}
theorem own_law [Streams.Wide] [Code.Laws] {p π d key v R first} {S : RowsOf 1 8204} (dg) (tied : Slice zq.Zq) (hs : ShapeIs s a) (hp : Seats p π a) (hd : DrawsIs d key)
    (ht : AreZ tied.val v) (lv : v.length = 8192) (hS : Stores R first S) : Runs (setup.rows.Own.new s p d dg tied R)
      (Own.new π key (bytes dg.val) v fun l => S.mask 0 (.ofNat _ (8192 + l))) OwnIs := by
  unfold setup.rows.Own.new Own.new
  have := big32; have := width_val; have := columns_val; have lt := ht.length
  have ch : IsChain params.TIE 18 0 := by unfold params.TIE; exact ⟨rfl, MoulinUnaided.Ring.big_zero, by omega, by positivity⟩
  simp only [hs.1, sec_new, sec_mut, sec_deref, bind_tc_ok, uncurry_apply_pair, Std.lift, zeroize.Zeroizing.new,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  refine Runs.step (spec_mono (Streams.Wide.chain 0#usize params.TIE_LANES hd (spells "g" (by simp)) ch (by rw [lanes12]; omega)) fun g ⟨g1, g2⟩ => ?_)
  rw [lanes12] at g1
  refine Runs.step (spec_mono keyed_spec fun n hn => ?_)
  refine Runs.step (spec_mono (near_loop hS g (by simpa [Draws.chain] using congrArg List.length g1)
    (fun x hx => (g2 x hx).trans_lt (by decide +kernel)) n hn _ (with_capacity_val _)) fun y hy => ?_)
  rw [g1] at hy
  have ly : y.val.length = 12 := by rw [hy.length]; simp [Draws.chain]
  refine Runs.step (spec_mono rows_spec fun i hi => Runs.step ?_)
  step as ⟨i1, h1⟩
  refine Runs.step ?_
  step as ⟨i2, h2⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO i2 rfl) fun z ⟨z1, z2⟩ => ?_)
  have e2 : i2.val = 8220 := by rw [h2, h1, hi, width_val]
  have z2 : z.val.length = 8220 := e2 ▸ z2
  rw [e2] at z1
  refine Runs.step (spec_mono rows_spec fun i3 h3 => Runs.step ?_)
  step as ⟨k, hk⟩
  have hk : k.val = 8196 := by rw [hk, h3, width_val]
  refine Runs.step (spec_mono (alloc.vec.Vec.index_mut_RangeTo_spec z ⟨n⟩ (by show n.val ≤ z.val.length; omega)) fun ⟨s0, b0⟩ ⟨_, l0, e0⟩ => ?_)
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (core.slice.Slice.copy_from_slice.step_spec _ s0 tied (by rw [l0]; show n.val = tied.val.length; omega)) fun _ c0 => Runs.step ?_)
  rw [c0]
  step as ⟨i4, h4⟩
  have v0 := e0 tied
  refine Runs.step (spec_mono (alloc.vec.Vec.index_mut_Range_spec (b0 tied) ⟨k, i4⟩ (by scalar_tac) (by show i4.val ≤ (b0 tied).val.length; rw [v0]; simp; omega))
    fun ⟨s1, b1⟩ ⟨_, l1, e1⟩ => ?_)
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (core.slice.Slice.copy_from_slice.step_spec _ s1 y.deref (by rw [l1]; show i4.val - k.val = y.deref.val.length; rw [deref_val]; omega))
    fun _ c1 => Runs.step ?_)
  rw [c1]
  step as ⟨i5, h5⟩
  have v1 : (b1 y.deref).val = (b0 tied).val.setSlice! 8196 y.val := by rw [e1, hk, deref_val]; simp [alloc.vec.Vec.setSlice!]; rfl
  have lb1 : (b1 y.deref).val.length = 8220 := by rw [v1, v0]; simpa using z2
  refine Runs.step (spec_mono (alloc.vec.Vec.index_mut_RangeFrom_spec (b1 y.deref) ⟨i5⟩ (by show i5.val ≤ (b1 _).val.length; omega)) fun ⟨s2, b2⟩ ⟨_, l2, e2'⟩ => ?_)
  simp only [uncurry_apply_pair]
  have u0 := Streams.Laws.uniform_q 0#usize params.WIDTH hd (spells "M0" (by simp))
  rw [width_val] at u0
  refine Runs.bind u0 fun m0 M0 _ ⟨q1, q2⟩ => ?_
  have lq := q1.length
  refine Runs.step (spec_mono (core.slice.Slice.copy_from_slice.step_spec _ s2 m0.deref (by rw [l2]; show (b1 _).val.length - i5.val = m0.deref.val.length; rw [deref_val]; omega))
    fun _ c2 => ?_)
  rw [c2]
  have full (x : Std.Array zq.Zq 1#usize) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice zq.Zq)) x () =
    ok (x.to_slice, x.from_slice) := by
    unfold core.array.Array.index_mut
    show Std.bind (ok (x.to_slice, fun u : Slice zq.Zq => u)) _ = _
    simp
  rw [full, bind_tc_ok, uncurry_apply_pair]
  refine Runs.bind (pad_on (v := [0]) dg _ hp.1 (spells "glaze-lasting/mask-pad" (by simp)) (by simpa using AreZ.push AreZ.empty isZ_zero) (by simp))
    fun tot T _ ⟨t1, t2⟩ => ?_
  refine Runs.step (spec_mono free_spec fun fr hfr => ?_)
  have u1 := Streams.Laws.uniform_q 0#usize fr hd (spells "M" (by simp))
  rw [hfr] at u1
  refine Runs.bind u1 fun m M _ ⟨r1, r2⟩ => Runs.some ?_
  have lt' : tot.val.length = 1 := t1.length.trans t2
  rw [arr_at _ _ (by decide), bind_tc_ok, Array.from_slice, dif_pos (show tot.val.length = (1#usize).val from lt'), Array.from_val]
  refine spec_bind (Code.Laws.complete _ M _ _ (by rw [deref_val]; exact r1) (by omega) (t1.get! (i := 0) (by omega))) fun c hc => ?_
  have v2 : (b2 m0.deref).val = tied.val ++ List.replicate 4 zq.Zq.ZERO ++ y.val ++ m0.val := by
    rw [← laid _ _ _ _ (by omega) ly (by omega), ← z1, ← v0, ← v1, e2', deref_val, show i5.val = 8208 by omega]
  have all := ((ht.append (AreZ.replicate isZ_zero 4)).append hy).append q1
  have la := all.length
  rw [← v2, e2', List.length_setSlice!, lb1] at la
  refine spec_bind (Code.Laws.encode _ _ (by rw [deref_val, v2]; exact all) (by omega)) fun low hlow => ?_
  have le := Code.encode_length _ ▸ hlow.1
  rw [← la, show (8220 + 11) / 12 = 685 from rfl] at le
  have le := hlow.1.symm.trans le
  step with places_spec hs as ⟨cnt, hcnt⟩
  step as ⟨i7, _⟩
  refine spec_bind (join_loop (m := ⟨c⟩) hlow le hc _ (with_capacity_val _)) fun data hdata => (spec_ok _).2 ?_
  have lT (E : List Cols) (h : E.length = 685) : (E ++ [Code.complete M T[0]!]).length = 686 := by rw [List.length_append, h]; rfl
  exact ⟨hy, hy.length.symm.trans ly, Columns.table (hcnt ▸ hdata) ((lT _ le).trans hcnt.symm), lT _ le⟩

omit [Arith.Laws] in
theorem hashes_law [Trees.Laws] (w : Words64) {p π K} (step dg) (k : Slice (Std.Array zq.Zq 31#usize)) (fit : a.Fits) (hp : Seats p π a) (hk : List.Forall₂ IsCols k.val K)
    (lK : K.length = a.N - 1) : setup.rows.hashes p step dg k ⦃ r => Glaze.text r = Setup.hashes a π (bytes dg.val) step.val K ⦄ := by
  unfold setup.rows.hashes setup.rows.hashes_loop
  obtain ⟨-, -, n4, n32⟩ := fit
  have := big32; have lk := hk.length_eq
  have ls : π.set.length = a.N := by rw [hp.2, List.length_range]
  have pl : π.place < a.N := ls ▸ hp.1.2.2.2.2.1
  have ep : p.place.val = π.place := by rw [hp.1.1]
  have lo : (a.others π.place).length = a.N - 1 := by simp [Ask.others, List.length_erase, pl]
  refine spec_bind (Pₘ := fun r => r.val = 96) (by unfold setup.shape.HASHED; have := tag_val; step*) fun h96 e96 => ?_
  step as ⟨i, _⟩
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => r.val.length = 96 * j ∧ Glaze.text r =
    (((a.others π.place).zip K).take j).flatMap fun (h, t) => π.hand h step.val (bytes dg.val) (Trees.sums (bytes dg.val) π.place h [t])) _ _ _ _ (by simp)
    ⟨by simp, by simp [Glaze.text]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2⟩
    have hj : j.val < a.N - 1 := by simpa [lk, lK] using hj
    simp only [setup.rows.hashes_loop.body, e, bind_tc_ok, uncurry_apply_pair, Std.lift, setup.rows.partner, LawfulMonad.bind_assoc]
    have cb (b : Bool) : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by cases b <;> simp
    have cj := cb (decide (j ≥ p.place))
    have cj : (UScalar.cast_fromBool .Usize (decide (j ≥ p.place))).val = if π.place ≤ j.val then 1 else 0 := by
      rw [cj, ← ep]; exact if_congr (by simp) rfl rfl
    step as ⟨h, hh⟩
    · split at cj <;> omega
    have eh : (a.others π.place)[j.val]'(by omega) = h.val := by
      simp only [Ask.others, List.erase_range, List.getElem_append, List.getElem_range, List.getElem_range', List.length_range]; split_ifs at cj ⊢ <;> omega
    step as ⟨i1, h1⟩
    step as ⟨t, t1, _⟩
    have ht : List.Forall₂ IsCols t.val [K[j.val]] := by
      rw [t1, List.slice, show i1.val - j.val = 1 by omega, List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
      exact .cons (List.Forall₂.get hk (by omega) (by omega)) .nil
    refine spec_bind (Trees.Laws.hash _ p.place h t _ (by simp) ht (by simp)) fun x hx => ?_
    refine spec_bind (Streams.Laws.hand h step _ _ r hp.1 (by split at cj <;> omega) (by simp) (by simp) (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length ho
      simp only [Glaze.text, bytes_length, List.length_append, Pairs.hand, Pairs.tag, Trees.read_length, to_slice_val, Array.length_eq] at this
      have : (64#usize).val = 64 := rfl
      omega
    · rw [ho, r2, List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append, List.flatMap_singleton, List.getElem_zip, eh, to_slice_val, to_slice_val, hx,
        to_slice_val, ep]
  · rintro it it' r e ⟨r1, r2⟩
    simp only [setup.rows.hashes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at r2⟩
end Refine.GlazeLasting.Setup.Rows
