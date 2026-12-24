import Refine.GlazeSamples.Proof.Transfers.Strings
import Refine.GlazeSamples.Proof.Transfers.Leaves
/-! # The chooser of a run -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (Words64 strs)
open GlazeJoined (cut)
open Trees (Grown)

theorem strs_at {N} {l : List (Std.Array U8 N)} {y : List Bytes} (h : strs l = y) {i : ℕ} (hi : i < l.length) : bytes l[i]!.val = y[i]! := by
  rw [← h, getElem!_pos l i hi]; simp [strs, hi]
theorem strs_len {N} {l : List (Std.Array U8 N)} {w n b} (h : strs l = cut w n b) : l.length = n := by simpa [strs, cut] using congrArg List.length h
theorem times_zero (t : Bits) : times t 0 = 0 := by simp [times, iter_eq]
theorem ones8 : ∀ e < 8, bit (255#u8).val e = 1 := by decide
variable [X : Ext] [L : Sponges.Laws] {O : Grown} [G : Trees.Grows O]
theorem grow_spec (w : Words64) {r ρ} (h : RunIs r ρ) (roots s : Slice U8) (hr : roots.val.length = 864) (hs : s.val.length = 64 * 216) :
    setup.transfers.Chooser.grow r roots s ⦃ x => let y := ρ.grow O (bytes roots.val) (bytes s.val)
      ChooserIs x.1 y.1 ∧ bytes x.2.val = y.2 ∧ x.2.val.length = 17280 + 26 * ρ.size ⦄ := by
  have := size_le ρ; have := usize_big; have sz := h.size; have dv := depth_val; have bv := base_val
  unfold setup.transfers.Chooser.grow
  step with nodes_spec roots (n := 27) hr as ⟨z, hz⟩
  have lz := strs_len hz
  step with twins_spec s params.BASE (by show _ ≤ s.val.length; omega) as ⟨t, ht⟩
  have lt : t.val.val.length = 216 := by simpa [cut, bv] using congrArg List.length ht
  simp only [zd, sn, bind_tc_ok]
  refine spec_bind (G.grow _ _ setup.transfers.DEPTH _ _ h.trees (by omega) (by omega) (by simp [lz]) (by simp [lz, lt, dv])) fun g ⟨g1, g2⟩ => ?_
  simp only [deref_val, Slice.length, lz, dv, hz, ht, bv] at g1 g2
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have : i3.val * r.size.val = 26 * r.size.val := by rw [h3, h2]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine spec_bind (extend_spec _ _ (by simp)) fun out ho => ?_
  have : params.BASE.val * r.size.val = 216 * r.size.val := by rw [bv]
  step as ⟨i6, h6⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨cols, hc⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨ch, hch⟩
  step as ⟨n, hn⟩
  obtain ⟨sum, hsum⟩ : ∃ sum : ℕ → ℕ → Bits, sum = fun τ => ρ.spread τ (O.leaves ρ.names 8 τ (cut 32 27 (bytes roots.val))[τ]!) 0 := ⟨_, rfl⟩
  have whole : ρ.grow O (bytes roots.val) (bytes s.val) = (⟨ρ, sum 0 8, fun c => sum (c / 8) (c % 8)⟩, bytes g.val.val ++
    (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8)) := by simp only [Run.grow, hsum, g1]
  rw [whole]
  set head := bytes g.val.val with g1
  set F := fun τ => if τ = 0 then [] else bytesOf ρ.size (sum τ 8 + sum 0 8) with hF
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8 => bytes x.1.val = head ++ (List.range 27).flatMap F ∧
    Cols x.2.1.val 216 ρ.size (fun c => sum (c / 8) (c % 8)) ∧ x.2.2.val.length = ρ.size ∧ Has x.2.2.val (sum 0 8)) ?_ ?_
  · unfold setup.transfers.Chooser.grow_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec U8 × alloc.vec.Vec U8) => bytes x.1.val = head ++ (List.range k).flatMap F ∧
      x.1.val.length ≤ 17280 + 90 * k ∧ Cols x.2.1.val 216 ρ.size (fun c => if c < 8 * k then sum (c / 8) (c % 8) else 0) ∧ x.2.2.val.length = ρ.size ∧
      (0 < k → Has x.2.2.val (sum 0 8))) _ _ _ _ (by simp)
      ⟨by simp [ho, g1], by simp [ho, g2], by rw [hc, h6, bv, sz]; exact (cols_zero ..).congr fun c _ => by simp, by simp [hch, sz], by simp⟩ ?_ ?_
    · rintro b it it' ⟨o, c, u⟩ hb e ⟨a1, a2, a3, a4, a5⟩
      dsimp only at a1 a2 a3 a4 a5
      simp only [setup.transfers.Chooser.grow_loop.body, e, bind_tc_ok, zd, sd, sm, lift]
      step with vec_at z.val b (by omega) as ⟨root, hroot⟩
      step with G.leaves _ _ setup.transfers.DEPTH b root h.trees (by omega) (by omega) (by omega) as ⟨lv, l1, l2⟩
      rw [dv] at l1 l2
      refine spec_bind (spread_spec w h b _ 0#u16 (by omega) (by rw [deref_val, l2]; rfl)) fun nine hn9 => ?_
      rw [deref_val, l1, hroot, strs_at hz (by omega)] at hn9
      replace hn9 : Cols nine.val 9 ρ.size (sum b.val) := by rw [hsum]; exact hn9
      have l9 := hn9.1; have lc := a3.1
      step as ⟨j, hj⟩
      rw [dv] at hj
      have up : j.val * r.size.val + 8 * r.size.val ≤ 216 * r.size.val := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      step as ⟨j1, e1⟩
      step as ⟨j2, e2⟩
      step as ⟨j3, e3⟩
      have : j3.val * r.size.val = j.val * r.size.val + 8 * r.size.val := by rw [e3, dv, e2, hj]; ring
      step as ⟨j4, e4⟩
      step with vec_range_mut c j1 j4 (by omega) as ⟨p, back, _, lp, hback⟩
      have : setup.transfers.DEPTH.val * r.size.val = 8 * r.size.val := by rw [dv]
      step as ⟨j5, e5⟩
      step with vec_to nine j5 (by omega) as ⟨q, hq⟩
      step with copied _ copy_ok p q (by simp [hq]; omega) as ⟨q', hq'⟩
      have put : Cols (back q').val 216 ρ.size fun c => if c < 8 * (b.val + 1) then sum (c / 8) (c % 8) else 0 := by
        rw [hback, hq', hq, e1, hj, sz, show j5.val = 8 * ρ.size by omega]
        exact a3.tree hn9 (fun _ _ => rfl) (by omega)
      have last := hn9.last
      by_cases first : b = 0#usize
      · subst first
        simp only [if_true, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
        step as ⟨j6, e6⟩
        step with vec_from nine j6 (by omega) as ⟨y, hy⟩
        rw [show j6.val = 8 * ρ.size by omega] at hy
        refine spec_bind (copied _ copy_ok _ y (by rw [hy, last.1]; exact a4)) fun y' hy' => (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, put, ?_, fun _ => ?_⟩
        · rw [flat_succ, ← List.append_assoc, ← a1]; simp [hF]
        · rw [vec_mk_val, hy', hy, last.1]
        · rw [vec_mk_val, hy', hy]; exact last.2
      · have pos : 0 < b.val := Nat.pos_of_ne_zero fun q => first (UScalar.eq_of_val_eq q)
        simp only [if_neg first, Std.uncurry_apply_pair]
        step as ⟨j6, e6⟩
        step with vec_from_mut nine j6 (by omega) as ⟨y, back', hy, hback'⟩
        have e8 : j6.val = 8 * ρ.size := by omega
        rw [e8] at hy
        refine spec_bind (add_spec (y := sum 0 8) y _ 255#u8 (hy ▸ last.2) (by rw [deref_val]; exact a5 pos) (by rw [hy, last.1, deref_val, a4]) ones8) fun y' ⟨y1, y2⟩ => ?_
        have ly : y'.val.length = ρ.size := by rw [y1, hy, last.1]
        step as ⟨j7, e7⟩
        step with vec_from (back' y') j7 (by simp [hback']; omega) as ⟨f, hf⟩
        have ef : f.val = y'.val := by
          rw [hf, hback', show j7.val = j6.val by omega]
          simp only [List.setSlice!, show min y'.val.length (nine.val.length - j6.val) = y'.val.length by omega, List.take_length]
          rw [List.drop_of_length_le (l := nine.val) (by omega), List.append_nil, List.drop_left' (by simp; omega)]
        step with extend_spec o f (by rw [ef]; omega) as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_, by simp [ho', ef]; omega, put, a4, fun _ => a5 pos⟩
        rw [ho', bytes_append, a1, flat_succ, List.append_assoc, ef, y2.bytes, ly, one_smul, hF]
        simp only [if_neg pos.ne']
    · rintro it it' ⟨o, c, u⟩ e ⟨a1, -, a3, a4, a5⟩
      simp only [setup.transfers.Chooser.grow_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, hn ▸ a1, a3.congr fun c hc => if_pos (by omega), a4, a5 (by omega)⟩
  rintro ⟨o, c, u⟩ ⟨a1, a3, a4, a5⟩
  have e : (List.range 27).flatMap F = (List.range' 1 26).flatMap fun τ => bytesOf ρ.size (sum τ 8 + sum 0 8) := by
    rw [show List.range 27 = 0 :: List.range' 1 26 from rfl, List.flatMap_cons]
    exact List.flatMap_congr fun τ hτ => if_neg (by have := List.mem_range'_1.1 hτ; omega)
  refine (spec_ok _).2 ⟨⟨h, a4 ▸ a5.bytes, cols_iff.1 a3⟩, e ▸ a1, ?_⟩
  have := congrArg List.length a1
  rw [e, List.range'_eq_map_range, List.flatMap_map, List.length_append, flat_length _ ρ.size (by simp), g1, bytes_length, bytes_length, g2] at this
  dsimp only at this ⊢; omega

omit X G in
theorem answer_spec' {c C} (h : ChooserIs c C) (seed : Slice U8) (hs : seed.val.length = 32) (n : Usize) (hn : n.val ≤ 8 * C.run.size) :
    setup.transfers.Chooser.answer c seed n ⦃ x => let y := C.answer (bytes seed.val) n.val
      PickedIs n.val x.1 y.1 ∧ bytes x.2.val = y.2 ∧ x.2.val.length = 560 ⦄ := by
  obtain ⟨hr, hc, hcol⟩ := h
  have := size_le C.run; have := usize_big; have sz := hr.size
  obtain ⟨lc, hc⟩ := has_of_bytes hc
  replace hcol := cols_iff.2 hcol
  unfold setup.transfers.Chooser.answer
  step with weights_spec hr seed hs as ⟨w, hw⟩
  step as ⟨i, hi⟩
  simp only [sd, zd, sn, bind_tc_ok]
  refine spec_bind (weigh_spec (u := C.choices) (n := 8 * C.run.size) (chi := C.run.chi (bytes seed.val)) _ _ (by rw [deref_val]; exact hc) (by rw [deref_val]; exact hw) (by rw [deref_val, lc])) fun a ha => ?_
  refine spec_bind (write_spec a _ ha (by simp)) fun o ho => ?_
  step as ⟨t, ht⟩
  set first := bytesOf 20 (∑ ν ∈ range (8 * C.run.size), C.choices ν • C.run.chi (bytes seed.val) ν)
  set F := fun τ => bytesOf 20 (C.run.weighed C.columns (bytes seed.val) τ) with hF
  have len (k) : (first ++ (List.range k).flatMap F).length = 20 + 20 * k := by rw [List.length_append, flat_length F 20 (by simp [hF])]; simp [first]
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U8 => bytes o.val = first ++ (List.range 27).flatMap F) ?_ fun o2 ho2 => ?_
  · unfold setup.transfers.Chooser.answer_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = first ++ (List.range k).flatMap F) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
    · intro b it it' o hb e inv
      simp only [setup.transfers.Chooser.answer_loop0.body, e, bind_tc_ok, zd, sd, Std.uncurry_apply_pair]
      refine spec_bind (weigh_bytes_spec (col := C.columns) (chi := C.run.chi (bytes seed.val)) (m := 0) c.run _ b _ 0#u16 _ sz (by omega) (by rw [deref_val]; exact hcol) (by omega) (by rw [deref_val]; exact hw) (by simpa using has_zero 3 (z := 0#u64) rfl)) fun s hs => ?_
      have l := len b.val
      rw [← inv, bytes_length] at l
      refine spec_bind (write_spec s o hs (by omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho', inv, flat_succ, List.append_assoc, times_zero, add_zero]; rfl
    · intro it it' o e inv
      simp only [setup.transfers.Chooser.answer_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, ht ▸ inv⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨p, hp⟩
  step as ⟨m, hm⟩
  step with filled core.clone.CloneU8 0#u8 rfl as ⟨q, hq⟩
  set A := fun ν => (Fin.ofNat 256 (C.choices ν).val) with hA
  set B := fun ν => C.run.out ν (C.columns · ν) with hB
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U8 × alloc.vec.Vec U8 => PickedIs n.val x ⟨(List.range n.val).map A, (List.range n.val).flatMap B⟩) ?_
    fun ⟨x, y⟩ hx => (spec_ok _).2 ⟨hx, ho2, by have := len 27; rwa [← ho2, bytes_length] at this⟩
  unfold setup.transfers.Chooser.answer_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec U8 × alloc.vec.Vec U8) => Wrote byte x.1.val n.val k ((List.range k).map A) ∧
    Wrote byte x.2.val (32 * n.val) (32 * k) ((List.range k).flatMap B)) _ _ _ _ (by simp) ⟨.start (by simp [hp]), .start (by simp [hq, hm])⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨a1, a2⟩
    have l1 := a1.1; have l2 := a2.1
    dsimp only at a1 a2 l1 l2
    simp only [setup.transfers.Chooser.answer_loop1.body, e, bind_tc_ok, sd, sm, lift]
    step as ⟨k, hk⟩
    step with vec_at c.choices k (by omega) as ⟨u, hu⟩
    step as ⟨k2, hk2⟩
    step as ⟨v, hv, _⟩
    step with vec_mut x j (by omega) as ⟨_, back, _, hb⟩
    step as ⟨j5, e5⟩
    step as ⟨j6, e6⟩
    step as ⟨j7, e7⟩
    step with vec_range_mut y j5 j7 (by omega) as ⟨s, back', _, ls, hb'⟩
    refine spec_bind (string_spec (col := C.columns) hr _ (by rw [deref_val]; exact hcol) j (by omega) _ (by simp) 0 (by simp) s (by omega)) fun z ⟨z1, z2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have : byte (v &&& 1#u8) = A j.val := Fin.ext (by
        rw [byte_val, UScalar.val_and, hv, show (1#u8).val = 1 from rfl, low_bit, hu, hc k.val (by omega) _ (show _ < 8 by omega),
          show UScalarTy.U8.numBits * k.val + k2.val = j.val by show 8 * _ + _ = _; omega]
        exact (Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide))).symm)
      rw [hb, map_succ, ← this]; exact a1.set _ hj
    · have := a2.put z1 (by omega)
      rw [hb', e5, flat_succ, Nat.mul_succ]
      simpa only [show z.val.map byte = _ from z2, Pi.zero_apply, add_zero] using this
  · rintro it it' ⟨x, y⟩ e ⟨a1, a2⟩
    simp only [setup.transfers.Chooser.answer_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1.all, a2.all, by simp, flat_length B 32 (by simp [hB, Run.out]) _⟩
end Refine.GlazeSamples.Transfers.Turns
