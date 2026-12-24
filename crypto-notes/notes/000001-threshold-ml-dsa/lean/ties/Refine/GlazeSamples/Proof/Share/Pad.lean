import Refine.GlazeSamples.Proof.Share.Small
import Refine.MoulinUnaided.Proof.Ring.Int192
/-! # The pads of step 1 -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)
attribute [local irreducible] Glaze.Runs
variable [glaze_lasting_samples.Ext] [L : Streams.Laws] {s : glaze_lasting_samples.setup.shape.Shape} {a : Ask} {p : pairs.Pairs} {π : Pairs} {d : draws.Draws} {key : Bytes}

omit L in
theorem add_block (w64 : Words64) {x pad K : List F} (sh : Slice U64) (pd k : Vec U64) (a n m : Usize) (h1 : Holding sh.val x) (h2 : Holding pd.val pad) (h3 : Holding k.val K)
    (hm : m.val = 1080 ∧ K.length = 1080 ∧ n.val + 1080 ≤ pad.length ∧ a.val + 1296 ≤ x.length ∧ x.length < 2 ^ 20 ∧ pad.length < 2 ^ 20) :
    glaze_lasting_samples.setup.share.pad_loop1_loop0 ⟨0#usize, m⟩ sh pd a n k ⦃ r => Holding r.val (x.mapIdx fun i v =>
      if a.val + 216 ≤ i ∧ i < a.val + 216 + 1080 then v + pad[n.val + (i - (a.val + 216))]! + K[i - (a.val + 216)]! else v) ⦄ := by
  have := big32; have b := base_val; have l1 := h1.size_eq; have l2 := h2.size_eq; have l3 := h3.size_eq
  unfold glaze_lasting_samples.setup.share.pad_loop1_loop0
  refine index_loop _ (fun t (r : Slice U64) => r.val.length = x.length ∧ ∀ i < x.length, Word r.val[i]! (if a.val + 216 ≤ i ∧ i < a.val + 216 + t
    then x[i]! + pad[n.val + (i - (a.val + 216))]! + K[i - (a.val + 216)]! else x[i]!)) _ _ _ _ (by simp)
    ⟨l1, fun i hi => by rw [if_neg (by simp)]; exact word_at h1 (l1 ▸ hi)⟩ ?_ ?_
  · intro t it it' r ht e ⟨k1, k2⟩
    simp only [glaze_lasting_samples.setup.share.pad_loop1_loop0.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    step as ⟨i, hi⟩; step as ⟨i1, e1⟩; step as ⟨f, ef⟩; step as ⟨i2, e2⟩; step as ⟨f1, g1⟩
    have w0 := k2 i1.val (by omega)
    rw [if_neg (by omega), getElem!_pos r.val _ (by omega), ← ef] at w0
    step with fp_add w0 (g1 ▸ word_of h2 (by omega)) as ⟨f2, g2⟩
    step as ⟨f3, g3⟩
    step with fp_add g2 (g3 ▸ word_of h3 (by omega)) as ⟨f4, g4⟩
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨u, hu⟩
    refine ⟨_, rfl, by rw [hu]; simpa using k1, fun j hj => ?_⟩
    rw [hu, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    split <;> rename_i c
    · rw [if_pos (by omega), show j = i1.val by omega, show i1.val - (a.val + 216) = t.val by omega, ← e2]; exact g4
    · have := k2 j hj
      rwa [if_congr (show _ ↔ a.val + 216 ≤ j ∧ j < a.val + 216 + (t.val + 1) by omega) rfl rfl] at this
  · intro it it' r e ⟨k1, k2⟩
    simp only [glaze_lasting_samples.setup.share.pad_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holding_at (by simpa using k1) fun i hi => ?_⟩
    have := k2 i (k1 ▸ hi)
    rw [hm.1] at this
    rwa [getElem!_pos (x.mapIdx _) i (by simp; omega), List.getElem_mapIdx, ← getElem!_pos x i]
theorem pad_spec (w64 : Words64) (hs : Shaped s a) (hp : PairsIs p π) (hd : DrawsIs d key) (dg : Std.Array U8 64#usize) (h : Usize) (hh : h.val < a.N) {x}
    (sh : Slice U64) (hx : Holding sh.val x) (lx : x.length = a.handed h.val) :
    Runs (glaze_lasting_samples.setup.share.pad s p d dg h sh) (padFor a π key (bytes dg.val) h.val x) fun r y => Holding r.val y ∧ y.length = x.length := by
  have := big32; have := base_val; have := wide_val
  have ⟨_, _, hN, _, _, _, h32⟩ := hs
  have pl : π.place = p.place.val := by rw [hp.1]
  let q (j : ℕ) : Bool := decide (j ≠ h.val ∧ ¬ Grows h.val j)
  have held : (a.others h.val).filter (¬ Grows h.val ·) = (List.range a.N).filter q := by
    rw [Ask.others, erase_filter, List.filter_filter, List.range_eq_range']; exact List.filter_congr fun j _ => by simp [q, Bool.and_comm]
  have few (i : ℕ) : ((List.range i).filter q).length ≤ i := (List.length_filter_le ..).trans (by simp)
  have more (i : ℕ) : ((List.range (i + 1)).filter q).length = ((List.range i).filter q).length + if q i then 1 else 0 := by
    rw [List.range_succ, List.filter_append, List.length_append]; cases c : q i <;> simp [c]
  unfold glaze_lasting_samples.setup.share.pad padFor
  rw [held]
  refine Glaze.Runs.step (spec_mono size_val fun m hm => Glaze.Runs.step ?_)
  refine spec_mono (P₀ := fun n : Usize => n.val = ((List.range a.N).filter q).length) ?_ fun n hn => ?_
  · unfold glaze_lasting_samples.setup.share.pad_loop0
    refine index_loop _ (fun i (n : Usize) => n.val = ((List.range i).filter q).length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' n hj e k
      have := few j.val
      simp only [glaze_lasting_samples.setup.share.pad_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (Pₘ := fun b : Bool => b = q j.val) ?_ fun b hb => ?_
      · split
        · step with grows_spec as ⟨b, hb⟩
          simp [q, ← hb, show j.val ≠ h.val by scalar_tac]
        · simp [q, show j.val = h.val by scalar_tac]
      have c := UScalar.cast_fromBool_val_eq .Usize b
      generalize UScalar.cast_fromBool .Usize b = u at c
      have : u.val ≤ 1 := by cases b <;> simp [c]
      step as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, more, k, c, ← hb]; cases b <;> rfl⟩
    · intro it it' n e k
      simp only [glaze_lasting_samples.setup.share.pad_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hN ▸ k⟩
  have := few a.N
  refine Glaze.Runs.step (spec_mono (Usize.mul_spec (by rw [hm]; omega)) fun i hi => Glaze.Runs.step (spec_mono (zeros_p i) fun z hz => ?_))
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  have pad := L.add_zero_p (Array.make 2#usize [dg.to_slice, (Array.make 1#usize [UScalar.cast .U8 h]).to_slice]).to_slice z.slice hp
    (spells "glaze-lasting/hand-pad" (by simp)) ⟨by simp, by simp⟩ hz
  rw [show parts _ = [bytes dg.val, le 1 h.val] by
    simp only [parts, to_slice_val, Array.make_val, List.map_cons, List.map_nil, bytes, le, List.cons.injEq, and_true, true_and]
    simp [byte, Fin.ext_iff, UScalar.cast_val_eq], hi, hn, hm] at pad
  refine Glaze.Runs.bind pad fun pd y _ ⟨y1, y2⟩ => ?_
  rw [List.length_replicate] at y2
  rw [fold_counted, List.range_eq_range']
  refine runs_map ?_
  unfold glaze_lasting_samples.setup.share.pad_loop1
  have := Glaze.Runs.index_loop (fun x : Span × Slice U64 × Usize × Usize => glaze_lasting_samples.setup.share.pad_loop1.body p s.form s.threshold s.parties d h m ⟨pd⟩ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun (t : List F × ℕ) j => if q j then (do
      let K ← if j = π.place then keyFor key h.val else some (.replicate 1080 0)
      let s := offset h.val j + 216
      pure (t.1.mapIdx fun i v => if s ≤ i ∧ i < s + 1080 then v + y[1080 * t.2 + (i - s)]! + K[i - s]! else v)).map (·, t.2 + 1) else some t)
    (fun j u t => Holding u.1.val t.1 ∧ t.1.length = x.length ∧ u.2.1.val = offset h.val j ∧ t.2 = ((List.range j).filter q).length ∧ u.2.2.val = 1080 * t.2)
    (fun r t => Holding r.val t.1 ∧ t.1.length = x.length) 0#usize s.parties (sh, 0#usize, 0#usize) (x, 0) (by simp) ⟨hx, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rw [hN] at this; exact this
  · rintro j it it' ⟨u, b, c⟩ ⟨v, n⟩ - hj e ⟨k1, k2, k3, k4, k5⟩
    dsimp only at k1 k2 k3 k4 k5 ⊢
    have o1 := offset_le h.val j.val; have o2 := handedFor_le h.val j.val; have o3 := offset_succ h.val j.val; have o4 := few j.val
    have o5 : offset h.val (j.val + 1) ≤ x.length := lx ▸ offset_mono _ (by omega); have o6 : x.length ≤ a.N * 1296 := lx ▸ offset_le _ _
    simp only [glaze_lasting_samples.setup.share.pad_loop1.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    show Runs (if _ then _ else _) _ _
    by_cases c1 : j.val = h.val
    · rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by simp [q, c1])]
      exact Glaze.Runs.ok ⟨_, rfl, k1, k2, by rw [o3, if_pos c1]; exact k3, by rw [more, if_neg (by simp [q, c1])]; exact k4, k5⟩
    rw [if_neg c1] at o3
    simp only [if_pos (show (j != h) = true by scalar_tac)]
    refine Glaze.Runs.step (spec_mono (grows_spec h j) fun g hg => ?_)
    cases g
    swap
    · have gr : Grows h.val j.val := hg.1 rfl
      rw [if_pos rfl, if_neg (by simp [q, gr])]
      refine Glaze.Runs.some ?_
      step with handed_for_spec h j as ⟨w, hw⟩
      step as ⟨b', hb⟩
      exact ⟨_, rfl, k1, k2, by rw [o3, hb, hw, k3], by rw [more, if_neg (by simp [q, gr])]; exact k4, k5⟩
    have gr : ¬ Grows h.val j.val := by simpa using hg
    have qj : q j.val = true := by simp [q, gr, c1]
    have o7 := count_le q (hN ▸ hj) qj
    have o8 : handedFor h.val j.val = 1296 := if_neg gr
    rw [if_neg (by simp), if_pos qj, ite_bind]
    refine runs_map (Glaze.Runs.bind (Q := fun (r : Vec U64) K => Holding r.val K ∧ K.length = 1080) ?_ fun k K _ ⟨g1, g2⟩ => Glaze.Runs.some ?_)
    · split <;> rename_i c2
      · rw [if_pos (by rw [pl, c2])]; exact key_spec hd h
      · rw [if_neg (by rw [pl]; scalar_tac)]
        refine Glaze.Runs.some ?_
        step with zeros_p m as ⟨z, hz⟩
        exact ⟨hm ▸ hz, List.length_replicate⟩
    step with add_block w64 u ⟨pd⟩ k b c m k1 y1 g1 ⟨hm, g2, by omega, by omega, by omega, by omega⟩ as ⟨u', hu⟩
    step as ⟨c', hc⟩
    step with handed_for_spec h j as ⟨w, hw⟩
    step as ⟨b', hb⟩
    exact ⟨_, rfl, by rwa [k3, k5] at hu, by simpa using k2, by rw [o3, hb, hw, k3], by rw [more, if_pos qj, k4], by rw [hc, k5, hm, Nat.mul_succ]⟩
  · rintro it it' ⟨u, b, c⟩ t e ⟨k1, k2, -⟩
    simp only [glaze_lasting_samples.setup.share.pad_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, k2⟩

end Refine.GlazeSamples.Share.Own
