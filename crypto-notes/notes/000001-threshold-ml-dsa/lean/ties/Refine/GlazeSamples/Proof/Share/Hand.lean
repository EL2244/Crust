import Refine.GlazeSamples.Proof.Share.Pad
/-! # Steps 1 and 2 -/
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
theorem copy_spec (x : Slice U64) : alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone x ⦃ r => r.val = x.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec moulin_core.field.Fp.Insts.CoreCloneClone x fun _ _ => rfl)
  simp [e]
theorem hand_over_spec (w64 : Words64) (hs : Shaped s a) (hp : PairsIs p π) (all : π.set = List.range a.N) (hd : DrawsIs d key) (dg : Std.Array U8 64#usize) {v}
    (x : Vec (Vec U64)) (hx : List.Forall₂ (Holding ·.val ·) x.val v) (lv : v.map List.length = (List.range a.N).map a.handed) :
    Runs (glaze_lasting_samples.setup.share.hand_over s p d dg x) (handOver a π key (bytes dg.val) v) fun r y => text r.1 = y.1 ∧ Holding r.2.val y.2 ∧ y.2.length = a.handed π.place := by
  have big : Usize.max = 2 ^ 64 - 1 := wide w64
  have ⟨_, _, hN, _, _, _, h32⟩ := hs
  have pl : π.place = p.place.val := by rw [hp.1]
  have own : p.place.val < a.N := by have := hp.2.2.2.2.1; rwa [all, List.length_range, pl] at this
  have l1 : v.length = a.N := by simpa using congrArg List.length lv
  have l2 : x.val.length = a.N := hx.length_eq.trans l1
  have le (h) : a.handed h ≤ 32 * 1296 := (offset_le h a.N).trans (by omega)
  have len (h) (c : h < a.N) : v[h]!.length = a.handed h := by
    have := congrArg (·[h]?) lv
    rw [getElem!_pos v h (by omega)]; simpa [c, l1] using this
  unfold glaze_lasting_samples.setup.share.hand_over handOver
  refine Glaze.Runs.bind (Q := fun (u : Vec (Vec U64)) (y : List (List F)) => u.val.length = a.N ∧ ∀ h < a.N, Holding u.val[h]!.val y[h]! ∧ y[h]!.length = a.handed h) ?_
    fun u y _ ⟨lu, hu⟩ => ?_
  · rw [map_fold]
    unfold glaze_lasting_samples.setup.share.hand_over_loop0
    have := Glaze.Runs.index_loop (fun x : Span × Vec (Vec U64) => glaze_lasting_samples.setup.share.hand_over_loop0.body s.form s.threshold s.parties p.set p.place p.keys d dg x.1 x.2)
      (fun (y : List (List F)) h => (padFor a π key (bytes dg.val) h v[h]!).map (y ++ [·]))
      (fun i u y => u.val.length = a.N ∧ y.length = i ∧ ∀ h < a.N, Holding u.val[h]!.val (if h < i then y[h]! else v[h]!) ∧ (h < i → y[h]!.length = a.handed h))
      (fun u y => u.val.length = a.N ∧ ∀ h < a.N, Holding u.val[h]!.val y[h]! ∧ y[h]!.length = a.handed h) 0#usize s.parties x [] (by simp)
      ⟨l2, rfl, fun h c => ⟨by
        rw [if_neg (by simp), getElem!_pos x.val h (by omega), getElem!_pos v h (by omega)]
        exact (List.forall₂_iff_get.1 hx).2 h (by omega) (by omega), nofun⟩⟩ ?_ ?_
    · rw [hN] at this; exact this
    · rintro h it it' u y - hh e ⟨k1, k2, k3⟩
      rw [hN] at hh
      simp only [glaze_lasting_samples.setup.share.hand_over_loop0.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
      apply Glaze.Runs.step
      step as ⟨z, hz, hb⟩
      obtain ⟨z, back⟩ := z
      dsimp only at hz hb
      have := (k3 _ hh).1
      rw [if_neg (lt_irrefl _), getElem!_pos u.val _ (by omega), ← hz] at this
      refine Glaze.Runs.map (pad_spec w64 hs hp hd dg h hh z.slice this (len _ hh)) fun r w _ ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, by rw [hb]; simpa using k1, by simp [k2], fun j c => ?_⟩
      rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega)]
      by_cases c1 : j = h.val
      · rw [if_pos c1, if_pos (by omega), c1, ← k2]; simpa [k2] using And.intro g1 (g2.trans (len _ hh))
      · rw [if_neg c1]
        by_cases c2 : j < h.val
        · rw [if_pos (by omega), getElem!_pos (y ++ _) j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos y j]
          exact ⟨by simpa [c2] using (k3 j c).1, fun _ => (k3 j c).2 c2⟩
        · exact ⟨by rw [if_neg (by omega)]; simpa [c2] using (k3 j c).1, fun _ => by omega⟩
    · rintro it it' u y e ⟨k1, -, k3⟩
      simp only [glaze_lasting_samples.setup.share.hand_over_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k1, fun h c => ⟨by simpa [hN, c] using (k3 h c).1, (k3 h c).2 (hN ▸ c)⟩⟩
  apply Glaze.Runs.step
  step as ⟨z, hz⟩
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (copy_spec _) fun rest hr => ?_)
  rw [Ask.others, erase_filter, fold_filter]
  unfold glaze_lasting_samples.setup.share.hand_over_loop1
  have := Glaze.Runs.index_loop (fun x : Span × Vec (Vec U64) × Vec U8 × Vec U64 => glaze_lasting_samples.setup.share.hand_over_loop1.body p p.set p.place p.keys dg x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun (t : Bytes × List F) h => if decide (h ≠ π.place) then (do
      let u ← drawsP (between π (bytes dg.val) "glaze-lasting/hand-cover" π.place h) y[h]!.length
      let v ← drawsP (between π (bytes dg.val) "glaze-lasting/hand-cover" h π.place) t.2.length
      pure (t.1 ++ packMod (List.zipWith (· + ·) y[h]! u), List.zipWith (· - ·) t.2 v)) else some t)
    (fun i u t => u.1.val.length = a.N ∧ (∀ h, i ≤ h → h < a.N → Holding u.1.val[h]!.val y[h]!) ∧ text u.2.1 = t.1 ∧ u.2.1.val.length ≤ i * 2 ^ 20 ∧
      Holding u.2.2.val t.2 ∧ t.2.length = a.handed π.place)
    (fun r t => text r.1 = t.1 ∧ Holding r.2.val t.2 ∧ t.2.length = a.handed π.place) 0#usize s.parties (u, alloc.vec.Vec.new U8, rest) ([], y[π.place]!) (by simp)
    ⟨lu, fun h _ c => (hu h c).1, rfl, by simp, by rw [hr, deref_val, hz, pl, ← getElem!_pos u.val _]; exact (hu _ own).1, (hu _ (pl ▸ own)).2⟩ ?_ ?_
  · rw [hN] at this; exact this
  · rintro h it it' ⟨u, out, r⟩ ⟨b, w⟩ - hh e ⟨k1, k2, k3, k4, k5, k6⟩
    rw [hN] at hh
    dsimp only at k1 k2 k3 k4 k5 k6 ⊢
    simp only [glaze_lasting_samples.setup.share.hand_over_loop1.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
    show Runs (if _ then _ else _) _ _
    by_cases c : h.val = π.place
    · rw [if_neg (mt bne_val.1 (not_not.2 (c.trans pl))), if_neg (by simpa using c)]
      exact Glaze.Runs.ok ⟨_, rfl, k1, fun j c1 c2 => k2 j (by omega) c2, k3, by rw [Nat.succ_mul]; exact Nat.le_add_right_of_le k4, k5, k6⟩
    rw [if_pos (bne_val.2 (pl ▸ c)), if_pos (by simpa using c)]
    have sp : Spells glaze_lasting_samples.setup.share.HAND "glaze-lasting/hand-cover" := by unfold glaze_lasting_samples.setup.share.HAND; exact spells _ (by simp)
    apply Glaze.Runs.step
    step as ⟨z, hz, hb⟩
    obtain ⟨z, back⟩ := z
    dsimp only at hz hb
    have := k2 _ le_rfl hh
    rw [getElem!_pos u.val _ (by omega), ← hz] at this
    refine Glaze.Runs.step (spec_mono (between_spec hp all sp p.place h ⟨own, hh⟩ dg) fun s1 g1 => ?_)
    refine Glaze.Runs.bind (pl ▸ cover_spec z.slice this s1 g1) fun z1 m _ ⟨g2, g3⟩ => ?_
    have lb : (back ⟨z1⟩).val.length = a.N := by rw [hb]; simpa using k1
    apply Glaze.Runs.step
    step as ⟨z2, e2⟩
    have e3 : z2.val = z1.val := by rw [e2]; simp [hb]
    have lz : (List.zipWith (· + ·) y[h.val]! m).length ≤ 32 * 1296 := by rw [List.length_zipWith, (hu _ hh).2]; exact (Nat.min_le_left ..).trans (le _)
    refine Glaze.Runs.step (spec_mono (write_values_p (x := z2.deref) (by rw [deref_val, e3]; exact g2) ((Nat.mul_le_mul_left 44 lz).trans (by omega))) fun o ho => ?_)
    have lo : o.val.length ≤ 2 ^ 20 := by
      rw [← bytes_length, ho, packMod, MoulinUnaided.Wire.pack, List.length_ofFn, List.length_map, MoulinUnaided.Wire.bitsOf_P]
      exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right 44 lz) 7)).trans (by norm_num)
    apply Glaze.Runs.step
    have : out.val.length + o.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
    step as ⟨out', eo⟩
    refine Glaze.Runs.step (spec_mono (between_spec hp all sp h p.place ⟨hh, own⟩ dg) fun s2 g4 => ?_)
    refine Glaze.Runs.bind (pl ▸ uncover_spec r.slice k5 s2 g4) fun r' n _ ⟨g5, g6⟩ => Glaze.Runs.ok ⟨_, rfl, lb, fun j c1 c2 => ?_,
      by rw [text, eo, bytes_append, ← text, k3, deref_val, ho], by rw [eo, List.length_append, deref_val]; omega, g5, by simp [g6, k6]⟩
    rw [hb, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega), if_neg (by omega)]; exact k2 j (by omega) c2
  · rintro it it' ⟨u, out, r⟩ t e ⟨-, -, k3, -, k5, k6⟩
    simp only [glaze_lasting_samples.setup.share.hand_over_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k3, k5, k6⟩
omit L in
theorem held_slice {l : List U64} {v : List F} (h : Holding l v) (i j : ℕ) : Holding (List.slice i j l) ((v.drop i).take (j - i)) := by
  unfold Holding nats at *
  rw [List.slice, List.map_take, List.map_drop, h, List.map_take, List.map_drop]
theorem of_pair_spec (hd : DrawsIs d key) (h32 : a.N ≤ 32) (own j : Usize) (hj : j.val ∈ a.others own.val) {v} (x : Slice U64) (hx : Holding x.val v)
    (lv : v.length = a.handed own.val) : Runs (glaze_lasting_samples.setup.share.of_pair s d own j x) (ofPair key own.val j.val v) fun r y => Holding r.wide.val y.1 ∧ Holding r.other.val y.2 := by
  have := big32; have := base_val; have lx := hx.size_eq
  obtain ⟨ne, lt⟩ := mem_others.1 hj
  have o1 := offset_le own.val j.val; have o2 := handedFor_le own.val j.val; have o3 := offset_succ own.val j.val
  have o5 : offset own.val (j.val + 1) ≤ v.length := lv ▸ offset_mono _ lt
  rw [if_neg ne] at o3
  unfold glaze_lasting_samples.setup.share.of_pair ofPair
  refine Glaze.Runs.step (spec_mono (P₀ := fun n : Usize => n.val = offset own.val j.val) ?_ fun b hb => ?_)
  · unfold glaze_lasting_samples.setup.share.of_pair_loop
    refine index_loop _ (fun i (n : Usize) => n.val = offset own.val i) _ _ _ _ (by simp) rfl ?_ ?_
    · intro l it it' n hl e k
      have := offset_le own.val l.val; have := handedFor_le own.val l.val
      simp only [glaze_lasting_samples.setup.share.of_pair_loop.body, e, bind_tc_ok, offset_succ]
      show WP.spec (if _ then _ else _) _
      by_cases c : l.val = own.val
      · rw [if_neg (by scalar_tac), if_pos c]; exact (spec_ok _).2 ⟨_, rfl, k⟩
      · rw [if_pos (by scalar_tac), if_neg c]
        step with handed_for_spec own l as ⟨w, hw⟩
        step as ⟨z, hz⟩
        exact ⟨_, rfl, by rw [hz, hw, k]⟩
    · intro it it' n e k
      simp only [glaze_lasting_samples.setup.share.of_pair_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k⟩
  refine Glaze.Runs.step (spec_mono (handed_for_spec own j) fun w hw => Glaze.Runs.step (spec_mono (Usize.add_spec (by omega)) fun e he =>
    Glaze.Runs.step (spec_mono (grows_spec own j) fun g hg => ?_)))
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  cases g
  · have gr : ¬ Grows own.val j.val := by simpa using hg
    have o8 : handedFor own.val j.val = 1296 := if_neg gr
    rw [if_neg (by simp), if_neg gr]
    refine Glaze.Runs.some ?_
    step as ⟨i1, e1⟩; step as ⟨u, u1, u2⟩; step as ⟨i2, e2⟩; step as ⟨z, z1, z2⟩
    step with copy_spec as ⟨z', ez⟩; step with copy_spec as ⟨u', eu⟩
    rw [ez, eu, z1, u1, ← hb, o8, List.take_take, List.drop_take, List.drop_drop]
    exact ⟨by convert held_slice hx _ _ using 2 <;> [omega; (congr 1; omega)], by convert held_slice hx _ _ using 2; omega⟩
  · have gr : Grows own.val j.val := hg.1 rfl
    rw [if_pos rfl, if_pos gr]
    refine Glaze.Runs.map (key_spec hd j) fun k K _ ⟨g1, _⟩ => ?_
    step as ⟨u, u1, u2⟩; step with copy_spec as ⟨u', eu⟩
    exact ⟨g1, by rw [eu, u1, ← hb]; convert held_slice hx _ _ using 2; omega⟩
theorem raise_spec [W : Streams.Wide] (w64 : Words64) (hs : Shaped s a) (hp : PairsIs p π) (hd : DrawsIs d key) (dg : Std.Array U8 64#usize) {v} (x : Vec U64)
    (hx : Holding x.val v) (lv : v.length = 143360) :
    Runs (glaze_lasting_samples.setup.share.raise s p d dg x) (lift a π key (bytes dg.val) v) fun r y => text r.1 = y.1 ∧ r.2.val.map big = y.2 := by
  have bg : Usize.max = 2 ^ 64 - 1 := wide w64
  have pl : π.place = p.place.val := by rw [hp.1]
  have own : p.place.val < 32 := by have := hp.2.2.2; omega
  unfold glaze_lasting_samples.setup.share.raise Setup.lift
  refine Glaze.Runs.step (spec_mono (dealt_by_spec hs p.place (by omega)) fun t ht => ?_)
  have lt : t.val.length = (a.dealtBy π.place).length := by rw [pl, ← ht, nats, List.length_map]
  have few := dealtBy_length (a := a) π.place
  refine Glaze.Runs.step (spec_mono (W.chain (n := 13) (last := 0) 0#usize t.len hd (spells "w" (by simp))
    ⟨by simp [glaze_lasting_samples.params.LIFT], by simp [glaze_lasting_samples.params.LIFT, MoulinUnaided.Ring.big_zero], by omega, by norm_num⟩ (by simp; omega)) fun w ⟨hw, _⟩ => ?_)
  rw [show t.len.val = (a.dealtBy π.place).length by simp [lt]] at hw
  rw [← pl] at ht
  have below := fun x => dealtBy_lt (a := a) (d := π.place) (x := x)
  dsimp only
  generalize a.dealtBy π.place = D at *
  rw [← show w.val.map big = Draws.chain key "w" 0 13 0 _ from hw]
  have lw : w.val.length = t.val.length := by have := congrArg List.length hw; simpa [Draws.chain, lt] using this
  generalize eV : (w.val.map big).map (Int.cast : ℤ → F) = V
  have lV : V.length = t.val.length := by simp [← eV, lw]
  refine Glaze.Runs.step (spec_mono (P₀ := fun r : Vec U64 => Holding r.val (addAt v D V)) ?_ fun r hr => ?_)
  · unfold glaze_lasting_samples.setup.share.raise_loop
    refine index_loop _ (fun i (r : Vec U64) => Holding r.val (addUpto v D V i)) _ _ _ _ (by simp) (by simpa [addUpto] using hx) ?_ ?_
    · intro i it it' r hi e k
      have hi : i.val < t.val.length := by simpa using hi
      have lr := k.size_eq.trans (addUpto_length ..)
      have at' : t.val[i.val].val = D[i.val] := by simp [← ht, nats]
      have := below _ (List.getElem_mem (show i.val < D.length by omega))
      simp only [glaze_lasting_samples.setup.share.raise_loop.body, e, moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
      step as ⟨j, hj⟩
      have cj : (UScalar.cast .Usize j).val = D[i.val] := by rw [← at', ← hj, cast32]
      step as ⟨f, hf⟩; step as ⟨z, hz⟩
      step with L.mod_p z as ⟨f1, e1⟩
      step with fp_add (hf ▸ word_of k (by omega)) e1 as ⟨f2, e2⟩
      step as ⟨j', hj'⟩
      obtain rfl : j' = j := hj'.trans hj.symm
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [addUpto_succ _ _ _ (by omega) (by omega), hb, alloc.vec.Vec.set_val_eq, ← cj]
      refine holding_at (by simp [lr, addUpto_length]) fun n hn => ?_
      have lt : (UScalar.cast .Usize j').val < (addUpto v D V i.val).length := by rw [addUpto_length, cj]; exact lv ▸ this
      rw [set_get _ _ _ _ (by omega), set_get _ _ _ _ lt]
      split
      · rw [show V[i.val]! = (big z : F) by rw [← eV, getElem!_pos _ _ (by simpa [lw] using hi), hz]; simp] at *; exact e2
      · exact word_at k (by simpa using hn)
    · intro it it' r e k
      simp only [glaze_lasting_samples.setup.share.raise_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [addUpto_all _ _ _ (by simp [lV])] at k⟩
  simp only [moulin_core.secret.Secret.new, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut,
    alloc.vec.Vec.deref_mut, Std.lift, bind_tc_ok]
  have pad := L.add_zero_p (Array.make 1#usize [dg.to_slice]).to_slice r.slice hp (spells "glaze-lasting/lift-pad" (by simp)) ⟨by simp, by simp⟩ hr
  rw [show parts _ = [bytes dg.val] by simp [parts]] at pad
  refine Glaze.Runs.map pad fun y Y _ ⟨y1, y2⟩ => ?_
  rw [addAt_length] at y2
  step with write_values_p (x := alloc.vec.Vec.deref ⟨y⟩) (v := Y) (by rw [deref_val]; exact y1) (by omega) as ⟨o, ho⟩
  exact ho

end Refine.GlazeSamples.Share.Own
