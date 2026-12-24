import Refine.SeedEngine.Proof.Draw.Room
/-! # The steps on short regions -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

private theorem get_set {T : Type} [Inhabited T] (l : List T) (i j : ℕ) (v : T) (h : i < l.length) : (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
private theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size]; rfl
private theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem add_words_spec (into words : Slice U64) (h : words.val.length ≤ into.val.length) :
    draw.short.add_words into words ⦃ r => r.val.length = into.val.length ∧
      ∀ w, r.val[w]! = if w < words.val.length then into.val[w]! ^^^ words.val[w]! else into.val[w]! ⦄ := by
  unfold draw.short.add_words draw.short.add_words_loop
  refine index_loop _ (fun k r => r.val.length = into.val.length ∧
    ∀ w, r.val[w]! = if w < k then into.val[w]! ^^^ words.val[w]! else into.val[w]!) _ _ _ into (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    have hi : i.val < words.val.length := by simpa using hi
    simp only [draw.short.add_words_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec words i hi as ⟨u, hu⟩
    step with Residue.slice_at_spec s i (by omega) as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun w => ?_⟩
    rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega), p w]
    by_cases c : w = i.val
    · subst c
      rw [if_pos rfl, if_pos (by omega), ← hu, UScalar.eq_of_val_eq hz, hv, p, if_neg (by omega)]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' s e ⟨l, p⟩
    simp only [draw.short.add_words_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, by simpa using p⟩
private theorem add_weighed_spec (sums : Slice U64) (x : Slice U32) (weight : U32) (h : x.val.length ≤ sums.val.length)
    (hb : ∀ i < x.val.length, (sums.val[i]!).val + (x.val[i]!).val * weight.val < 2 ^ 64) :
    draw.short.add_weighed sums x weight ⦃ r => r.val.length = sums.val.length ∧
      ∀ i, (r.val[i]!).val = (sums.val[i]!).val + if i < x.val.length then (x.val[i]!).val * weight.val else 0 ⦄ := by
  unfold draw.short.add_weighed draw.short.add_weighed_loop
  refine index_loop _ (fun k r => r.val.length = sums.val.length ∧
    ∀ i, (r.val[i]!).val = (sums.val[i]!).val + if i < k then (x.val[i]!).val * weight.val else 0) _ _ _ sums (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.short.add_weighed_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    step with Residue.slice_at_spec x i hi as ⟨v, hv⟩
    step as ⟨v', hv'⟩
    step as ⟨w', hw'⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have b := hb _ hi
    have e1 : u.val = (sums.val[i.val]!).val := by rw [hu, p, if_neg (by omega)]; rfl
    have e2 : v'.val = (x.val[i.val]!).val := by rw [hv', ← hv]; scalar_tac
    have e3 : w'.val = weight.val := by rw [hw']; scalar_tac
    have e4 : z.val = (sums.val[i.val]!).val + (x.val[i.val]!).val * weight.val := by
      rw [hz, hy]
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, e1, e2, e3, size64]
      rw [Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mod_eq_of_lt b]
    refine ⟨_, rfl, by simp [hs, l], fun w => ?_⟩
    rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases c : w = i.val
    · subst c
      rw [if_pos rfl, if_pos (by omega), e4]
    · rw [if_neg c, p w]; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' s e ⟨l, p⟩
    simp only [draw.short.add_weighed_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, by simpa using p⟩
theorem lower_words_spec (G : Region) (sum : draw.short.Sums) (hu : G.unit = .Word) : draw.short.lower G sum ⦃ s => s = sum ⦄ := by
  unfold draw.short.lower
  rw [unit_eq, unit_eq]
  simp [hu]
/-- Sums by weight give the sums over all sets. -/
theorem by_weight {m : ℕ} {S : Finset ℕ} {e : ℕ → ℕ} (he : ∀ i ∈ S, e i < 2 ^ m) (f g : ℕ → ℕ → K) (c : ℕ)
    (h : ∀ a < 2 ^ m, g a = ∑ i ∈ S with e i = a, f i) :
    ∑ a ∈ Finset.range (2 ^ m), bitK ((a + 2 ^ m).testBit c) • g a = ∑ i ∈ S, bitK ((e i + 2 ^ m).testBit c) • f i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (2 ^ m)) (g := e) fun i hi => Finset.mem_range.2 (he i hi)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [h a (Finset.mem_range.1 ha), Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
theorem finish_loop_spec (n : Usize) (z : zeroize.Zeroizing (alloc.vec.Vec U64)) (run : zeroize.Zeroizing (alloc.vec.Vec U32))
    (hz : n.val ≤ z.val.val.length) (hr : run.val.val.length = n.val) :
    draw.short.finish_loop ⟨0#usize, n⟩ z run ⦃ r => r.val.val.length = n.val ∧ ∀ w < n.val, (r.val.val[w]!).val = (z.val.val[w]!).val % q ⦄ := by
  unfold draw.short.finish_loop
  refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U32)) => r.val.val.length = n.val ∧
    ∀ w < k, (r.val.val[w]!).val = (z.val.val[w]!).val % q) _ _ _ run (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    simp only [draw.short.finish_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with vec_at z.val i (by omega) as ⟨u, hu⟩
    step with reduce_spec u as ⟨v, hv⟩
    step as ⟨o, back, ho, hb⟩
    refine ⟨_, rfl, by simp [hb, l], fun w hw => ?_⟩
    rw [hb]
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases c : w = i.val
    · subst c; rw [if_pos rfl, hv, hu]
    · rw [if_neg c, p w (by omega)]
  · rintro it it' s e ⟨l, p⟩
    simp only [draw.short.finish_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, p⟩
theorem lower_strings_spec (G : Region) (sum : draw.short.Sums) (hu : G.unit = .String) (hn : G.len.val ≤ sum.narrow.val.val.length) :
    draw.short.lower G sum ⦃ s => s.own = sum.own ∧ s.wide = sum.wide ∧ s.narrow.val.val.length = sum.narrow.val.val.length ∧
      ∀ i, (s.narrow.val.val[i]!).val = if i < G.len.val then (sum.narrow.val.val[i]!).val % q else (sum.narrow.val.val[i]!).val ⦄ := by
  unfold draw.short.lower
  rw [unit_eq]
  simp only [hu, decide_true, bind_tc_ok, if_true]
  unfold draw.short.lower_loop0
  refine index_loop _ (fun k (s : draw.short.Sums) => s.own = sum.own ∧ s.wide = sum.wide ∧
    s.narrow.val.val.length = sum.narrow.val.val.length ∧
    ∀ i, (s.narrow.val.val[i]!).val = if i < k then (sum.narrow.val.val[i]!).val % q else (sum.narrow.val.val[i]!).val) _ _ _ sum (by simp)
    ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2, l, p⟩
    simp only [draw.short.lower_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with vec_at s.narrow.val i (by omega) as ⟨u, hu⟩
    step with reduce_spec u as ⟨v, hv⟩
    step as ⟨o, back, ho, hb⟩
    step as ⟨y, hy⟩
    have hy : y.val = v.val := by rw [hy]; scalar_tac
    refine ⟨_, rfl, h1, h2, by simp [hb, l], fun w => ?_⟩
    rw [hb]
    dsimp only
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases c : w = i.val
    · subst c; rw [if_pos rfl, if_pos (by omega), hy, hv, hu, p, if_neg (by omega)]
    · rw [if_neg c, p w]; exact if_congr (by omega) rfl rfl
  · rintro it it' s e h
    simp only [draw.short.lower_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
/-- The sink holds the words of the first k of count blocks of t from block first on. -/
def HeldUp (t : Tape) (first count k : ℕ) (h : draw.short.Held) : Prop :=
  h.val.val.length = 2 * count ∧ ∀ w < 2 * k, (h.val.val[w]!).val = wordAt t (2 * first + w)
private theorem held_loop (b : Slice U8) (s : Slice U64) {t : Tape} {p : ℕ} (h : bytes b.val = read t (8 * p) (8 * s.val.length)) :
    draw.short.Held.Insts.Seed_engineExtSink.take_loop ⟨0#usize, s.len⟩ b s ⦃ r => r.val.length = s.val.length ∧
      ∀ w < s.val.length, (r.val[w]!).val = wordAt t (p + w) ⦄ := by
  unfold draw.short.Held.Insts.Seed_engineExtSink.take_loop
  refine index_loop _ (fun k r => r.val.length = s.val.length ∧ ∀ w < k, (r.val[w]!).val = wordAt t (p + w)) _ _ _ s (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, g⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [draw.short.Held.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    step with word_spec b h i hi as ⟨v, hv⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, l], fun w hw => ?_⟩
    rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases c : w = i.val
    · subst c; rw [if_pos rfl, hv]
    · rw [if_neg c, g w (by omega)]
  · rintro it it' x e ⟨l, g⟩
    simp only [draw.short.Held.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, by simpa using g⟩
theorem held_keeps (t : Tape) (first count : ℕ) : Keeps draw.short.Held.Insts.Seed_engineExtSink t first count (HeldUp t first count) := by
  rintro s place b m h1 h2 ⟨l, g⟩ hb
  have big := s.val.property
  have lb : b.val.length = 16 * m := by rw [← bytes_length, hb, read_length]
  show draw.short.Held.Insts.Seed_engineExtSink.take s place b ⦃ _ ⦄
  unfold draw.short.Held.Insts.Seed_engineExtSink.take
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨x, back, x1, x2, x3⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2 * m := by rw [hn]; simp [lb]; omega
  have lx : x.val.length = 2 * count - 2 * place.val := by have : x.val.length = s.val.val.length - _ := x2; omega
  have : n.val ≤ x.length := by show _ ≤ x.val.length; omega
  step as ⟨y, back', y1, y2, y3⟩
  have ly : y.val.length = 2 * m := by rw [← hn]; exact y2
  step with held_loop b y (t := t) (p := 2 * (first + place.val)) (by rw [hb, ly]; congr 1 <;> omega) as ⟨r, r1, r2⟩
  have e : (back (back' r)).val = s.val.val.setSlice! i.val r.val := by rw [x3, y3, x1, Reader.put_twice _ _ _ (by omega)]
  refine ⟨by show (back (back' r)).val.length = _; rw [e, List.length_setSlice!, l], fun w hw => ?_⟩
  show ((back (back' r)).val[w]!).val = _
  rw [e]
  by_cases c : w < i.val
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ c, g w (by omega)]
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), r2 _ (by omega)]; congr 1; omega
private theorem mend_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (x : Slice U32) (form : keys.Long) (key : Array U8 64#usize) (a : Usize)
    (hb : a.val + x.val.length < 2 ^ 60) : draw.short.mend x form key a ⦃ r => r.val.length = x.val.length ∧ ∀ i < x.val.length,
      (r.val[i]!).val = if (x.val[i]!).val < q then (x.val[i]!).val else spare aes form (bytes key.val) false (a.val + i) ⦄ := by
  have um := umax W
  unfold draw.short.mend draw.short.mend_loop
  refine index_loop _ (fun k r => r.val.length = x.val.length ∧ ∀ i, (r.val[i]!).val = if i < k ∧ ¬ (x.val[i]!).val < q then
    spare aes form (bytes key.val) false (a.val + i) else (x.val[i]!).val) _ _ _ x (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, g⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.short.mend_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    have hu : u.val = (x.val[i.val]!).val := by rw [hu, g, if_neg (by omega)]
    step as ⟨c, hc⟩
    have hc : c = true ↔ ¬ (x.val[i.val]!).val < q := by
      rw [hc, decide_eq_true_iff, ← hu]; unfold mldsa.ring.Q; scalar_tac
    split
    · rename_i y
      step as ⟨j, hj⟩
      step with spare_spec A form key j false as ⟨v, hv⟩
      step as ⟨s', hs⟩
      refine ⟨_, rfl, by simp [hs, l], fun w => ?_⟩
      rw [hs, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      by_cases d : w = i.val
      · subst d; rw [if_pos rfl, if_pos ⟨by omega, hc.1 y⟩, hv, hj]
      · rw [if_neg d, g w]; exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · rename_i y
      refine (spec_ok _).2 ⟨_, rfl, l, fun w => ?_⟩
      rw [g w]
      by_cases d : w = i.val
      · subst d; rw [if_neg (by omega), if_neg fun k => y (hc.2 k.2)]
      · exact if_congr (and_congr_left fun _ => by omega) rfl rfl
  · rintro it it' s e ⟨l, g⟩
    simp only [draw.short.mend_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, l, fun i hi => ?_⟩
    rw [g i]
    by_cases c : (x.val[i]!).val < q
    · rw [if_neg fun k => k.2 c, if_pos c]
    · rw [if_pos ⟨by simpa using hi, c⟩, if_neg c]
/-- String number i of some words. -/
private def half (words : List U64) (i : ℕ) : ℕ := (words[i / 2]!).val / 2 ^ (32 * (i % 2)) % 2 ^ 23
private theorem top_bit {c y d : U32} (hc : c.val = 8380416) (hy : y.val < 2 ^ 23) (hd : d = core.num.U32.wrapping_sub c y) (h : d.val.testBit 31 = false) :
    y.val < q := by
  rw [hd, core.num.U32.wrapping_sub_val_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  simp only [UScalar.size, UScalarTy.numBits, decide_eq_false_iff_not] at h
  simp only [q]
  omega
private theorem split_loop_spec (words : Slice U64) (x : Slice U32) (h : x.val.length = 2 * words.val.length) :
    draw.short.split_loop ⟨0#usize, words.len⟩ words x 0#u32 ⦃ r o => r.val.length = x.val.length ∧
      ∀ i < 2 * words.val.length, (r.val[i]!).val = half words.val i ∧ (o.val.testBit 31 = false → half words.val i < q) ⦄ := by
  have big := x.property
  have hQ : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
  unfold draw.short.split_loop
  refine index_loop _ (fun k (r : Slice U32 × U32) => r.1.val.length = x.val.length ∧
    ∀ i < 2 * k, (r.1.val[i]!).val = half words.val i ∧ (r.2.val.testBit 31 = false → half words.val i < q)) _ _ _ (x, 0#u32) (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, o⟩ hi e ⟨l, g⟩
    have hi : i.val < words.val.length := by simpa using hi
    dsimp only at l g
    simp only [draw.short.split_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec words i hi as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step as ⟨low, hlow⟩
    step with Residue.slice_at_spec words i hi as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    step as ⟨v2, hv2⟩
    step as ⟨high, hhigh⟩
    step as ⟨j, hj⟩
    step as ⟨s1, hs1⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨s2, hs2⟩
    step as ⟨c1, hc1⟩
    step as ⟨d1, hd1⟩
    step as ⟨c2, hc2⟩
    step as ⟨d2, hd2⟩
    step as ⟨d, hd⟩
    step as ⟨o1, ho1⟩
    have e0 : low.val = half words.val (2 * i.val) := by
      rw [hlow, Scalar.and_low (k := 23) rfl, hu1, UScalar.cast_val_eq, hu, half, show 2 * i.val / 2 = i.val by omega,
        show 2 * i.val % 2 = 0 by omega]
      simp only [UScalarTy.numBits]; omega
    have e1 : high.val = half words.val (2 * i.val + 1) := by
      rw [hhigh, Scalar.and_low (k := 23) rfl, hv2, UScalar.cast_val_eq, hv1, hv, half, show (2 * i.val + 1) / 2 = i.val by omega,
        show (2 * i.val + 1) % 2 = 1 by omega, Nat.shiftRight_eq_div_pow]
      simp only [UScalarTy.numBits]; omega
    have lt : ∀ n, half words.val n < 2 ^ 23 := fun n => Nat.mod_lt _ (by norm_num)
    have top : o1.val.testBit 31 = false → o.val.testBit 31 = false ∧ low.val < q ∧ high.val < q := fun k => by
      rw [ho1, UScalar.val_or, hd, UScalar.val_or, Nat.testBit_or, Nat.testBit_or] at k
      simp only [Bool.or_eq_false_iff] at k
      exact ⟨k.1, top_bit (by omega) (e0 ▸ lt _) hd1 k.2.1, top_bit (by omega) (e1 ▸ lt _) hd2 k.2.2⟩
    refine ⟨_, rfl, by simp [hs2, hs1, l], fun n hn => ?_⟩
    dsimp only
    rw [hs2, Slice.set_val_eq, hs1, Slice.set_val_eq, get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by omega)]
    split_ifs with a b
    · rw [a, hj2, hj1, ← e1]; exact ⟨rfl, fun k => (top k).2.2⟩
    · rw [b, hj, ← e0]; exact ⟨rfl, fun k => (top k).2.1⟩
    · exact ⟨(g n (by omega)).1, fun k => (g n (by omega)).2 (top k).1⟩
  · rintro it it' ⟨s, o⟩ e ⟨l, g⟩
    simp only [draw.short.split_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, by simpa using g⟩
private theorem split_spec (x : Slice U32) (words : Slice U64) (h : 2 * words.val.length ≤ x.val.length) :
    draw.short.split x words ⦃ b r => r.val.length = x.val.length ∧
      ∀ i < 2 * words.val.length, (r.val[i]!).val = half words.val i ∧ (b = false → half words.val i < q) ⦄ := by
  have big := x.property
  unfold draw.short.split
  step as ⟨n, hn⟩
  have hn : n.val = 2 * words.val.length := by simpa using hn
  step as ⟨y, back, y1, y2, y3⟩
  have ly : y.val.length = 2 * words.val.length := by rw [← hn]; exact y2
  step with split_loop_spec words y ly as ⟨r, o, r1, r2⟩
  step as ⟨t, ht⟩
  step as ⟨t', ht'⟩
  refine ⟨by rw [y3, List.length_setSlice!], fun i hi => ⟨?_, fun k => (r2 i hi).2 ?_⟩⟩
  · rw [y3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, (r2 i hi).1]
  · have k : ¬ t.val = 1 := fun c => by simp [ht', UScalar.eq_equiv, c] at k
    have : o.val < 2 ^ 32 := by scalar_tac
    rw [ht, Nat.shiftRight_eq_div_pow] at k
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    omega
private theorem join_inner (W : Words64) (run narrow : Slice U64) (m n len a : Usize) (hm : m.val ≤ 8) (hn : n.val = m.val + 1)
    (hr : run.val.length = (m.val + 1) * len.val) (ha : a.val < 2 ^ m.val) (hl : (a.val + 1) * len.val ≤ narrow.val.length) :
    draw.short.join_loop0_loop0 ⟨0#usize, n⟩ run narrow m len a ⦃ r => r.val.length = run.val.length ∧ ∀ c ≤ m.val, ∀ w < len.val,
      bitsK (r.val[c * len.val + w]!).val = bitsK (run.val[c * len.val + w]!).val +
        bitK ((a.val + 2 ^ m.val).testBit c) • bitsK (narrow.val[a.val * len.val + w]!).val ⦄ := by
  have w64 : System.Platform.numBits = 64 := W
  have big := run.property
  have big' := narrow.property
  unfold draw.short.join_loop0_loop0
  refine index_loop _ (fun k r => r.val.length = run.val.length ∧ ∀ c ≤ m.val, ∀ w < len.val,
      bitsK (r.val[c * len.val + w]!).val = bitsK (run.val[c * len.val + w]!).val +
        bitK (decide (c < k) && (a.val + 2 ^ m.val).testBit c) • bitsK (narrow.val[a.val * len.val + w]!).val) _ _ _ run (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨l, g⟩
    have hcl : (c.val + 1) * len.val ≤ (m.val + 1) * len.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hcl hl
    simp only [draw.short.join_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have p8 : 2 ^ m.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm
    have e1 : i1.val = a.val + 2 ^ m.val := by
      have : i.val = 1 * 2 ^ m.val := by
        rw [hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w64]; omega
      rw [hi1, Scalar.or_high ha this, one_mul]
    have hbit : i3 = 1#usize ↔ (a.val + 2 ^ m.val).testBit c.val = true := by
      rw [UScalar.eq_equiv, hi3, UScalar.val_and, hi2, e1, ← shr_and_one]; rfl
    split
    · rename_i one
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      have : i5.val * len.val = c.val * len.val + len.val := by rw [h5, Nat.add_mul, one_mul]
      step as ⟨i6, h6⟩
      step as ⟨into, back, g1, g2, g3⟩
      step as ⟨i7, h7⟩
      step as ⟨i8, h8⟩
      have : i8.val * len.val = a.val * len.val + len.val := by rw [h8, Nat.add_mul, one_mul]
      step as ⟨i9, h9⟩
      step as ⟨src, g4, g5⟩
      have l1 : into.val.length = len.val := by have : into.val.length = _ := g2; omega
      have l2 : src.val.length = len.val := by have : src.val.length = _ := g5; omega
      step with add_words_spec into src (by omega) as ⟨r, g6, g7⟩
      rw [g1, g4, h4, h7, show i6.val = c.val * len.val + len.val by omega, show i9.val = a.val * len.val + len.val by omega] at g7
      have hs : (back r).val = s.val.setSlice! (c.val * len.val) r.val := by rw [g3, h4]; simp
      refine ⟨_, rfl, by rw [hs, List.length_setSlice!, l], fun d hd w hw => ?_⟩
      rw [hs, getElem!_set_plane (c := a.val) (v := narrow.val) (by omega) hl (by omega)
        (fun t ht => by rw [g7 t, if_pos (by rw [List.slice_length]; omega)]) d w hw]
      split_ifs with k
      · subst k
        rw [UScalar.val_xor, bitsK_xor, g _ hd w hw, hbit.1 one]; simp
      · rw [g d hd w hw, show decide (d < c.val + 1) = decide (d < c.val) from decide_eq_decide.2 (by omega)]
    · rename_i one
      refine (spec_ok _).2 ⟨_, rfl, l, fun d hd w hw => ?_⟩
      rw [g d hd w hw]
      by_cases k : d = c.val
      · subst k; simp [show (a.val + 2 ^ m.val).testBit c.val = false by simpa using mt hbit.2 one]
      · rw [show decide (d < c.val + 1) = decide (d < c.val) from decide_eq_decide.2 (by omega)]
  · rintro it it' s e ⟨l, g⟩
    simp only [draw.short.join_loop0_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, l, fun c hc w hw => ?_⟩
    rw [g c hc w hw, decide_eq_true (by omega : c < n.val), Bool.true_and]
theorem join_spec (W : Words64) (run narrow : Slice U64) (m len : Usize) (hm : m.val ≤ 8) (h0 : 0 < len.val)
    (hr : run.val.length = (m.val + 1) * len.val) (hn : narrow.val.length = 2 ^ m.val * len.val) :
    draw.short.join run narrow m len ⦃ r => r.val.length = run.val.length ∧ ∀ c ≤ m.val, ∀ w < len.val,
      bitsK (r.val[c * len.val + w]!).val = bitsK (run.val[c * len.val + w]!).val +
        ∑ a ∈ Finset.range (2 ^ m.val), bitK ((a + 2 ^ m.val).testBit c) • bitsK (narrow.val[a * len.val + w]!).val ⦄ := by
  unfold draw.short.join
  step as ⟨n, e⟩
  have e : n.val = 2 ^ m.val := by rw [e]; simp [hn, Nat.mul_div_cancel _ h0]
  unfold draw.short.join_loop0
  refine index_loop _ (fun k r => r.val.length = run.val.length ∧ ∀ c ≤ m.val, ∀ w < len.val,
      bitsK (r.val[c * len.val + w]!).val = bitsK (run.val[c * len.val + w]!).val +
        ∑ a ∈ Finset.range k, bitK ((a + 2 ^ m.val).testBit c) • bitsK (narrow.val[a * len.val + w]!).val) _ _ _ run (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro a it it' s ha ee ⟨l, g⟩
    simp only [draw.short.join_loop0.body, ee, bind_tc_ok]
    step as ⟨i, hi⟩
    step with join_inner W s narrow m i len a hm hi (l ▸ hr) (e ▸ ha) (hn ▸ Nat.mul_le_mul_right _ (by omega)) as ⟨r, r1, r2⟩
    exact ⟨_, rfl, r1.trans l, fun c hc w hw => by rw [r2 c hc w hw, g c hc w hw, Finset.sum_range_succ, add_assoc]⟩
  · rintro it it' s ee ⟨l, g⟩
    simp only [draw.short.join_loop0.body, ee, bind_tc_ok]
    rw [e] at g
    exact ⟨_, rfl, l, g⟩
/-- The strings from number 2 p on join the weighted sums, and the plain ones if the values are known. -/
theorem add_strings_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (sums : draw.short.Sums) (words : Slice U64) (x : Slice U32)
    (weight : U32) (form : keys.Long) (key : Array U8 64#usize) (a : Usize) {len p : ℕ} (hn : sums.narrow.val.val.length = 2 * len)
    (hl : len ≤ 2 * words.val.length) (hx : 2 * words.val.length ≤ x.val.length) (ha : a.val = 2 * p) (hb : a.val + len < 2 ^ 60)
    (hw : ∀ w < words.val.length, (words.val[w]!).val = wordAt (longTape aes form (bytes key.val)) (p + w)) (hq : weight.val < q)
    (hs : ∀ i < len, (sums.narrow.val.val[i]!).val + q * q < 2 ^ 64)
    (ho : sums.own = true → ∀ i < len, (sums.narrow.val.val[len + i]!).val + q < 2 ^ 64) :
    draw.short.add_strings sums words x weight form key a ⦃ s x' => s.own = sums.own ∧ s.wide = sums.wide ∧
      s.narrow.val.val.length = 2 * len ∧ x'.val.length = x.val.length ∧ ∀ i < len,
        (s.narrow.val.val[i]!).val = (sums.narrow.val.val[i]!).val + residueAt aes form (bytes key.val) (a.val + i) * weight.val ∧
        (s.narrow.val.val[len + i]!).val = (sums.narrow.val.val[len + i]!).val +
          if sums.own then residueAt aes form (bytes key.val) (a.val + i) else 0 ⦄ := by
  have str : ∀ i < len, half words.val i = string (longTape aes form (bytes key.val)) (a.val + i) := fun i hi => by
    rw [half, hw _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with c | c
    · rw [c, show a.val + i = 2 * (p + i / 2) by omega, string_low]; simp
    · rw [c, show a.val + i = 2 * (p + i / 2) + 1 by omega, string_high]
  unfold draw.short.add_strings
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨n, e⟩
  have e : n.val = len := by rw [e]; simp [hn]
  step with split_spec x words hx as ⟨b, x1, l1, g1⟩
  have mid : (if b = true then do
        let (s, index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U32) x1 { «end» := n }
        let s1 ← draw.short.mend s form key a
        ok (index_mut_back s1)
      else ok x1) ⦃ r => r.val.length = x.val.length ∧ ∀ i < len, (r.val[i]!).val = residueAt aes form (bytes key.val) (a.val + i) ⦄ := by
    split
    · have : n.val ≤ x1.length := by show _ ≤ x1.val.length; omega
      step as ⟨y, back, y1, y2, y3⟩
      have ly : y.val.length = len := by rw [← e]; exact y2
      step with mend_spec W A y form key a (by omega) as ⟨r, r1, r2⟩
      refine ⟨by rw [y3, List.length_setSlice!, l1], fun i hi => ?_⟩
      rw [y3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, r2 i (by omega), y1,
        List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, (g1 i (by omega)).1, str i hi, residueAt]
    · rename_i c
      refine (spec_ok _).2 ⟨l1, fun i hi => ?_⟩
      have := (g1 i (by omega)).2 (by simpa using c)
      rw [(g1 i (by omega)).1, residueAt, ← str i hi, if_pos this]
  refine spec_bind mid fun x2 ⟨l2, g2⟩ => ?_
  have : n.val ≤ sums.narrow.val.length := by show _ ≤ sums.narrow.val.val.length; omega
  step as ⟨s, back, s1, s2, s3⟩
  have : n.val ≤ x2.length := by show _ ≤ x2.val.length; omega
  step as ⟨y, y1, y2⟩
  have ls : s.val.length = len := by rw [← e]; exact s2
  have ly : y.val.length = len := by rw [← e]; exact y2
  have es : ∀ i < len, s.val[i]! = sums.narrow.val.val[i]! := fun i hi => by rw [s1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  have ey : ∀ i < len, (y.val[i]!).val = residueAt aes form (bytes key.val) (a.val + i) := fun i hi => by
    rw [y1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, g2 i hi]
  step with add_weighed_spec s y weight (by omega) (fun i hi => by
    have := Nat.mul_le_mul (residueAt_lt aes form (bytes key.val) (a.val + i)).le hq.le
    have := hs i (by omega)
    rw [es i (by omega), ey i (by omega)]; omega) as ⟨r, r1, r2⟩
  have lb : (back r).val.length = 2 * len := by rw [s3, List.length_setSlice!, hn]
  have : n.val ≤ (back r).length := by show _ ≤ (back r).val.length; omega
  step as ⟨t, back', t1, t2, t3⟩
  have lt : t.val.length = len := by have : t.val.length = (back r).val.length - _ := t2; omega
  step as ⟨o, eo⟩
  have eo : o.val * n.val = if sums.own then len else 0 := by rw [eo, e]; cases sums.own <;> simp
  have : o.val * n.val ≤ len := by rw [eo]; split <;> omega
  have := n.hmax
  step as ⟨j, hj⟩
  have : j.val ≤ x2.length := by show _ ≤ x2.val.length; omega
  step as ⟨z, z1, z2⟩
  have lz : z.val.length = if sums.own then len else 0 := by rw [← eo, ← hj]; exact z2
  have et : ∀ i < len, t.val[i]! = sums.narrow.val.val[len + i]! := fun i hi => by
    rw [t1, List.getElem!_drop, e, s3, List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
  have ez : ∀ i < z.val.length, (z.val[i]!).val = residueAt aes form (bytes key.val) (a.val + i) := fun i hi => by
    have : z.val.length = j.val := z2
    rw [z1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, g2 i (by omega)]
  step with add_weighed_spec t z 1#u32 (by rw [lz]; split <;> omega) (fun i hi => by
    have c : sums.own = true ∧ i < len := by rw [lz] at hi; split at hi <;> simp_all
    have := residueAt_lt aes form (bytes key.val) (a.val + i)
    have := ho c.1 i c.2
    rw [et i c.2, ez i hi, show (1#u32).val = 1 from rfl]; omega) as ⟨u, u1, u2⟩
  refine ⟨by rw [t3, List.length_setSlice!, lb], l2, fun i hi => ⟨?_, ?_⟩⟩
  · rw [t3, List.getElem!_setSlice!_prefix _ _ _ _ (by omega), s3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, r2,
      if_pos (by omega), es i hi, ey i hi]
  · rw [t3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), show len + i - n.val = i by omega, u2, et i hi]
    cases c : sums.own
    · simp [lz, c]
    · rw [if_pos (by simp [lz, c, hi]), ez i (by simp [lz, c, hi])]; simp

end Refine.SeedEngine.Batch.Proof.Draw
