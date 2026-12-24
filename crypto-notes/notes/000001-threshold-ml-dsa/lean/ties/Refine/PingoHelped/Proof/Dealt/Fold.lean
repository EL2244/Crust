import Refine.PingoHelped.Proof.Dealt.Bodies
import Refine.Pingo.Proof.Bodies.Lanes
/-! # The folding -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open ControlFlow Finset
open AdjoinRoot (of)
open Glaze (loop_turn)

theorem AreK.get {l v} (h : AreK l v) (i : ℕ) (hi : i < l.length) : IsK l[i] v[i]! := by
  rw [getElem!_pos v i (h.length ▸ hi)]; exact List.forall₂_iff_get.1 h |>.2 i hi _
theorem AreK.index {s : Slice fp.Ext} {v} (h : AreK s.val v) (i : Usize) (hi : i.val < s.length) : s.index_usize i ⦃ r => IsK r v[i.val]! ⦄ := by
  step as ⟨r, hr⟩; exact hr ▸ h.get _ hi
theorem AreK.vindex {s : alloc.vec.Vec fp.Ext} {v} (h : AreK s.val v) (i : Usize) (hi : i.val < s.length) :
    s.index_usize i ⦃ r => IsK r v[i.val]! ⦄ := by
  step as ⟨r, hr⟩; exact hr ▸ h.get _ hi
/-- The places that meet P hold the values X. -/
def On (l : List fp.Ext) (P : ℕ → Prop) (X : ℕ → K) : Prop := ∀ i (h : i < l.length), P i → IsK l[i] (X i)
theorem On.index {s : alloc.vec.Vec fp.Ext} {P X} (h : On s.val P X) (i : Usize) (hi : i.val < s.length) (hp : P i.val) :
    s.index_usize i ⦃ r => IsK r (X i.val) ⦄ := by
  step as ⟨r, hr⟩; exact hr ▸ h _ hi hp
theorem On.set {l P Q X Y a} (h : On l P X) (j : ℕ) (ha : IsK a (Y j)) (hq : ∀ i, Q i → i ≠ j → P i ∧ X i = Y i) : On (l.set j a) Q Y := by
  intro i hi q
  rw [List.getElem_set]; split
  · subst i; exact ha
  · obtain ⟨u, e⟩ := hq i q (Ne.symm ‹_›); exact e ▸ h i _ u
theorem On.mono {l P Q X Y} (h : On l P X) (hq : ∀ i, Q i → P i ∧ X i = Y i) : On l Q Y := fun i hi q => (hq i q).2 ▸ h i hi (hq i q).1

theorem put_spec (v : Slice fp.Ext) {w} (h : AreK v.val w) (out : alloc.vec.Vec U8) (ho : out.length + 30 * v.length ≤ Usize.max) :
    fold.put v out ⦃ r => bytes r.val = bytes out.val ++ w.flatMap putK ⦄ := by
  unfold fold.put fold.put_loop
  have l := h.length
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ (w.take k).flatMap putK ∧ o.length = out.length + 30 * k)
    _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro k it it' o hk q ⟨h1, h2⟩
    have hk : k.val < v.length := by simpa using hk
    simp only [fold.put_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    step with h.index k hk as ⟨e, he⟩
    step with kencode_spec he o (by omega) as ⟨o1, g⟩
    have := congrArg List.length g
    simp only [bytes_length, List.length_append, putK_length] at this
    refine ⟨_, rfl, ?_, by simp only [alloc.vec.Vec.length] at h2 ⊢; omega⟩
    rw [g, h1, List.take_succ_eq_append_getElem (l ▸ hk), getElem!_pos _ _ (l ▸ hk), List.flatMap_append, List.flatMap_singleton, List.append_assoc]
  · rintro it it' o q ⟨h1, -⟩
    simp only [fold.put_loop.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l])] at h1⟩
theorem fold_bytes_spec {e x} (h : IsK e x) : fold.bytes e ⦃ r => bytes r.val = putK x ∧ r.length = 30 ⦄ := by
  unfold fold.bytes
  refine spec_mono (kencode_spec h _ (by have := @usize_big; simp; omega)) fun r hr => ?_
  have := congrArg List.length hr
  exact ⟨by simpa using hr, by simpa [putK_length] using this⟩
theorem level_byte (n : Usize) (hn : n.val < 255) : UScalar.cast .U8 n + 1#u8 ⦃ b => bytes [b] = le 1 (n.val + 1) ⦄ := by
  have c : (UScalar.cast .U8 n).val = n.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨b, hb⟩
  rw [← c, ← hb, le_one]; rfl
variable {s : Str} {l : String}
attribute [local irreducible] Glaze.stream drawK putK Mldsa.read
theorem level_runs (hs : Named s l) (n : Usize) (hn : n.val < 255) (h : Digest) {a b x y} (ha : IsK a x) (hb : IsK b y) :
    Runs (fold.level s n h a b) (level l n.val (bytes h.val) x y) fun r t => IsK r.1 t.2 ∧ bytes r.2.val = t.1 := by
  unfold fold.level level
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  have full : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) h () = ok h.to_slice := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index]
  refine Runs.step (spec_mono (level_byte n hn) fun i hi => ?_)
  simp only [full, bind_tc_ok]
  refine Runs.step (spec_mono (fold_bytes_spec ha) fun v ⟨v1, v2⟩ => Runs.step (spec_mono (fold_bytes_spec hb) fun w ⟨w1, w2⟩ => ?_))
  refine Runs.step (spec_mono (Bd.xof_spec hs _ (by simp [Slice.length, alloc.vec.Vec.length] at v2 w2 ⊢; omega)) fun d hd => Runs.step ?_)
  have e : parts (Array.make 4#usize [(Array.make 1#usize [i]).to_slice, h.to_slice, v.deref, w.deref]).to_slice.val =
      [le 1 (n.val + 1), bytes h.val, putK x, putK y] := by simp [parts, ← hi, ← v1, ← w1]
  rw [e] at hd
  refine spec_mono (Mldsa.squeeze_spec d _ hd) ?_
  rintro ⟨d', o⟩ ⟨o1, o2, o3⟩
  have l64 : h.val.length = 64 := h.property
  simp only [Array.val_to_slice, l64, zero_add, uncurry_apply_pair] at o1 o2 o3 ⊢
  generalize stream cshake l _ = f at o2 o3 ⊢
  refine (kdraw_runs (i := 64) o3).map ?_
  rintro ⟨c, _⟩ ⟨z, _⟩ - ⟨g, -⟩
  exact (spec_ok _).2 ⟨g, by rw [← o2, Array.from_slice_val _ _ o1]⟩

attribute [local irreducible] level

/-! ## The prover -/

theorem sums_spec (v u : alloc.vec.Vec fp.Ext) (m : Usize) {X Y} (lv : 2 * m.val ≤ v.length) (lu : 2 * m.val ≤ u.length)
    (hv : On v.val (· < 2 * m.val) X) (hu : On u.val (· < 2 * m.val) Y) :
    fold.prove_loop0_loop0 ⟨0#usize, m⟩ v u m fp.Ext.ZERO fp.Ext.ZERO ⦃ r => r.1.length = v.length ∧ r.2.1.length = u.length ∧
      On r.1.val (· < 2 * m.val) (fun i => if m.val ≤ i then X i - X (i - m.val) else X i) ∧
      On r.2.1.val (· < 2 * m.val) (fun i => if m.val ≤ i then Y i - Y (i - m.val) else Y i) ∧ IsK r.2.2.1 (∑ i ∈ range m.val, X i * Y i) ∧
      IsK r.2.2.2 (∑ i ∈ range m.val, (2 * X (m.val + i) - X i) * (2 * Y (m.val + i) - Y i)) ⦄ := by
  unfold fold.prove_loop0_loop0
  have := v.property
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.Ext × alloc.vec.Vec fp.Ext × fp.Ext × fp.Ext) => r.1.length = v.length ∧ r.2.1.length = u.length ∧
      On r.1.val (· < 2 * m.val) (fun i => if m.val ≤ i ∧ i < m.val + k then X i - X (i - m.val) else X i) ∧
      On r.2.1.val (· < 2 * m.val) (fun i => if m.val ≤ i ∧ i < m.val + k then Y i - Y (i - m.val) else Y i) ∧ IsK r.2.2.1 (∑ i ∈ range k, X i * Y i) ∧
      IsK r.2.2.2 (∑ i ∈ range k, (2 * X (m.val + i) - X i) * (2 * Y (m.val + i) - Y i))) _ _ _ _ (by simp)
    ⟨rfl, rfl, hv.mono fun i q => ⟨q, (if_neg (by simp)).symm⟩, hu.mono fun i q => ⟨q, (if_neg (by simp)).symm⟩, by simpa using isK_zero,
      by simpa using isK_zero⟩ ?_ ?_
  · rintro k it it' ⟨a, b, s0, s2⟩ hk q ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [fold.prove_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index] at h1 h2 h3 h4 h5 h6 ⊢
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (show m + k ⦃ j => j.val = m.val + k.val ⦄ by step; assumption)
    obtain ⟨x1, e1, g1⟩ := spec_imp_exists (h3.index j (by omega) (by omega))
    obtain ⟨x0, e0, g0⟩ := spec_imp_exists (h3.index k (by omega) (by omega))
    obtain ⟨y1, f1, k1⟩ := spec_imp_exists (h4.index j (by omega) (by omega))
    obtain ⟨y0, f0, k0⟩ := spec_imp_exists (h4.index k (by omega) (by omega))
    simp only [if_neg (show ¬ (m.val ≤ j.val ∧ j.val < m.val + k.val) by omega), if_neg (show ¬ (m.val ≤ k.val ∧ k.val < m.val + k.val) by omega)] at g1 g0 k1 k0
    simp only [ej, e1, e0, f1, f0, bind_tc_ok]
    step with ksub_spec g1 g0 as ⟨dx, hx⟩
    step with ksub_spec k1 k0 as ⟨dy, hy⟩
    step with kmul_spec g0 k0 as ⟨_, p0⟩
    step with kadd_spec h5 p0 as ⟨t0, q0⟩
    step with kadd_spec g1 hx as ⟨_, p1⟩
    step with kadd_spec k1 hy as ⟨_, p2⟩
    step with kmul_spec p1 p2 as ⟨_, p3⟩
    step with kadd_spec h6 p3 as ⟨t2, q2⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨_, back', _, hb'⟩
    subst hb hb'
    refine ⟨_, rfl, by simpa using h1, by simpa using h2, ?_, ?_, by rwa [sum_range_succ], by rw [sum_range_succ, ← hj]; convert q2 using 3 <;> ring⟩
    · rw [alloc.vec.Vec.set_val_eq]
      exact h3.set _ (by rw [if_pos (by omega), show j.val - m.val = k.val by omega]; exact hx) fun i c n => ⟨c, if_congr (by omega) rfl rfl⟩
    · rw [alloc.vec.Vec.set_val_eq]
      exact h4.set _ (by rw [if_pos (by omega), show j.val - m.val = k.val by omega]; exact hy) fun i c n => ⟨c, if_congr (by omega) rfl rfl⟩
  · rintro it it' ⟨a, b, s0, s2⟩ q ⟨h1, h2, h3, h4, h5⟩
    simp only [fold.prove_loop0_loop0.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, h2, h3.mono fun i c => ⟨c, if_congr (by omega) rfl rfl⟩, h4.mono fun i c => ⟨c, if_congr (by omega) rfl rfl⟩, h5⟩
theorem halves_spec (v u : alloc.vec.Vec fp.Ext) (m : Usize) {X Y c t} (lv : 2 * m.val ≤ v.length) (lu : 2 * m.val ≤ u.length)
    (hv : On v.val (· < 2 * m.val) X) (hu : On u.val (· < 2 * m.val) Y) (hc : IsK c t) :
    fold.prove_loop0_loop1 ⟨0#usize, m⟩ v u m c ⦃ r => r.1.length = v.length ∧ r.2.length = u.length ∧
      On r.1.val (· < m.val) (fun i => X i + t * X (m.val + i)) ∧ On r.2.val (· < m.val) (fun i => Y i + t * Y (m.val + i)) ⦄ := by
  unfold fold.prove_loop0_loop1
  have := v.property
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.Ext × alloc.vec.Vec fp.Ext) => r.1.length = v.length ∧ r.2.length = u.length ∧
      On r.1.val (· < 2 * m.val) (fun i => if i < k then X i + t * X (m.val + i) else X i) ∧
      On r.2.val (· < 2 * m.val) (fun i => if i < k then Y i + t * Y (m.val + i) else Y i)) _ _ _ _ (by simp)
    ⟨rfl, rfl, hv.mono fun i q => ⟨q, (if_neg (by simp)).symm⟩, hu.mono fun i q => ⟨q, (if_neg (by simp)).symm⟩⟩ ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk q ⟨h1, h2, h3, h4⟩
    simp only [fold.prove_loop0_loop1.body, q, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index] at h1 h2 h3 h4 ⊢
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (show m + k ⦃ j => j.val = m.val + k.val ⦄ by step; assumption)
    obtain ⟨x1, e1, g1⟩ := spec_imp_exists (h3.index j (by omega) (by omega))
    obtain ⟨x0, e0, g0⟩ := spec_imp_exists (h3.index k (by omega) (by omega))
    obtain ⟨y1, f1, k1⟩ := spec_imp_exists (h4.index j (by omega) (by omega))
    obtain ⟨y0, f0, k0⟩ := spec_imp_exists (h4.index k (by omega) (by omega))
    simp only [if_neg (show ¬ j.val < k.val by omega), if_neg (lt_irrefl k.val)] at g1 g0 k1 k0
    simp only [ej, e1, e0, f1, f0, bind_tc_ok]
    step with kmul_spec hc g1 as ⟨_, p0⟩
    step with kadd_spec g0 p0 as ⟨x, hx⟩
    step as ⟨_, back, _, hb⟩
    step with kmul_spec hc k1 as ⟨_, p1⟩
    step with kadd_spec k0 p1 as ⟨y, hy⟩
    step as ⟨_, back', _, hb'⟩
    subst hb hb'
    refine ⟨_, rfl, by simpa using h1, by simpa using h2, ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq]
      exact h3.set _ (by rw [if_pos (by omega), ← hj]; exact hx) fun i c n => ⟨c, if_congr (by omega) rfl rfl⟩
    · rw [alloc.vec.Vec.set_val_eq]
      exact h4.set _ (by rw [if_pos (by omega), ← hj]; exact hy) fun i c n => ⟨c, if_congr (by omega) rfl rfl⟩
  · rintro it it' ⟨a, b⟩ q ⟨h1, h2, h3, h4⟩
    simp only [fold.prove_loop0_loop1.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, h2, h3.mono fun i c => ⟨by omega, if_pos c⟩, h4.mono fun i c => ⟨by omega, if_pos c⟩⟩
theorem power_spec (hw : Words64) (n : Usize) (h : n.val ≤ 24) : 1#usize <<< n ⦃ m => m.val = 2 ^ n.val ⦄ := by
  have b : System.Platform.numBits = 64 := hw
  step as ⟨m, hm, _⟩
  have : 2 ^ n.val ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h
  rw [hm, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, b]; omega)
theorem turn_runs (hw : Words64) (hs : Named s l) (k : Usize) (hk : k.val ≤ 24) (μ : Slice fp.Fp) {w} (hμ : AreFp μ.val w) (lw : 6 * k.val ≤ w.length)
    {r : ℕ} {it it' : Span} {n : Usize} (e : nextOf it = ok (some n, it')) (v u : alloc.vec.Vec fp.Ext) (h) (out : alloc.vec.Vec fp.Ext) {X Y o}
    (h2 : n.val + (r + 1) = k.val) (lv : 2 ^ (r + 1) ≤ v.length) (lu : 2 ^ (r + 1) ≤ u.length) (hv : On v.val (· < 2 ^ (r + 1)) X)
    (hu : On u.val (· < 2 ^ (r + 1)) Y) (ho : AreK out.val o) (lo : o.length = 2 * n.val) :
    let a := ∑ i ∈ range (2 ^ r), X i * Y i - kAt w (6 * n.val)
    let b := ∑ i ∈ range (2 ^ r), (2 * X (2 ^ r + i) - X i) * (2 * Y (2 ^ r + i) - Y i) - kAt w (6 * n.val + 3)
    Runs (fold.prove_loop0.body s k μ it v u h out) (level l n.val (bytes h.val) a b) fun x t => ∃ v' u' h' out', x = cont (it', v', u', h', out') ∧
      2 ^ r ≤ v'.length ∧ 2 ^ r ≤ u'.length ∧ On v'.val (· < 2 ^ r) (fun i => X i + t.2 * (X (2 ^ r + i) - X i)) ∧
      On u'.val (· < 2 ^ r) (fun i => Y i + t.2 * (Y (2 ^ r + i) - Y i)) ∧ bytes h'.val = t.1 ∧ AreK out'.val (o ++ [a, b]) := by
  have m := hw.max
  have lμ := hμ.length
  have lo' := ho.length
  simp only [fold.prove_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ct.open]
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  refine Runs.step (spec_mono (power_spec hw i1 (by omega)) fun p hp => ?_)
  rw [show i1.val = r by omega] at hp
  rw [pow_succ, ← hp, mul_comm] at lv lu hv hu
  rw [← hp]
  refine Runs.step (spec_mono (sums_spec v u p lv lu hv hu) ?_)
  rintro ⟨v2, u2, s0, s2⟩ ⟨l1, l2, g1, g2, g3, g4⟩
  simp only [uncurry_apply_pair] at l1 l2 g1 g2 g3 g4 ⊢
  refine Runs.step ?_
  step as ⟨j, hj⟩
  refine Runs.step (spec_mono (kat_spec μ j hμ (by simp only [Slice.length]; omega)) fun a ha => Runs.step (spec_mono (ksub_spec g3 ha) fun lo' hlo => ?_))
  refine Runs.step ?_
  step as ⟨o1, ho1⟩
  refine Runs.step ?_
  step as ⟨j1, hj1⟩
  refine Runs.step ?_
  step as ⟨j2, hj2⟩
  refine Runs.step (spec_mono (kat_spec μ j2 hμ (by simp only [Slice.length]; omega)) fun b hb =>
    Runs.step (spec_mono (ksub_spec g4 hb) fun hi' hhi => Runs.step ?_))
  have : o1.val.length = 2 * n.val + 1 := by simp [ho1]; omega
  step as ⟨o2, ho2⟩
  have all : AreK o2.val _ := ho2 ▸ ho1 ▸ (ho.snoc hlo).snoc hhi
  have l3 := all.length
  simp only [List.length_append, List.length_singleton] at l3
  refine Runs.step ?_
  step as ⟨q0, hq0⟩
  refine Runs.step (spec_mono (all.vindex q0 (by simp only [alloc.vec.Vec.length]; omega)) fun c0 hc0 => Runs.step ?_)
  step as ⟨q1, hq1⟩
  refine Runs.step ?_
  step as ⟨q2, hq2⟩
  refine Runs.step (spec_mono (all.vindex q2 (by simp only [alloc.vec.Vec.length]; omega)) fun c1 hc1 => ?_)
  rw [show q0.val = o.length by omega] at hc0
  rw [show q2.val = o.length + 1 by omega] at hc1
  simp only [List.append_assoc, List.singleton_append, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    List.getElem?_append_right (Nat.le_add_right _ 1), Nat.sub_self, Nat.add_sub_cancel_left, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hc0 hc1 all
  rw [hj] at hc0
  rw [hj2, hj1] at hc1
  rw [hj, hj2, hj1] at all
  rw [← Option.map_id' (x := level ..)]
  refine (level_runs hs n (by omega) h hc0 hc1).map ?_
  rintro ⟨c, h'⟩ ⟨d, t⟩ - ⟨hc, rfl⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (halves_spec v2 u2 p (by omega) (by omega) g1 g2 hc) ?_
  rintro ⟨v4, u4⟩ ⟨l4, l5, g5, g6⟩
  simp only [uncurry_apply_pair, spec_ok] at l4 l5 g5 g6 ⊢
  exact ⟨_, _, _, _, rfl, by omega, by omega, g5.mono fun i c => ⟨c, by simp [show ¬ p.val ≤ i by omega]⟩,
    g6.mono fun i c => ⟨c, by simp [show ¬ p.val ≤ i by omega]⟩, rfl, all⟩
theorem levels_runs (hw : Words64) (hs : Named s l) (k : Usize) (hk : k.val ≤ 24) (μ : Slice fp.Fp) {w} (hμ : AreFp μ.val w) (lw : 6 * k.val ≤ w.length)
    (r : ℕ) : ∀ (it : Span) (v u : alloc.vec.Vec fp.Ext) h (out : alloc.vec.Vec fp.Ext) X Y o, it.end = k → it.start.val + r = k.val →
      2 ^ r ≤ v.length → 2 ^ r ≤ u.length → On v.val (· < 2 ^ r) X → On u.val (· < 2 ^ r) Y → AreK out.val o → o.length = 2 * it.start.val →
      Runs (fold.prove_loop0 it s k v u h μ out) (folded l w r it.start.val X Y (bytes h.val)) fun a z =>
        ∃ y x, z = y ++ [x] ∧ AreK a.2.val (o ++ y) ∧ a.2.length = 2 * k.val ∧ 0 < a.1.length ∧ On a.1.val (· < 1) fun _ => x := by
  induction r with
  | zero =>
    intro it v u h out X Y o h1 h2 lv lu hv hu ho lo
    obtain ⟨⟨_, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [h1]; omega))
    rw [fold.prove_loop0, loop_turn]
    simp only [fold.prove_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact Runs.ok ⟨[], _, rfl, by simpa, by have := ho.length; simp only [alloc.vec.Vec.length]; omega, lv,
      hv.mono fun i c => ⟨c, by rw [show i = 0 by omega]⟩⟩
  | succ r ih =>
    intro it v u h out X Y o h1 h2 lv lu hv hu ho lo
    obtain ⟨⟨_, it'⟩, e, rfl, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [h1]; omega))
    rw [fold.prove_loop0, loop_turn, folded]
    refine Runs.bind (turn_runs hw hs k hk μ hμ lw e v u h out h2 lv lu hv hu ho lo) ?_
    rintro _ ⟨d, t⟩ - ⟨v', u', h', o', rfl, l1, l2, g1, g2, rfl, all⟩
    have next := ih it' v' u' h' o' _ _ _ (e2.trans h1) (by omega) l1 l2 g1 g2 all (by simp; omega)
    rw [e1, fold.prove_loop0] at next
    revert next
    dsimp only
    rcases folded l w r (it.start.val + 1) _ _ _ with _ | z
    · exact id
    · refine fun next => spec_mono next ?_
      rintro a ⟨y, x, rfl, a1, a2⟩
      exact ⟨_ :: _ :: y, x, rfl, by simpa using a1, a2⟩
theorem on_resize {v : List fp.Ext} {x} (h : AreK v x) (n : ℕ) (hn : x.length ≤ n) : On (v.resize n fp.Ext.ZERO) (· < n) (x.getD · 0) := by
  intro i hi _
  have l := h.length
  simp only [List.resize, ge_iff_le, zero_le, if_true, List.take_of_length_le (l ▸ hn)] at hi ⊢
  by_cases c : i < v.length
  · rw [List.getElem_append_left c, List.getD_eq_getElem _ _ (l ▸ c), ← getElem!_pos x i (l ▸ c)]; exact h.get i c
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getD_eq_default _ _ (by omega)]; exact isK_zero
theorem prove_runs (hw : Words64) (hs : Named s l) (k : Usize) {c y} (h : Digest) (μ : Slice fp.Fp) {w} (hk : k.val ≤ 24) (hc : IsClaim c y)
    (hμ : AreFp μ.val w) (lw : 6 * k.val ≤ w.length) (lx : y.x.length ≤ 2 ^ k.val) (ly : y.y.length ≤ 2 ^ k.val) :
    Runs (fold.prove s k c h μ) (foldProve l k.val y (bytes h.val) w) fun r v => AreK r.val v := by
  unfold fold.prove foldProve
  have m := hw.max
  refine Runs.step (spec_mono (power_spec hw k hk) fun i hi => Runs.step ?_)
  step with alloc.vec.Vec.resize_spec fp.Ext.Insts.CoreCloneClone c.x i fp.Ext.ZERO rfl as ⟨v, hv⟩
  refine Runs.step (spec_mono (power_spec hw k hk) fun j hj => Runs.step ?_)
  step with alloc.vec.Vec.resize_spec fp.Ext.Insts.CoreCloneClone c.y j fp.Ext.ZERO rfl as ⟨u, hu⟩
  refine Runs.step ?_
  step as ⟨a, ha⟩
  refine Runs.step ?_
  step as ⟨b, hb⟩
  rw [← Option.map_id' (x := folded ..)]
  refine (levels_runs hw hs k hk μ hμ lw k.val ⟨0#usize, k⟩ v u h (.with_capacity _ b) _ _ [] rfl (by simp) (by simp [hv, hi]) (by simp [hu, hj])
    (by rw [hv, hi]; exact on_resize hc.1 _ lx) (by rw [hu, hj]; exact on_resize hc.2.1 _ ly) .nil rfl).map ?_
  rintro ⟨v2, o⟩ _ - ⟨z, x, rfl, g1, g2, g3, g4⟩
  simp only [uncurry_apply_pair, ct.open] at g1 g2 g3 g4 ⊢
  step with g4.index 0#usize g3 (by simp) as ⟨e, he⟩
  step as ⟨r, hr⟩
  exact hr ▸ AreK.snoc g1 he

/-! ## The checker -/

theorem spread_spec (v : alloc.vec.Vec fp.Ext) (m : Usize) {W c t} (lv : 2 * m.val ≤ v.length) (hv : On v.val (· < m.val) W) (hc : IsK c t) :
    fold.point_loop1_loop0 ⟨0#usize, m⟩ v m c ⦃ r => r.length = v.length ∧
      On r.val (· < 2 * m.val) fun i => if i < m.val then W i * (1 - t) else W (i - m.val) * t ⦄ := by
  unfold fold.point_loop1_loop0
  have := v.property
  refine index_loop _ (fun k (r : alloc.vec.Vec fp.Ext) => r.length = v.length ∧ On r.val (· < m.val + k)
      fun i => if i < k then W i * (1 - t) else if i < m.val then W i else W (i - m.val) * t) _ _ _ _ (by simp)
    ⟨rfl, hv.mono fun i q => ⟨q, by simp [show i < m.val from q]⟩⟩ ?_ ?_
  · rintro k it it' a hk q ⟨h1, h3⟩
    simp only [fold.point_loop1_loop0.body, q, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index] at h1 h3 ⊢
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (show m + k ⦃ j => j.val = m.val + k.val ⦄ by step; assumption)
    step with h3.index k (by omega) (by omega) as ⟨x, hx⟩
    rw [if_neg (lt_irrefl _), if_pos hk] at hx
    step with kmul_spec hx hc as ⟨y, hy⟩
    simp only [ej, bind_tc_ok]
    step as ⟨_, back, _, hb⟩
    subst hb
    have h4 : On (a.set j y).val (· < m.val + k.val + 1) fun i => if i < k.val then W i * (1 - t) else if i < m.val then W i else W (i - m.val) * t := by
      rw [alloc.vec.Vec.set_val_eq]
      exact h3.set _ (by rw [if_neg (by omega), if_neg (by omega), show j.val - m.val = k.val by omega]; exact hy) fun i c n => ⟨by omega, rfl⟩
    have l : (a.set j y).length = v.length := by simpa using h1
    step with h4.index k (by omega) (by omega) as ⟨x2, hx2⟩
    step with h4.index j (by omega) (by omega) as ⟨y2, hy2⟩
    rw [if_neg (lt_irrefl _), if_pos hk] at hx2
    rw [if_neg (by omega), if_neg (by omega), show j.val - m.val = k.val by omega] at hy2
    step with ksub_spec hx2 hy2 as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    subst hb
    refine ⟨_, rfl, by simpa using h1, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    exact h4.set _ (by rw [if_pos (by omega), mul_one_sub]; exact hz) fun i c n => ⟨c, if_congr (by omega) rfl rfl⟩
  · rintro it it' a q ⟨h1, h3⟩
    simp only [fold.point_loop1_loop0.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, h3.mono fun i c => ⟨by omega, by split <;> rfl⟩⟩
theorem weigh_spec (hw : Words64) (k : Usize) (hk : k.val ≤ 24) (coins v : alloc.vec.Vec fp.Ext) {t} (ht : AreK coins.val t) (lt : t.length = k.val)
    (hv : v.val = List.replicate (2 ^ k.val) fp.Ext.ONE) : fold.point_loop1 ⟨0#usize, k⟩ k coins v ⦃ r => r.length = 2 ^ k.val ∧
      On r.val (· < 2 ^ k.val) fun i => ∏ n ∈ range k.val, if i.testBit (k.val - 1 - n) then t[n]! else 1 - t[n]! ⦄ := by
  unfold fold.point_loop1
  have l := ht.length
  refine index_loop _ (fun e (r : alloc.vec.Vec fp.Ext) => r.length = 2 ^ k.val ∧ On r.val (· < 2 ^ e)
      fun i => ∏ n ∈ range e, if i.testBit n then t[k.val - 1 - n]! else 1 - t[k.val - 1 - n]!) _ _ _ _ (by simp)
    ⟨by simp [hv], fun i h _ => by simpa [hv] using isK_one⟩ ?_ ?_
  · rintro e it it' a he q ⟨h1, h2⟩
    simp only [fold.point_loop1.body, q, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with power_spec hw e (by omega) as ⟨m, hm⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with ht.vindex j (by simp only [alloc.vec.Vec.length]; omega) as ⟨c, hc⟩
    have : 2 ^ (e.val + 1) ≤ 2 ^ k.val := Nat.pow_le_pow_right (by norm_num) he
    step with spread_spec a m (by omega) (hm ▸ h2) hc as ⟨r, r1, r2⟩
    refine ⟨_, rfl, r1.trans h1, r2.mono fun i c => ⟨by omega, ?_⟩⟩
    rw [prod_range_succ, show j.val = k.val - 1 - e.val by omega, hm]
    split
    · rw [Nat.testBit_lt_two_pow ‹_›]; rfl
    · obtain ⟨d, rfl⟩ : ∃ d, i = 2 ^ e.val + d := ⟨i - 2 ^ e.val, by omega⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega), Nat.add_sub_cancel_left]
      exact congrArg₂ _ (prod_congr rfl fun n hn => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hn)]) rfl
  · rintro it it' a q ⟨h1, h2⟩
    simp only [fold.point_loop1.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, h1, h2.mono fun i c => ⟨c, ?_⟩⟩
    rw [← prod_range_reflect]
    exact prod_congr rfl fun n hn => by rw [show k.val - 1 - (k.val - 1 - n) = n by have := mem_range.1 hn; omega]
theorem IsK.first {e : Std.Array fp.Fp 3#usize} {a} (h : IsK e (of _ a)) : e.index_usize 0#usize ⦃ r => IsFp r a ⦄ := by
  obtain ⟨b, _, _, x, y, z, h1, -, -, q, -, e0, -⟩ := h.cases
  rw [e0, spec_ok, (ofK_inj (a := a) (b := 0) (c := 0) (by rw [← q]; simp [ofK])).1]; exact h1
theorem gather_spec (v u wt : alloc.vec.Vec fp.Ext) (n : Usize) {places : List (Fp × K)} {W last a x} (hn : n.val = places.length)
    (hv : AreK v.val (places.map (of _ ·.1) ++ [last])) (hu : AreK u.val (places.map (·.2) ++ [0])) (lw : n.val ≤ wt.length)
    (hw : On wt.val (· < n.val) W) (ha : IsK a x) : fold.point_loop2 ⟨0#usize, n⟩ v u wt a fp.Ext.ZERO ⦃ r =>
      IsK r.1 (x + ∑ i ∈ range n.val, W i * (places.map (of _ ·.1) ++ [last])[i]!) ∧ IsK r.2 (∑ i ∈ range n.val, W i * (places.map (·.2) ++ [0])[i]!) ⦄ := by
  unfold fold.point_loop2
  have l1 := hv.length
  have l2 := hu.length
  simp only [List.length_append, List.length_map, List.length_singleton] at l1 l2
  refine index_loop _ (fun k (r : fp.Ext × fp.Ext) => IsK r.1 (x + ∑ i ∈ range k, W i * (places.map (of _ ·.1) ++ [last])[i]!) ∧
    IsK r.2 (∑ i ∈ range k, W i * (places.map (·.2) ++ [0])[i]!)) _ _ _ _ (by simp) ⟨by simpa, by simpa using isK_zero⟩ ?_ ?_
  · rintro k it it' ⟨b, c⟩ hk q ⟨h1, h2⟩
    simp only [fold.point_loop2.body, q, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index] at h1 h2 ⊢
    obtain ⟨e, ee, he⟩ := spec_imp_exists (hw.index k (by omega) hk)
    simp only [ee, bind_tc_ok]
    step with hv.vindex k (by simp only [alloc.vec.Vec.length]; omega) as ⟨e1, g1⟩
    have at' : (places.map (of _ ·.1) ++ [last])[k.val]! = of _ (places[k.val]'(by omega)).1 := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_map]
    step with (at' ▸ g1).first as ⟨f, hf⟩
    step with scale_spec he hf as ⟨_, g2⟩
    step with kadd_spec h1 g2 as ⟨_, g3⟩
    step with hu.vindex k (by simp only [alloc.vec.Vec.length]; omega) as ⟨_, g4⟩
    step with kmul_spec he g4 as ⟨_, g5⟩
    step with kadd_spec h2 g5 as ⟨_, g6⟩
    exact ⟨_, rfl, by rwa [sum_range_succ, ← add_assoc, at'], by rwa [sum_range_succ]⟩
  · rintro it it' ⟨b, c⟩ q h
    simp only [fold.point_loop2.body, q, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
theorem point_runs' (hw : Words64) (hs : Named s l) (k : Usize) {c} (h : Digest) (μ : Slice fp.Fp) {w} (sent : Slice fp.Ext) {v places last z}
    (hk : k.val ≤ 24) (hc : IsClaim c (.on places last z)) (hμ : AreFp μ.val w) (lw : 6 * k.val ≤ w.length) (lx : places.length + 1 ≤ 2 ^ k.val)
    (hv : AreK sent.val v) (lv : 2 * k.val < v.length) :
    Runs (fold.point s k c h sent μ) (foldPoint l k.val (.on places last z) (bytes h.val) v w) IsK := by
  unfold fold.point foldPoint
  have m := hw.max
  have lμ := hμ.length
  have ls := hv.length
  refine Runs.step (spec_mono P_spec fun q hq => Runs.step ?_)
  have dc : core.num.U128.div_ceil q 2#u128 ⦃ r => r.val = (p + 1) / 2 ⦄ := by
    exact spec_mono (Rust.roundUp_spec _ _ (by simp)) fun r hr => by rw [hr, hq]; rfl
  refine spec_mono dc fun q1 hq1 => ?_
  have c1 : (UScalar.hcast .I128 q1).val = ((p + 1) / 2 : ℕ) := by
    rw [UScalar.hcast_val_eq, hq1, p_val]; exact Int.bmod_eq_of_le (by simp) (by simp)
  simp only [lift, bind_tc_ok]
  refine Runs.step (spec_mono (signed_spec _ (by rw [c1, p_val]; norm_num)) fun half hh => Runs.step (spec_mono (small_spec _) fun f hf =>
    Runs.step (spec_mono (kof_spec hf) fun two h2 => ?_)))
  rw [c1, Int.cast_natCast] at hh
  replace h2 : IsK two 2 := by simpa [map_ofNat] using h2
  rw [List.range_eq_range', show List.range' 0 k.val = List.range' (0#usize).val (k.val - (0#usize).val) from rfl, fold.point_loop0]
  refine Runs.bind (Runs.index_loop _ _ (fun n (a : Digest × alloc.vec.Vec fp.Ext × fp.Ext) (t : Bytes × K × List K) =>
    bytes a.1.val = t.1 ∧ IsK a.2.2 t.2.1 ∧ AreK a.2.1.val t.2.2 ∧ t.2.2.length = n) (fun (a : Digest × alloc.vec.Vec fp.Ext × fp.Ext) t =>
    bytes a.1.val = t.1 ∧ IsK a.2.2 t.2.1 ∧ AreK a.2.1.val t.2.2 ∧ t.2.2.length = k.val) _ _ _ _ (by simp) ⟨rfl, hc.2.2, .nil, rfl⟩ ?_ ?_) ?_
  · rintro n it it' ⟨d, cs, y⟩ ⟨_, t, u⟩ - hn e ⟨rfl, g1, g2, g3⟩
    have l2 := g2.length
    simp only [fold.point_loop0.body, e, bind_tc_ok, uncurry_apply_pair] at g1 g2 g3 l2 ⊢
    obtain ⟨i, ei, hi⟩ := spec_imp_exists (show 2#usize * n ⦃ j => j.val = 2 * n.val ⦄ by step; assumption)
    obtain ⟨i1, ei1, hi1⟩ := spec_imp_exists (show i + 1#usize ⦃ j => j.val = i.val + 1 ⦄ by step; assumption)
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (show 6#usize * n ⦃ j => j.val = 6 * n.val ⦄ by step; assumption)
    obtain ⟨j1, ej1, hj1⟩ := spec_imp_exists (show j + 3#usize ⦃ x => x.val = j.val + 3 ⦄ by step; assumption)
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (hv.index i (by simp only [Slice.length]; omega))
    obtain ⟨b, eb, hb⟩ := spec_imp_exists (hv.index i1 (by simp only [Slice.length]; omega))
    obtain ⟨a', ea', ha'⟩ := spec_imp_exists (kat_spec μ j hμ (by simp only [Slice.length]; omega))
    obtain ⟨b', eb', hb'⟩ := spec_imp_exists (kat_spec μ j1 hμ (by simp only [Slice.length]; omega))
    simp only [ei, ei1, ej, ej1, ea, eb, ea', eb', bind_tc_ok]
    rw [hi] at ha; rw [hi1, hi] at hb; rw [hj] at ha'; rw [hj1, hj] at hb'
    refine Runs.bind (level_runs hs n (by omega) d ha hb) ?_
    rintro ⟨x, d'⟩ ⟨_, r⟩ - ⟨hx, rfl⟩
    simp only [uncurry_apply_pair]
    refine Runs.some ?_
    step with kadd_spec ha ha' as ⟨_, p0⟩
    step with kadd_spec hb hb' as ⟨_, p2⟩
    step with ksub_spec hx isK_one as ⟨_, t1⟩
    step with ksub_spec hx h2 as ⟨_, t2⟩
    step with kmul_spec t1 t2 as ⟨_, s1⟩
    step with kmul_spec s1 p0 as ⟨_, s2⟩
    step with kmul_spec hx t1 as ⟨_, s3⟩
    step with kmul_spec s3 p2 as ⟨_, s4⟩
    step with kadd_spec s2 s4 as ⟨_, s5⟩
    step with scale_spec s5 hh as ⟨_, s6⟩
    step with kmul_spec hx t2 as ⟨_, s7⟩
    step with ksub_spec g1 p0 as ⟨_, s8⟩
    step with kmul_spec s7 s8 as ⟨_, s9⟩
    step with ksub_spec s6 s9 as ⟨_, s10⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, rfl, s10, ho ▸ g2.snoc hx, by simp [g3]⟩
  · rintro it it' ⟨d, cs, y⟩ t e g
    simp only [fold.point_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g⟩
  rintro ⟨d, cs, y⟩ ⟨_, t, u⟩ - ⟨rfl, g1, g2, g3⟩
  simp only [uncurry_apply_pair, alloc.vec.Vec.index_slice_index] at g1 g2 g3 ⊢
  have lc := hc.1.length
  simp only [Claim.on, List.length_append, List.length_map, List.length_singleton] at lc ⊢
  refine Runs.step (spec_mono (power_spec hw k hk) fun n hn => Runs.step ?_)
  step with alloc.vec.from_elem_spec fp.Ext.Insts.CoreCloneClone fp.Ext.ONE n rfl as ⟨w0, hw0⟩
  refine Runs.step (spec_mono (weigh_spec hw k hk cs w0 g2 g3 (hn ▸ hw0)) fun wt ⟨l1, hwt⟩ => Runs.step ?_)
  step as ⟨e, he⟩
  have he : e.val = places.length := by simp at he; omega
  refine Runs.step (spec_mono (hwt.index e (by omega) (by omega)) fun a ha => Runs.step (spec_mono (hc.1.vindex e (by
    simp only [alloc.vec.Vec.length]; omega)) fun b hb => Runs.step (spec_mono (kmul_spec ha hb) fun x hx => ?_)))
  refine Runs.step (spec_mono (gather_spec c.x c.y wt e he hc.1 hc.2.1 (by omega) (hwt.mono fun i q => ⟨by omega, rfl⟩) hx) ?_)
  rintro ⟨x1, y1⟩ ⟨hx1, hy1⟩
  simp only [uncurry_apply_pair] at hx1 hy1 ⊢
  refine Runs.step ?_
  step as ⟨i, hi⟩
  refine Runs.step (spec_mono (hv.index i (by simp only [Slice.length]; omega)) fun sh hsh => Runs.step (spec_mono (level_byte k (by omega)) fun o ho =>
    Runs.step (spec_mono (fold_bytes_spec hsh) fun bs ⟨b1, b2⟩ => ?_)))
  refine Runs.step (spec_mono (Bd.xof_spec hs _ (by simp [Slice.length, alloc.vec.Vec.length] at b2 ⊢; omega)) fun st hst => ?_)
  have e' : parts (Array.make 3#usize [(Array.make 1#usize [o]).to_slice, d.to_slice, bs.deref]).to_slice.val =
      [le 1 (k.val + 1), bytes d.val, putK v[2 * k.val]!] := by rw [← hi, ← b1, ← ho]; simp [parts]
  rw [e'] at hst
  rw [hi] at hsh
  refine Runs.bind (kdraw_runs hst) ?_
  rintro ⟨γ, _⟩ ⟨g, _⟩ - ⟨hg, -⟩
  simp only [uncurry_apply_pair]
  refine Runs.some ?_
  step with ksub_spec hx1 hsh as ⟨_, r1⟩
  step with kmul_spec hg r1 as ⟨_, r2⟩
  step with kmul_spec hsh hy1 as ⟨_, r3⟩
  step with kadd_spec r2 r3 as ⟨_, r4⟩
  refine spec_mono (ksub_spec r4 g1) fun r hr => ?_
  rw [sum_range_succ, sum_range_succ, ← he]
  convert hr using 4
  · rw [add_comm]; rfl
  · rw [he, getElem!_pos _ _ (by simp), List.getElem_append_right (by simp)]; simp
theorem folds' : Folds := fun hw _ _ hs k _ _ h μ _ hk hc hμ lw lx ly => ⟨prove_runs hw hs k h μ hk hc hμ lw lx ly,
  fun sent _ _ _ _ hv lv e => by subst e; exact point_runs' hw hs k h μ sent hk hc hμ lw (by simpa [Claim.on] using lx) hv lv⟩

end Refine.PingoHelped.Dealt
