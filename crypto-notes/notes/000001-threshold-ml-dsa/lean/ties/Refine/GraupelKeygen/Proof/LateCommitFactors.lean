import Refine.GraupelKeygen.Proof.LateCommitSums
import Refine.GraupelKeygen.Proof.Digits
import Refine.MoulinUnaided.Proof.Driver
/-! # src/late.rs: the factors of the MAC check -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
open Finset
open _root_.MoulinUnaided (el group)

omit X in
theorem late_elements_spec (x : Slice U64) (g : ℕ → Fp) (hx : Holding x.val (upTo (3 * 5390) g)) :
    late.elements x ⦃ v => Ent v.val 5390 (group fun i : Fin (3 * 5390) => g i) ⦄ := by
  have big := usize_big
  have hb : Below Moulin.P x.val fun i : Fin (3 * 5390) => g i := by
    rw [Below, hx, upTo, List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
  have len := hb.length
  unfold late.elements late.elements_loop
  step as ⟨a, ha⟩
  step as ⟨b, hb'⟩
  refine spec_mono (push_loop Elt (fun p : alloc.vec.Vec _ => p.val) (fun i : Fin 5390 => group (fun i : Fin (3 * 5390) => g i) i) _
    (by simp [hb', len]) rfl (fun i it it' p lt e hp => ?_) fun it it' s e => ?_) fun _ h => Ent.of h.elts fun _ => rfl
  · simp only [late.elements_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    refine spec_bind (hb.upto.slice_index (i := i1) (by omega)) fun w0 e0 => spec_bind (fp_reduce w0) fun f0 r0 => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (hb.upto.slice_index (i := i4) (by omega)) fun w1 e1 => spec_bind (fp_reduce w1) fun f1 r1 => ?_
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    refine spec_bind (hb.upto.slice_index (i := i7) (by omega)) fun w2 e2 => spec_bind (fp_reduce w2) fun f2 r2 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec p _ (by omega)) fun p' hp' => (spec_ok _).2 ⟨p', _, rfl, hp', ?_⟩
    rw [e0.cast] at r0; rw [e1.cast] at r1; rw [e2.cast] at r2
    refine Elt.make (r0.congr ?_) (r1.congr ?_) (r2.congr ?_)
    · rw [coords_group _ 0 (by simp; omega)]; exact congrArg g (by simp; omega)
    · rw [coords_group _ 1 (by simp; omega)]; exact congrArg g (by simp; omega)
    · rw [coords_group _ 2 (by simp; omega)]; exact congrArg g (by simp; omega)
  · simp only [late.elements_loop.body, e, bind_tc_ok]; rfl

omit X in
theorem on_a_loop {v u : alloc.vec.Vec _} {x y : ℕ → F} (hv : Ent v.val At.long x) (hu : Ent u.val 128 y) :
    late.Late.factors_loop0 ⟨0#usize, draws.places.GAMMA⟩ v u ⦃ r => Ent r.val At.long fun i =>
      if At.a ≤ i ∧ i < At.bits then y (i - At.a) * el (-(rounded (i - At.a) : Fp)) else x i ⦄ := by
  have hg : draws.places.GAMMA.val = 128 := by unfold draws.places.GAMMA; rfl
  have big := usize_big
  unfold late.Late.factors_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Ent r.val At.long fun i =>
    if At.a ≤ i ∧ i < At.a + k then y (i - At.a) * el (-(rounded (i - At.a) : Fp)) else x i) _ _ _ _ (by simp)
    (hv.congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
  · intro k it it' r hk e h
    simp only [late.Late.factors_loop0.body, e, bind_tc_ok]
    refine spec_bind (hu.index (by omega)) fun f hf => spec_bind (rounded_weight_spec k) fun f1 h1 => spec_bind (fp_neg h1) fun f2 h2 =>
      spec_bind (f3_scale hf h2) fun f3 h3 => spec_bind a_spec fun a ha => ?_
    step as ⟨i, hi⟩
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec r i (by show _ < r.val.length; rw [h.1]; simp only [At.long]; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    refine (h.set h3).congr fun j _ => ?_
    simp only [At.a]
    by_cases e : j = i.val
    · rw [if_pos e, if_pos (by omega), show j - 222656 = k.val by omega]
    · rw [if_neg e]; exact if_congr (by omega) rfl rfl
  · intro it it' r e h
    simp only [late.Late.factors_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hg] at h; exact h⟩
omit X in
theorem add_part_loop {v : alloc.vec.Vec _} {parts : alloc.vec.Vec (alloc.vec.Vec _)} {x y : ℕ → F} (hv : Ent v.val At.long x) (j : Usize)
    (hj : j.val < parts.val.length) (hu : Ent parts.val[j.val].val At.long y) :
    late.Late.factors_loop1_loop0 ⟨0#usize, layout.LONG_MASKS⟩ v parts j ⦃ r => Ent r.val At.long fun i => x i + y i ⦄ := by
  have hg : layout.LONG_MASKS.val = At.long := by unfold layout.LONG_MASKS; rfl
  unfold late.Late.factors_loop1_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => Ent r.val At.long fun i => if i < k then x i + y i else x i) _ _ _ _ (by simp)
    (hv.congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
  · intro k it it' r hk e h
    simp only [late.Late.factors_loop1_loop0.body, e, bind_tc_ok]
    refine spec_bind (h.index (by omega)) fun f hf => ?_
    step as ⟨p, hp⟩
    subst hp
    refine spec_bind (hu.index (by omega)) fun f1 h1 => spec_bind (f3_add hf h1) fun f2 h2 => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec r k (by show _ < r.val.length; rw [h.1]; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, rfl⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [alloc.vec.Vec.set_val_eq]
    refine (h.set h2).congr fun i _ => ?_
    by_cases e : i = k.val
    · rw [if_pos e, if_neg (lt_irrefl _), if_pos (by omega), e]
    · rw [if_neg e]; exact if_congr (by omega) rfl rfl
  · intro it it' r e h
    simp only [late.Late.factors_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun i hi => if_pos (hg ▸ hi)⟩
omit X in
theorem add_parts_loop {v : alloc.vec.Vec _} {parts : alloc.vec.Vec (alloc.vec.Vec _)} {x : ℕ → F} {n} {a : Fin n → Fin At.long → F}
    (hv : Ent v.val At.long x) (hp : List.Forall₂ (fun (x : alloc.vec.Vec _) y => Elts x.val y) parts.val (List.ofFn a)) :
    late.Late.factors_loop1 ⟨0#usize, parts.len⟩ v parts ⦃ r => Elts r.val fun i => x i + ∑ j, a j i ⦄ := by
  have len : parts.val.length = n := by simpa using hp.length_eq
  unfold late.Late.factors_loop1
  refine spec_mono (sum_loop (fun (r : alloc.vec.Vec _) (z : Fin At.long → F) => Elts r.val z) a _ (o := 0) rfl (by simp [len])
    (y := fun i => x i) hv.elts (fun j k it it' r z hj e h => ?_) fun it it' s e => ?_) fun r h => h.congr (funext fun i => by simp)
  · simp only [late.Late.factors_loop1.body, e, bind_tc_ok]
    have lt : j.val < parts.val.length := by have := k.2; omega
    have hk := (List.forall₂_iff_get.1 hp).2 j.val lt (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at hk
    refine spec_bind (add_part_loop (x := fun i => z (.ofNat _ i)) (y := fun i => a k (.ofNat _ i)) (Ent.of h fun i => by simp) j lt
      (Ent.of hk fun i => by simp; congr 1; exact Fin.ext (by simp; omega))) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    exact h'.elts.congr (funext fun i => by simp)
  · simp only [late.Late.factors_loop1.body, e, bind_tc_ok]; rfl
omit X in
theorem on_shift_loop {v : alloc.vec.Vec U64} {u : alloc.vec.Vec _} {x : ℕ → F} {y : ℕ → Fp} {c z} (n : Usize) (hn : n.val = 34188)
    (hu : Ent u.val At.long x) (hv : Holding v.val (upTo (At.long - At.m) y)) (hc : Elt c z) :
    late.Late.factors_loop2 ⟨0#usize, n⟩ v u c ⦃ r => Elt r (z + ∑ k : Fin 34188, x (At.m + k) * el (y k)) ⦄ := by
  have big := usize_big
  have lv : v.val.length = 34188 := (hv.length).trans (upTo_length _ _)
  unfold late.Late.factors_loop2
  refine sum_loop Elt _ _ (o := 0) rfl (by simp [hn]) hc (fun j k it it' r z hj e h => ?_) fun it it' s e => ?_
  · simp only [late.Late.factors_loop2.body, e, bind_tc_ok]
    have := k.2
    refine spec_bind bare_at_spec fun a ha => ?_
    step as ⟨i, hi⟩
    refine spec_bind (hu.index (by simp only [At.long]; omega)) fun f hf => ?_
    step as ⟨f1, h1⟩
    have w := hv.word (i := j.val) (by omega)
    rw [getElem!_pos v.val j.val (by omega), ← h1, List.getD_eq_getElem _ _ (by rw [upTo_length]; simp only [At.m, At.long]; omega), upTo_getElem] at w
    refine spec_bind (f3_scale hf w) fun f2 h2 => spec_bind (f3_add h h2) fun s' hs => (spec_ok _).2 ⟨_, rfl, hs.congr ?_⟩
    rw [show i.val = At.m + k by simp only [At.m]; omega, show j.val = k by omega]
  · simp only [late.Late.factors_loop2.body, e, bind_tc_ok]; rfl

theorem late_factors_spec (hU : Lawful U) {s : late.Late} {v : Public} {m} (hp : PublicIs s.public v) (es : s.projection = some m)
    (hm : MatrixIs m (U.projection v.sid (v.coin 1))) (hs : Holding s.shift.val (upTo (At.long - At.m) fun k => v.shift (At.m + k)))
    (x : Slice _) (w : ℕ → F) (hw : Ent x.val 5390 w) : late.Late.factors s x ⦃ r => ∃ a c, r = .Ok (a, c) ∧
      Ent a.val At.long (fun i => ∑ f ∈ range 5390, w f * el (v.factor U f i)) ∧
      Elt c (∑ f ∈ range 5390, w f * el (v.form U v.shift 1 f)) ⦄ := by
  have big := usize_big
  have hl : layout.LONG_MASKS.val = At.long := by unfold layout.LONG_MASKS; rfl
  have hg : draws.places.GAMMA.val = 128 := by unfold draws.places.GAMMA; rfl
  have hq : draws.places.PROJECTION.val = 512 := by unfold draws.places.PROJECTION; rfl
  have lx := hw.1
  unfold late.Late.factors
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨hz, _⟩ => ?_
  have h0 : Ent z.val At.long fun _ => 0 := ⟨by simp [hz, hl], fun i hi => by
    rw [hz, getElem!_pos _ _ (by simpa [hl] using hi), List.getElem_replicate]; exact f3_zero⟩
  simp only [late.Late.matrix, es, core.option.Option.as_ref, asks, bind_tc_ok, core.slice.index.Slice.index]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind (GraupelFhe.part_read x _ _ (by simp; omega) (by omega)) fun lengths e1 => ?_
  have hlen : Ent lengths.val 1024 fun k => w (2 + k) := by
    rw [e1, show i1.val - (2#usize).val = 1024 by simp; omega]; exact hw.part 2 (by omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  refine spec_bind (GraupelFhe.from_read x _ (by omega)) fun digits e2 => ?_
  have hdig : Ent digits.val 4364 fun k => w (1026 + k) := by
    rw [e2, show i3.val = 1026 by omega]; exact hw.drop 1026 rfl
  have ll := hlen.1
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ lengths (by simp; omega)) fun s0 ⟨e3, _⟩ => ?_
  have hs0 : Ent s0.val 512 fun k => w (2 + k) := by
    rw [e3, hq, List.slice, List.drop_zero]; exact hlen.take (by omega)
  refine spec_bind bare_m_spec fun r1 hr1 => spec_bind bare_m_spec fun r2 hr2 => ?_
  step as ⟨i4, h4⟩
  refine spec_bind (transposed_wide_spec hm s0 28672 i4 (by omega) (by omega) _ hs0.elts) fun om hom => ?_
  have hom : Ent om.val 28672 (across U v w 2) := Ent.of hom fun _ => rfl
  refine spec_bind (GraupelFhe.from_read lengths _ (by omega)) fun s1 e4 => ?_
  have hs1 : Ent s1.val 512 fun k => w (514 + k) := by
    rw [e4, hq]; exact (hlen.drop 512 rfl).congr fun k _ => congrArg w (by omega)
  refine spec_bind (transposed_wide_spec hm s1 128 _ hg (by omega) _ hs1.elts) fun ou hou => ?_
  have hou : Ent ou.val 128 (across U v w 514) := Ent.of hou fun _ => rfl
  refine spec_bind secrets_spec fun i5 h5 => spec_bind bare_at_spec fun i6 h6 => ?_
  obtain ⟨s3, e5, e6, -⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨2#usize⟩ x (by simp; omega))
  have hs3 : Ent s3.val 2 w := by rw [e6, List.slice, List.drop_zero]; exact hw.take (k := 2) (by omega)
  obtain ⟨t1, b1, a1, c1, f1⟩ := h0.copy hs3 i5 i6 (by omega) (by simp only [At.long]; omega)
  simp only [a1, e5, c1, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind bare_m_spec fun r3 hr3 => spec_bind bare_at_spec fun i7 h7 => ?_
  step as ⟨i8, h8⟩
  refine spec_bind bare_m_spec fun r4 hr4 => spec_bind bare_at_spec fun i9 h9 => ?_
  step as ⟨i10, h10⟩
  obtain ⟨t2, b2, a2, c2, f2⟩ := f1.copy (s := om.deref) (by rw [deref_val]; exact hom) i8 i10 (by omega) (by simp only [At.long]; omega)
  simp only [a2, c2, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind bare_m2_spec fun r5 hr5 => spec_bind bare_at_spec fun i11 h11 => ?_
  step as ⟨i12, h12⟩
  refine spec_bind bare_m3_spec fun r6 hr6 => spec_bind bare_at_spec fun i13 h13 => ?_
  step as ⟨i14, h14⟩
  obtain ⟨t3, b3, a3, c3, f3⟩ := f2.copy hlen i12 i14 (by omega) (by simp only [At.long]; omega)
  simp only [a3, c3, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind bare_n_spec fun r7 hr7 => spec_bind bare_at_spec fun i15 h15 => ?_
  step as ⟨i16, h16⟩
  refine spec_bind bare_n_spec fun r8 hr8 => spec_bind bare_at_spec fun i17 h17 => ?_
  step as ⟨i18, h18⟩
  obtain ⟨t4, b4, a4, c4, f4⟩ := f3.copy hdig i16 i18 (by omega) (by simp only [At.long]; omega)
  simp only [a4, c4, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind bare_gamma_spec fun r9 hr9 => spec_bind bare_at_spec fun i19 h19 => ?_
  step as ⟨i20, h20⟩
  refine spec_bind bare_gamma_spec fun r10 hr10 => spec_bind bare_at_spec fun i21 h21 => ?_
  step as ⟨i22, h22⟩
  obtain ⟨t5, b5, a5, c5, f5⟩ := f4.copy (s := ou.deref) (by rw [deref_val]; exact hou) i20 i22 (by omega) (by simp only [At.long]; omega)
  simp only [a5, c5, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (on_a_loop f5 hou) fun v6 f6 => ?_
  have f6 : Ent v6.val At.long (beforeClaims U v w) := f6.congr fun j _ => by
    rw [beforeClaims, show i5.val = 222784 by omega, show i6.val = 222786 by omega, show i8.val = 222786 by omega, show i10.val = 251458 by omega,
      show i12.val = 251458 by omega, show i14.val = 252482 by omega, show i16.val = 252482 by omega, show i18.val = 256846 by omega,
      show i20.val = 256846 by omega, show i22.val = 256974 by omega]
  refine spec_bind (all_factors_spec hU hp hm digits _ hdig.elts) fun parts ⟨a, ha, sum⟩ => ?_
  refine spec_bind (add_parts_loop f6 ha) fun v7 f7 => ?_
  have f7 : Ent v7.val At.long fun i => ∑ f ∈ range 5390, w f * el (v.factor U f i) :=
    Ent.of f7 fun i => by rw [sum i, factor_sum U v w i.2]
  refine spec_bind (hou.index (by simp)) fun g hg => spec_bind centre_spec fun g1 k1 => spec_bind (fp_neg k1) fun g2 k2 =>
    spec_bind (f3_scale hg k2) fun c hc => spec_bind bare_spec fun n hn => spec_bind (on_shift_loop n hn f7 hs hc) fun c' hc' =>
      (spec_ok _).2 ⟨_, _, rfl, f7, hc'.congr (shifts_sum U v w).symm⟩
end Refine.GraupelKeygen
