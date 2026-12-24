import Refine.OutsideTables.Proof.Hand.Terms
/-! # The rows of a bundle of kits -/
noncomputable section
namespace Refine.OutsideTables.Proof.Hand
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open outside_tables.key (Share)
open outside_tables.forms (Both)
open outside_tables.batch (Made)
open Refine.SeedEngine.Large (P Fp IsP mulP addP)
open Refine.Frazil (signed residues deg ringBits places Sized)
set_option linter.unusedSimpArgs false
variable {sh : Share} {layer : Layer} {O : Slice Usize} {m : Made}

theorem times4_congr {a a' b b' : ℕ → Fp} (ha : ∀ i < 4, a i = a' i) (hb : ∀ i < 4, b i = b' i) (c) : times4 a b c = times4 a' b' c :=
  Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [ha i (Finset.mem_range.1 hi), hb j (Finset.mem_range.1 hj)]
theorem circ_congr {f f' y y' : ℕ → Fp} (hf : ∀ i < 8, f i = f' i) (hy : ∀ i < 4, y i = y' i) (c) : circ f y c = circ f' y' c := by
  unfold circ
  rw [times4_congr (fun i hi => hf i (by omega)) hy, times4_congr (fun i hi => hf (4 + i) (by omega)) hy]
theorem guarded_spec (W : Words64) (wires : Both) (lock : seed_engine.k.K) (n : Usize) (out : Both) {w o : Vals} (hn : n.val ≤ 9)
    (hw : Has (5 + 8 * n.val, 1 + 2 * n.val) wires w) (ho : Has (4 + 6 * n.val, 2 * n.val + 128) out o) :
    hand.guarded wires lock n out ⦃ r => Has (4 + 6 * n.val, 2 * n.val + 128) r
      (fun i => if i < 4 then o.1 i else circ (fun k => w.1 (5 + 8 * ((i - 4) / 6) + k)) (fun k => w.1 (1 + k)) ((i - 4) % 6),
        fun i => if i < 2 * n.val then w.2 (1 + i) * (w.2 0 + if i % 2 = 0 then elK lock else 0) else o.2 i) ⦄ := by
  have big := umax W
  obtain ⟨wp, wk⟩ := has_iff.1 hw
  have l1 := wp.1; have l2 := wk.1
  dsimp only at wp wk l1 l2
  let f (i : ℕ) := circ (fun k => w.1 (5 + 8 * ((i - 4) / 6) + k)) (fun k => w.1 (1 + k)) ((i - 4) % 6)
  let g (i : ℕ) := w.2 (1 + i) * (w.2 0 + if i % 2 = 0 then elK lock else 0)
  unfold hand.guarded hand.guarded_loop
  refine index_loop _ (fun t (r : Both) => Each IsP (4 + 6 * n.val) r.p.val (fun i => if 4 ≤ i ∧ i < 4 + 6 * t then f i else o.1 i) ∧
    Each IsK (2 * n.val + 128) r.k.val fun i => if i < 2 * t then g i else o.2 i) _ _ _ _ (by simp)
    ⟨(has_iff.1 ho).1.congr fun i _ => (if_neg (by simp)).symm, (has_iff.1 ho).2.congr fun i _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro t it it' r ht e ⟨ha, hb⟩
    have la := ha.1; have lb := hb.1
    simp only [hand.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with alloc.vec.Vec.index_mut_RangeFrom_spec r.p ⟨i2⟩ (by simp only [alloc.vec.Vec.length]; omega) as ⟨s, back, es, ls, hback⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨6#usize⟩ s (by rw [ls]; simp; omega) as ⟨s1, back1, es1, ls1, hback1⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨s2, es2, ls2⟩
    step as ⟨s3, es3, ls3⟩
    have p2 : Each IsP (5 + 8 * n.val - i4.val) s2.val fun i => w.1 (i4.val + i) := es2 ▸ wp.drop _
    have p3 : Each IsP 4 s3.val fun i => w.1 (1 + i) := es3 ▸ wp.slice 1 4 (by omega)
    refine spec_bind (circ_spec W s2 s3 (Holds.lt (holdsP.2 p2)) (Holds.lt (holdsP.2 p3)) (by rw [p2.1]; omega) p3.1.ge) fun a hc => ?_
    step as ⟨s5, e5⟩
    step as ⟨i5, f5⟩
    step as ⟨i6, f6⟩
    step as ⟨k, ek⟩
    step as ⟨k1, ek1⟩
    step as ⟨k2, ek2⟩
    step as ⟨k3, ek3⟩
    step as ⟨i7, f7⟩
    step as ⟨_, back2, _, hb2⟩
    step as ⟨i8, f8⟩
    step as ⟨i9, f9⟩
    step as ⟨k4, ek4⟩
    step as ⟨k5, ek5⟩
    step as ⟨k6, ek6⟩
    step as ⟨i10, f10⟩
    step as ⟨i11, f11⟩
    step as ⟨_, back3, _, hb3⟩
    · simp [hb2]; omega
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      have six : Each IsP 6 s5.val fun c => f (i2.val + (0 + c)) := by
        rw [e5, to_slice_val]
        refine (holdsP.1 hc).congr fun c hc => ?_
        simp only [f, show (i2.val + (0 + c) - 4) / 6 = t.val by omega, show (i2.val + (0 + c) - 4) % 6 = c by omega]
        exact circ_congr (fun i hi => by rw [Holds.cast_eq (holdsP.2 p2) (by omega), e4, e3]) (fun i hi => Holds.cast_eq (holdsP.2 p3) hi) c
      have rest := (es ▸ ha.drop i2.val : Each IsP _ s.val _).splice (y := fun c => f (i2.val + c)) six (by omega)
      rw [hback, hback1]
      refine (ha.splice (y := fun i => if 4 ≤ i ∧ i < 4 + 6 * (t.val + 1) then f i else o.1 i) (rest.congr fun i _ => ?_) (by omega)).congr fun i hi => ?_ <;>
        unfold patch <;> split
      exacts [(if_pos (by omega)).symm, if_congr (by omega) rfl rfl, rfl, if_congr (by omega) rfl rfl]
    · dsimp only
      rw [hb3, hb2, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
      refine (hb.set (y := fun i => if i < 2 * t.val + 1 then g i else o.2 i) _ ?_ fun i _ ne => if_congr (by omega) rfl rfl).set _ ?_
        fun i _ ne => if_congr (by omega) rfl rfl
      · show _ = if _ then _ else _
        rw [if_pos (by omega), ek3, ek2, show elK k = _ from ek ▸ wk.2 _ _, show elK k1 = _ from ek1 ▸ wk.2 _ _, f7, f6, f5]
        simp [g]
      · show _ = if _ then _ else _
        rw [if_pos (by omega), ek6, show elK k4 = _ from ek4 ▸ wk.2 _ _, show elK k5 = _ from ek5 ▸ wk.2 _ _, f11, f10, f9, f8,
          show 2 + 2 * t.val = 1 + (2 * t.val + 1) by omega]
        simp [g, Nat.add_mod]
  · rintro it it' r e ⟨ha, hb⟩
    simp only [hand.guarded_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, has_iff.2 ⟨ha.congr fun i hi => ?_, hb⟩⟩
    by_cases c : i < 4
    · exact (if_neg (by omega)).trans (if_pos c).symm
    · exact (if_pos (show 4 ≤ i ∧ i < 4 + 6 * n.val from ⟨by omega, hi⟩)).trans (if_neg c).symm
/-- The element has no word but the first. -/
def Low (k : seed_engine.k.K) (v : ℕ) : Prop := nats k.val = [v, 0, 0, 0]
theorem Low.el {k : seed_engine.k.K} {b : Bool} (h : Low k b.toNat) : elK k = b.toNat := by
  rw [elK, wide, h]; cases b <;> simp [Nat.ofDigits]
theorem planes_spec (bits : Slice U8) (j : Usize) (planes : Both) {v} (hj : j.val < bits.val.length) (h : Each Low 8 planes.k.val v) :
    hand.locked_loop1_loop0 ⟨0#usize, 8#usize⟩ bits planes j ⦃ r => Each Low 8 r.k.val fun c => (bits.val[j.val].val.testBit c).toNat ⦄ := by
  unfold hand.locked_loop1_loop0
  refine write_loop (ρ := Low) (n := 8) (fun z : Both => z.k.val) (fun _ _ => True) 0 v (fun c => (bits.val[j.val].val.testBit c).toNat) _ _ _ _ (by simp) h trivial ?_ ?_
  · rintro c it it' z hi hb nx - _ hz
    simp only [Nat.zero_add] at hi hz ⊢
    have hb : c.val < 8 := hb
    simp only [hand.locked_loop1_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨k, back, ek, eb⟩
    step as ⟨a, ea⟩
    refine ⟨_, a, rfl, by simp [eb], ?_⟩
    have : (y &&& 1#u64).val = (bits.val[j.val].val.testBit c.val).toNat := by
      rw [UScalar.val_and, ey, ← ex, U8.cast_U64_val_eq]; exact Gr.bit_val ..
    rw [Low, ea, Array.set_val_eq, nats, List.map_set, ← nats, ek, show nats _ = _ from hz, this]; rfl
  · rintro it it' z nx - h
    simp only [hand.locked_loop1_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all h⟩
theorem locked_spec {d n} (e : seed_engine.small.Small) (he : IsSmall e d) (lock : seed_engine.k.K) (bits : Slice U8) (out : Slice seed_engine.k.K) {v}
    (hb : Sized n (2 ^ d) bits.val) (ho : Each IsK n out.val v) :
    hand.locked e lock bits out ⦃ r => Each IsK n r.val fun j => elK lock * inE d (nats bits.val)[j]! ⦄ := by
  have d8 := he.1.bounds
  unfold hand.locked
  refine spec_bind (zeros_has (l := (0, 8)) _ rfl) fun u hu => spec_bind (zeros_has (l := (0, 8)) _ rfl) fun planes hp => ?_
  step as ⟨z, hz⟩
  have hz := holdsK.1 hz
  refine spec_bind (Pₘ := fun (r : Both) => Each IsK 8 r.k.val fun c => (if c < d then zeta d ^ c else 0) * elK lock) ?_ fun u hu => ?_
  · unfold hand.locked_loop0
    refine write_loop (ρ := IsK) (n := 8) (fun z : Both => z.k.val) (fun _ _ => True) 0 _ (fun c => (if c < d then zeta d ^ c else 0) * elK lock) _ _ _ _ (by simp)
      (has_iff.1 hu).2 trivial ?_ ?_
    · rintro c it it' y hi hb nx - _ -
      simp only [Nat.zero_add] at hi ⊢
      have hb : c.val < 8 := hb
      simp only [hand.locked_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨k, ek⟩
      step as ⟨k1, ek1⟩
      step as ⟨_, back, _, eb⟩
      exact ⟨_, k1, rfl, by simp [eb], by rw [IsK, ek1, show elK k = _ from ek ▸ hz.2 _ _]⟩
    · rintro it it' y nx - h
      simp only [hand.locked_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, patch_all h⟩
  unfold hand.locked_loop1
  have lb := hb.1
  refine write_loop (ρ := IsK) (n := n) (fun z : Slice seed_engine.k.K × Both => z.1.val) (fun _ z => ∃ v, Each Low 8 z.2.k.val v) 0 v
    (fun j => elK lock * inE d (nats bits.val)[j]!) _ _ _ _ (by simp [lb]) ho ⟨0, (has_iff.1 hp).2.1, fun i hi => ?_⟩ ?_ ?_
  · rw [elK_inj (((has_iff.1 hp).2.2 i hi).trans elK_zero.symm)]; simp [Low, seed_engine.k.K.ZERO, nats]
  · rintro j it it' ⟨y, pl⟩ hi hj nx ⟨w, hw⟩ _ -
    simp only [Nat.zero_add] at hi ⊢
    have hj : j.val < bits.val.length := by simpa using hj
    simp only [hand.locked_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (planes_spec bits j pl hj hw) fun pl' h' => ?_
    step with dotK_spec u.k.deref pl'.k.deref (by simp [hu.1, h'.1]) as ⟨k, ek⟩
    step as ⟨y', ey⟩
    refine ⟨_, k, rfl, by simp [ey], ?_, _, h'⟩
    have lt := hb.2 _ (List.getElem_mem hj)
    rw [IsK, ek, deref_val, deref_val, Gaps.dot_sum (hu.1.trans h'.1.symm), hu.1, Gr.nats_at, getElem!_pos bits.val _ hj, inE,
      digits_eq _ (lt.trans_le (Nat.pow_le_pow_right (by norm_num) d8.2.1)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    rw [getElem!_pos u.k.val c (hu.1 ▸ hc), getElem!_pos pl'.k.val c (h'.1 ▸ hc), show elK _ = _ from hu.2 c _, (h'.2 c _).el]
    dsimp only
    split
    · ring
    · rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  · rintro it it' ⟨y, pl⟩ nx - h
    simp only [hand.locked_loop1.body, nx, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, patch_all (by simpa [lb] using h)⟩
theorem products_spec (W : Words64) (hs : FitShare sh) (wires : Both) (bits : Slice U8) (s : Usize) {w} (lt : s.val < slots sh.record.profile)
    (hw : Has (wireLens sh.record.profile) wires w) (hb : Sized 128 (2 ^ deg sh.record.profile.inner) bits.val) :
    hand.products sh wires bits s ⦃ r => Has (productLens sh.record.profile) r
      (kitProducts (keepers sh.record.profile) (lock sh s.val) w fun j => inE (deg sh.record.profile.inner) (nats bits.val)[j]!) ⦄ := by
  have row := hs.record.row
  have z := sizes row; have big := umax W
  have lk : s.val < sh.locks.val.length := hs.locks.1 ▸ lt
  unfold hand.products
  step as ⟨l, el⟩
  obtain ⟨lp, lk'⟩ := has_iff.1 (el ▸ lock_has (Keys.vecs hs) lk : Has (4, 1) l (lock sh s.val))
  have l1 := lp.1; have l2 := lk'.1; have w1 := (has_iff.1 hw).1.1
  simp only [wireLens] at l1 l2 w1
  refine spec_bind (Proof.products_spec W row) fun a ha => spec_bind (zeros_has a ha) fun o ho => ?_
  refine spec_bind (Pₘ := fun (r : Both × Both × Both) => r.1 = wires ∧ r.2.1 = l ∧
    Has (productLens sh.record.profile) r.2.2 (patch 0 4 (fun c => (lock sh s.val).1 c * w.1 0) 0, 0)) ?_ ?_
  · unfold hand.products_loop
    refine write_loop (ρ := IsP) (n := (productLens sh.record.profile).1) (fun z : Both => z.p.val) (fun _ z => z.k = o.k) 0 0
      (fun c => (lock sh s.val).1 c * w.1 0) _ _ _ _ (by simp [productLens]) (has_iff.1 ho).1 rfl ?_ ?_
    · rintro c it it' y hi hb nx ey _ -
      simp only [Nat.zero_add] at hi ⊢
      have hb : c.val < 4 := hb
      simp only [hand.products_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step as ⟨x, ex⟩
      step as ⟨x', ex'⟩
      refine spec_bind (mulP x x' (ex ▸ lp.2 _ _) (ex' ▸ (has_iff.1 hw).1.2 _ _)) fun t ht => ?_
      step as ⟨_, back, _, eb⟩
      exact ⟨_, t, rfl, by simp [eb], ht, ey⟩
    · rintro it it' y nx ey h
      simp only [hand.products_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, holdsP.2 h, ey ▸ ho.2⟩
  rintro ⟨w', l', o1⟩ ⟨e1, e2, h1⟩
  dsimp only at e1 e2 h1
  subst w' l'
  simp only [uncurry_apply_pair]
  step as ⟨k, ek⟩
  step with keepers_spec W row as ⟨n, hn⟩
  refine spec_bind (guarded_spec W _ k n o1 (by omega) (by rw [hn]; exact hw) (by rw [hn]; exact h1)) fun o2 h2 => ?_
  rw [hn] at h2
  step with Frazil.Proof.small_on row.base.1.toTabled as ⟨e, he⟩
  step as ⟨k', ek'⟩
  step with keepers_spec W row as ⟨n', hn'⟩
  step as ⟨i, ei⟩
  have g2 := (has_iff.1 h2).2
  have lo := g2.1
  step as ⟨t, back, et, _, hback⟩
  refine spec_bind (locked_spec (n := 128) e he k' bits t hb (by simpa [et, ei, hn'] using g2.drop i.val)) fun u hu => (spec_ok _).2 (has_iff.2 ⟨?_, ?_⟩)
  · refine (has_iff.1 h2).1.congr fun j _ => ?_
    unfold kitProducts patch; dsimp only; split_ifs <;> first | rfl | omega
  · have a : elK k = (lock sh s.val).2 0 := ek ▸ lk'.2 0 _
    have a' : elK k' = (lock sh s.val).2 0 := ek' ▸ lk'.2 0 _
    dsimp only
    rw [hback]
    refine (g2.splice (y := fun j => elK k' * inE (deg sh.record.profile.inner) (nats bits.val)[j - i.val]!) (hu.congr fun j _ => by simp) (by omega)).congr fun j hj => ?_
    simp only [productLens] at hj
    unfold kitProducts patch
    dsimp only
    rw [a, a', ei, hn']
    split_ifs <;> first | rfl | omega
theorem bundle_spec (H : Toward sh layer O) (M : FitMade sh.record.profile m) (b : Usize) (hb : b.val < count m.order 1 / slots sh.record.profile)
    (out : alloc.vec.Vec U8) {x} (ho : out.val.length < 2 ^ 49) (e : bundleBytes sh (keysOf layer) (nats O.val) m b.val = some x) :
    hand.bundle (sh, layer) O (m, b) out ⦃ r => bytes r.val = bytes out.val ++ x ∧ x.length ≤ 2 ^ 13 ⦄ := by
  have W := H.words; have row := H.fit.record.row
  have z := sizes row; have big := umax W
  have f := M.order; have lw := M.counts.2.2.1; have lb := M.counts.2.2.2
  have room : slots sh.record.profile * (b.val + 1) ≤ count m.order 1 := (Nat.mul_le_mul_left _ hb).trans (Nat.mul_div_le ..)
  have c1 := f.2.1
  have b512 : b.val < 512 := by have := Nat.div_le_self (count m.order 1) (slots sh.record.profile); omega
  rw [Nat.mul_succ] at room
  simp only [bundleBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, pro, ite_bind] at e
  obtain ⟨a, ea, c, ec, rfl⟩ := e
  unfold hand.bundle
  simp only [uncurry_apply_pair]
  refine spec_bind (wires_spec W row) fun l hl => spec_bind (zeros_has l hl) fun wires hw => ?_
  refine spec_bind (Proof.products_spec W row) fun l' hl' => spec_bind (zeros_has l' hl') fun all hp => ?_
  step with slots_spec W row as ⟨k, hk⟩
  refine spec_bind (Pₘ := fun (q : Both × Both) => Has (wireLens sh.record.profile) q.1 (packedWires sh m b.val) ∧
    Has (productLens sh.record.profile) q.2 (packedProducts sh m b.val)) ?_ ?_
  · unfold hand.bundle_loop packedWires packedProducts
    refine index_loop _ (fun t (q : Both × Both) => Has (wireLens sh.record.profile) q.1
        (∑ s ∈ Finset.range t, indicator sh.record.profile s sh.me.val * kitWires m (slots sh.record.profile * b.val + s)) ∧
      Has (productLens sh.record.profile) q.2 (∑ s ∈ Finset.range t, indicator sh.record.profile s sh.me.val * kitProducts (keepers sh.record.profile) (lock sh s)
        (kitWires m (slots sh.record.profile * b.val + s)) (kitBits sh m (slots sh.record.profile * b.val + s)))) _ _ _ _ (by simp) ⟨hw, hp⟩ ?_ ?_
    · rintro s it it' ⟨u, v⟩ hs e ⟨hu, hv⟩
      have hs : s.val < slots sh.record.profile := hk ▸ hs
      simp only [hand.bundle_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with slots_spec W row as ⟨j, hj⟩
      step as ⟨j1, f1⟩
      rw [hj] at f1
      step as ⟨y, fy⟩
      refine spec_bind (indicator_spec W row s sh.me H.fit.me hs) fun g hg => ?_
      step as ⟨w, ew⟩
      have hw : Has (wireLens sh.record.profile) w (kitWires m (slots sh.record.profile * b.val + s.val)) := by
        rw [kitWires, ← f1, ← fy, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← ew]; exact M.wires w (ew ▸ List.getElem_mem _)
      refine spec_bind (add_same hu hw hg) fun u' hu' => ?_
      step as ⟨w', ew'⟩
      obtain rfl : w = w' := ew.trans ew'.symm
      step as ⟨bits, eb⟩
      refine spec_bind (products_spec W H.fit w bits.deref s hs hw (by rw [deref_val]; exact M.bits bits (eb ▸ List.getElem_mem _))) fun t ht => ?_
      refine spec_bind (add_same hv ht hg) fun v' hv' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [Finset.sum_range_succ, mul_comm (indicator ..)]; exact hu'
      · rw [Finset.sum_range_succ, mul_comm (indicator ..), show kitBits sh m _ = fun j => inE (deg sh.record.profile.inner) (nats bits.deref.val)[j]! from funext fun j => by
          rw [kitBits, ← f1, ← fy, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← eb, deref_val]]
        exact hv'
    · rintro it it' ⟨u, v⟩ e h
      simp only [hand.bundle_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hk ▸ h⟩
  rintro ⟨w, v⟩ ⟨hw, hv⟩
  simp only [uncurry_apply_pair]
  step with senders_spec W row m.order.turn b (by have := f.2.2.2.2.2.1; omega) (by omega) as ⟨S, hS⟩
  rw [contains_eq, bind_tc_ok, deref_val, hS]
  have kit : home (.Hand ⟨m.rid, view.KIT, b⟩) = .hand (itemOf m 1 b.val) := by simp [home, item, itemOf, view.KIT]
  refine spec_bind (Pₘ := fun (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ a ∧ a.length ≤ 2048) ?_ fun o ⟨h1, la⟩ => ?_
  · split at ea <;> rename_i d
    · rw [if_pos (decide_eq_true d)]
      exact spec_mono (row_spec H _ _ out wires_val hw (by simp [wireLens]; omega) (by simp [wireLens]; omega) (by omega) (kit ▸ ea)) fun _ h =>
        ⟨h, by rw [row_length ea, valLen, wireLens]; dsimp only; omega⟩
    · rw [if_neg (by simpa using d), spec_ok, ← Option.some.inj ea]; simp
  have := Frazil.Proof.Keys.grown h1
  refine spec_mono (row_spec H _ _ o products_val hv (by simp [productLens]; omega) (by simp [productLens]; omega) (by omega) (kit ▸ ec)) fun _ h =>
    ⟨by rw [h, h1, List.append_assoc], by rw [List.length_append, row_length ec, valLen, productLens]; dsimp only; omega⟩

end Refine.OutsideTables.Proof.Hand
