import Refine.Seed.Proof.Session.Words

/-! # deal.rs: sums, streams and sources -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

/-! ## The parts of CallsAre -/

section Parts
variable [varve.Ext] {H : Calls} (hH : CallsAre H)
include hH
theorem CallsAre.log_is : Log.CallsAre H.toCalls := hH.1
theorem CallsAre.digests_is : DigestsAre H.toDigests := hH.2.1
theorem CallsAre.run_is : ∀ c b, hash.run c b ⦃ d => dig d = H.run (dig c) (Rust.nats b.val) ⦄ := hH.2.2.1
theorem CallsAre.counted_is : ∀ c b, hash.counted c b ⦃ d => dig d = H.counted (dig c) (Rust.nats b.val) ⦄ := hH.2.2.2.1
theorem CallsAre.listed_is : ∀ c b, hash.listed c b ⦃ d => dig d = H.listed (dig c) (Rust.nats b.val) ⦄ := hH.2.2.2.2.1
theorem CallsAre.process_is : ∀ j x y c, hash.process j x y c ⦃ k => key k = H.process j.val (wide x) (key y) (dig c) ⦄ := hH.2.2.2.2.2.1
theorem CallsAre.drawKey_is : ∀ s j c a i, hash.draw_key s j c a i ⦃ k => key k = H.drawKey (key s) j.val (dig c) a.val i.val ⦄ := hH.2.2.2.2.2.2.1
theorem CallsAre.drawWide_is : ∀ s j c a i, hash.draw_wide s j c a i ⦃ k => wide k = H.drawWide (key s) j.val (dig c) a.val i.val ⦄ := hH.2.2.2.2.2.2.2.1
theorem CallsAre.drawValues_is : ∀ s j c a i (n : Usize), n.val ≤ 2 ^ 32 → Gives (hash.draw_values s j c a i n) n (H.drawValues (key s) j.val (dig c) a.val i.val n.val) := hH.2.2.2.2.2.2.2.2.1
theorem CallsAre.key_is : ∀ r u j h s, hash.key r u j h s ⦃ k => key k = H.key (dig r) u.val j.val h.val (key s) ⦄ := hH.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.pad_is : ∀ r u j h s (n : Usize), n.val ≤ 2 ^ 32 → Gives (hash.pad r u j h s n) n (H.pad (dig r) u.val j.val h.val (key s) n.val) := hH.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.stream_is : ∀ r a i j s (n : Usize), n.val ≤ 2 ^ 32 → Gives (hash.stream r a i j s n) n (H.stream (dig r) a.val i.val j.val (key s) n.val) := hH.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.weigh_is : ∀ r a i d (n : Usize), n.val ≤ 2 ^ 32 → Gives (hash.weigh r a i d n) n (H.weigh (dig r) a.val i.val (d.val.map dig) n.val) := hH.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.kemKey_is : ∀ s, ext.kem_key s ⦃ k => Rust.nats k.val = H.kemKey (wide s) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.kemExpanded_is : ∀ s, ext.kem_expanded s ⦃ k => Rust.nats k.val.val = H.kemExpanded (wide s) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.kemValid_is : ∀ k, ext.kem_key_valid k ⦃ y => y = H.kemValid (Rust.nats k.val) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.encaps_is : ∀ k m, H.kemValid (Rust.nats k.val) → ext.encapsulate k m ⦃ r => r.map (fun y => (Rust.nats y.1.val, key y.2.val)) = some (H.encaps (Rust.nats k.val) (key m)) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.decaps_is : ∀ s (k c : Slice U8), Rust.nats k.val = H.kemExpanded s → c.length = 1568 → ext.decapsulate k c ⦃ r => r.map (fun y => key y.val) = some (H.decaps (Rust.nats k.val) (Rust.nats c.val)) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.phasePair_is : ∀ s, ext.phase_pair s ⦃ r => r.map (fun y => (y.1, Rust.nats y.2.val)) = H.phasePair (key s) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem CallsAre.phaseKey_is : ∀ k, ext.phase_key k ⦃ r => r = H.phaseKey (Rust.nats k.val) ⦄ := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end Parts

/-! ## Calls with no hash -/

theorem rows36 : deal.ROWS.val = 36 := by unfold deal.ROWS; rfl

/-- The random sum at one point: the blinding values plus the Hankel matrix of g times the first len values. -/
def sumAt (g y : List F) (len : ℕ) : List F := List.ofFn fun i : Fin 36 =>
  y.getD (len + i.val) 0 + ∑ j ∈ range len, g.getD (i.val + j) 0 * y.getD j 0
theorem sumAt_length (g y : List F) (len : ℕ) : (sumAt g y len).length = 36 := List.length_ofFn

theorem sum_is (g point : Slice U16) (len : Usize) {lg lp : List F} (hg : Is g.val lg) (hp : Is point.val lp)
    (h1 : len.val + 35 ≤ lg.length) (h2 : len.val + 36 ≤ lp.length) :
    deal.sum g point len ⦃ r => Is r.val (sumAt lg lp len.val) ⦄ := by
  have l1 := hg.len
  have l2 := hp.len
  unfold deal.sum
  step as ⟨s, hs, hs'⟩
  have is : Is s.val (lp.take len.val) := by rw [hs]; simpa using hp.slice 0 len.val
  (try dsimp only); refine spec_bind (hankel_at 36#usize g s (by simp only [Slice.length] at *; scalar_tac) hg.red is.red) ?_; rintro out hout
  have io : Is out.val (List.ofFn fun i : Fin 36 => ∑ j ∈ range len.val, lg.getD (i.val + j) 0 * lp.getD j 0) := by
    refine is_iff.2 ⟨reduced_of _ fun j hj => by rw [hout j (by simpa using hj)]; exact Nat.mod_lt _ (by norm_num),
      fvs_eq _ _ (by rw [List.length_ofFn]; simp) fun j hj => ?_⟩
    have hj : j < 36 := by simpa using hj
    rw [fv, hout j hj, ZMod.natCast_mod, Nat.cast_sum, hs', getElem!_pos (List.ofFn _) j (by rwa [List.length_ofFn]), List.getElem_ofFn]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [Nat.cast_mul, ← fv, ← fv, hg.getD, is.getD, List.getD_eq_getElem?_getD (l := lp.take _), List.getElem?_take_of_lt hk,
      ← List.getD_eq_getElem?_getD]
  step as ⟨s1, back, e1, e2⟩
  step as ⟨s2, hs2, hs2'⟩
  (try dsimp only); refine spec_bind (add_is s1 s2 (e1 ▸ io) (hs2 ▸ hp.drop len.val) (by rw [List.length_ofFn, List.length_drop]; omega)) ?_; rintro s3 h3
  have l3 : s3.val.length = 36 := by rw [h3.len, List.length_zipWith, List.length_ofFn, List.length_drop]; omega
  simp only [spec_ok]
  rw [e2, Array.from_slice_val _ _ (by simpa using l3)]
  convert h3 using 1
  apply List.ext_getElem (by rw [← h3.len, l3, sumAt_length])
  intro i h4 h5
  simp only [sumAt, List.getElem_ofFn, List.getElem_zipWith, List.getElem_drop]
  rw [add_comm, List.getD_eq_getElem]

/-- The weights that a sharing leaves out: that of the point 0 in a sharing of zero. -/
def skip (s : deal.Sharing) : ℕ := if s.zero then 1 else 0
/-- The values at x of the polynomials through the rows. -/
def carried (s : deal.Sharing) (xs : List F) (ys : List (List F)) (n : ℕ) (x : F) : List F :=
  mix ((lagrange xs x).drop (skip s)) ys n

theorem carry_is (s : deal.Sharing) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (n : Usize) (x : U16)
    {lx : List F} {ys : List (List F)} (hx : Is xs.val lx) (hr : Are rows.val ys) (hk : lx.length ≤ 387)
    (h2 : ys.length + skip s = lx.length) (h3 : ∀ y ∈ ys, n.val ≤ y.length) :
    deal.carry s xs rows n x ⦃ r => Is r.val (carried s lx ys n.val (fv x)) ⦄ := by
  unfold deal.carry
  (try dsimp only); refine spec_bind (weights_is xs x hx) ?_; rintro w hw
  obtain ⟨k, hk0, hk1⟩ : ∃ k : Usize, (if s.zero then ok 1#usize else ok 0#usize : Result Usize) = ok k ∧ k.val = skip s := by
    unfold skip; split <;> exact ⟨_, rfl, by simp⟩
  have lw := hw.len
  rw [lagrange_length] at lw
  rw [hk0]
  simp only [bind_tc_ok]
  step as ⟨s1, hs1, hs1'⟩
  (try dsimp only); refine spec_bind (first_spec _) ?_; rintro f hf
  have := combine_is s1 rows f.deref 0#usize n (k := ys.length) (hs1 ▸ hw.drop _) hr
    (by rw [deref_eq, slice_val, hf, ← hr.len]; simp) (by omega) (by simp [lagrange_length]; omega) le_rfl
    (by simpa using h3) (by scalar_tac)
  simpa [carried, hk1] using this

theorem nodes_spec (members : Slice U16) (at' degree : Usize) (hm : 0 < members.length)
    (ha : at'.val + degree.val + 1 ≤ Usize.max) :
    deal.nodes members at' degree ⦃ r => Rust.nats r.val =
      0 :: (List.range degree.val).map fun k => (Rust.nats members.val)[(at'.val + k + 1) % members.length]! ⦄ := by
  unfold deal.nodes deal.nodes_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  refine range_loop _ (degree.val + 1) (fun k (v : alloc.vec.Vec U16) => 1 ≤ k ∧ Rust.nats v.val =
    0 :: (List.range (k - 1)).map fun c => (Rust.nats members.val)[(at'.val + c + 1) % members.length]!) _ _ _
    (by simp; omega) (by simp) ⟨by simp, by simp [Rust.nats, alloc.slice.Slice.into_vec, Std.Array.to_slice]⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    unfold deal.nodes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have lv : v.val.length = j.val := by
      have := congrArg List.length h2; simp [Rust.nats] at this; omega
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hv1, Rust.nats, List.map_append, ← Rust.nats, h2, show j.val + 1 - 1 = (j.val - 1) + 1 by omega,
      List.range_succ, List.map_append]
    simp only [List.cons_append, List.map_cons, List.map_nil]
    congr 2
    have hl : members.len.val = members.length := by simp
    have hlt : i2.val < members.val.length := by rw [hi2, hl]; exact Nat.mod_lt _ hm
    rw [getElem!_pos (Rust.nats members.val) _ (by simp [Rust.nats]; rw [show at'.val + (j.val - 1) + 1 = i1.val by omega]; exact Nat.mod_lt _ hm)]
    simp only [Rust.nats, List.getElem_map, hi3]
    congr 2
    have : i2.val = (at'.val + (j.val - 1) + 1) % members.length := by rw [hi2, hi1, hl]; congr 1; omega
    simp only [this]
  · rintro it v e ⟨h1, h2⟩
    unfold deal.nodes_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h2]; congr 2⟩


theorem sums_at_is (g : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize) (out : alloc.vec.Vec U16)
    {lg lo : List F} {ys : List (List F)} (hg : Is g.val lg) (hr : Are rows.val ys) (ho : Is out.val lo)
    (h1 : len.val + 35 ≤ lg.length) (h2 : ∀ y ∈ ys, len.val + 36 ≤ y.length) (h3 : lo.length + 36 * ys.length ≤ Usize.max) :
    deal.sums_at g rows len out ⦃ r => Is r.val (lo ++ ys.flatMap (sumAt lg · len.val)) ⦄ := by
  have lr := hr.len
  unfold deal.sums_at deal.sums_at_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => v.val.length = lo.length + 36 * k ∧
    Is v.val (lo ++ (ys.take k).flatMap (sumAt lg · len.val))) _ _ _ _ (by simp) ⟨by simpa using ho.len, by simpa using ho⟩ ?_ ?_
  · rintro j it it' v hj e ⟨a1, a2⟩
    have hj : j.val < rows.val.length := by simpa using hj
    unfold deal.sums_at_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, hy⟩
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    (try dsimp only); refine spec_bind (sum_is g y.slice len hg (hy ▸ hr.at _ hj) h1 (h2 _ (List.getElem_mem _))) ?_; rintro a ha
    (try dsimp only); refine spec_bind (extend16 v _ (by simp; nlinarith)) ?_; rintro v1 hv1
    refine ⟨_, rfl, by rw [hv1]; simp; omega, ?_⟩
    rw [hv1, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, ← List.append_assoc]
    exact a2.append (by simpa using ha)
  · rintro it it' v e ⟨-, a2⟩
    unfold deal.sums_at_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at a2⟩

theorem each_default {Z : Type} (inst : zeroize.DefaultIsZeroes Z) (d : Z) (hd : inst.coredefaultDefaultInst.default = ok d)
    (l : List Z) : zeroize.each (zeroize.Zeroize.Blanket.zeroize inst) l = ok ⟨List.replicate l.length d, by simp⟩ := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [zeroize.each, zeroize.Zeroize.Blanket.zeroize, hd, ih, List.replicate_succ]

theorem zeroize_slice (s : Slice U16) :
    Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s ⦃ _ => True ⦄ := by
  unfold Slice.Insts.ZeroizeZeroize.zeroize
  rw [each_default _ 0#u16 rfl]
  simp

theorem wipe_ok (rows : Slice (alloc.vec.Vec U16)) : deal.wipe rows ⦃ _ => True ⦄ := by
  unfold deal.wipe deal.wipe_loop
  refine index_loop _ (fun _ (v : Slice (alloc.vec.Vec U16)) => v.length = rows.length) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' v hj e a1
    unfold deal.wipe_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨y, back, e1, e2⟩
    unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    rw [show (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes).zeroize =
      zeroize.Zeroize.Blanket.zeroize U16.Insts.ZeroizeDefaultIsZeroes from rfl, each_default _ 0#u16 rfl]
    simp only [bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [e2] using a1⟩
  · rintro it it' v e -
    unfold deal.wipe_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, trivial⟩

/-- Clearing the blinding values and cutting them off leaves the first len values. -/
theorem cut_is {β : Type} (v : alloc.vec.Vec U16) (len : Usize) {l : List F} (h : Is v.val l) (hl : len.val ≤ l.length)
    (k : alloc.vec.Vec U16 → Result β) (P : β → Prop) (hk : ∀ w, Is w.val (l.take len.val) → k w ⦃ P ⦄) :
    (do let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U16) v { start := len }
        let s' ← Slice.Insts.ZeroizeZeroize.zeroize U16.Insts.ZeroizeDefaultIsZeroes s
        let w ← alloc.vec.Vec.truncate Global (back s') len
        k w) ⦃ P ⦄ := by
  have := h.len
  step as ⟨s, back, e1, e2, e3⟩
  (try dsimp only); refine spec_bind (zeroize_slice s) ?_; rintro s' -
  step as ⟨w, hw⟩
  refine hk w ?_
  rw [hw, e3, List.setSlice!, List.append_assoc, List.take_left' (by simp; omega)]
  exact h.take _

variable [varve.Ext]

/-! ## Sources -/

theorem source_key_spec (H : Calls) (hH : CallsAre H) (s : source.Source) (p : U8) (i : U16) (ho : s.owner.val < 256) :
    source.Source.key s p i ⦃ z => key z.val = H.drawKey (key s.seed.val) s.owner.val (dig s.context) p.val i.val ⦄ := by
  unfold source.Source.key
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (CallsAre.drawKey_is hH a _ s.context p i) fun k hk => ?_
  step as ⟨z, hz⟩
  rw [hz, hk, ha, cast8' _ ho]

theorem source_wide_spec (H : Calls) (hH : CallsAre H) (s : source.Source) (p : U8) (i : U16) (ho : s.owner.val < 256) :
    source.Source.wide s p i ⦃ z => wide z.val = H.drawWide (key s.seed.val) s.owner.val (dig s.context) p.val i.val ⦄ := by
  unfold source.Source.wide
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (CallsAre.drawWide_is hH a _ s.context p i) fun k hk => ?_
  step as ⟨z, hz⟩
  rw [hz, hk, ha, cast8' _ ho]

theorem source_values_spec (H : Calls) (hH : CallsAre H) (s : source.Source) (p : U8) (i : U16) (n : Usize)
    (ho : s.owner.val < 256) (hn : n.val ≤ 2 ^ 32) :
    source.Source.values s p i n ⦃ z => z.val.length = n.val ∧
      Rust.nats z.val.val = residues (H.drawValues (key s.seed.val) s.owner.val (dig s.context) p.val i.val n.val) ⦄ := by
  unfold source.Source.values
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (CallsAre.drawValues_is hH a _ s.context p i n hn) fun k ⟨hk1, hk2⟩ => ?_
  step as ⟨z, hz⟩
  rw [hz, hk2, ha, cast8' _ ho]
  exact ⟨hk1, rfl⟩


/-! ## Streams and weights -/

variable {H : Calls} (hH : CallsAre H)
include hH

theorem stream_is (run : Std.Array U8 48#usize) (kind : Usize) (dealer t : U16) (k : Std.Array U8 32#usize) (len : Usize)
    (hk : kind.val < 256) (hd : dealer.val < 256) (ht : t.val < 256) (hl : len.val + 36 < 2 ^ 32) :
    deal.stream run kind dealer t k len ⦃ v =>
      Is v.val (H.stream (dig run) kind.val dealer.val t.val (key k) (len.val + 36)) ∧
      (H.stream (dig run) kind.val dealer.val t.val (key k) (len.val + 36)).length = len.val + 36 ⦄ := by
  have := rows36
  have := usize_big
  unfold deal.stream
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  refine spec_mono (CallsAre.stream_is hH run _ _ _ k i (by omega)) ?_
  rintro v ⟨h1, h2⟩
  rw [cast8' _ hk, cast8' _ hd, cast8' _ ht, show i.val = len.val + 36 by omega] at h2
  exact ⟨h2, by rw [← Is.len h2]; scalar_tac⟩

theorem weigh_is (run : Std.Array U8 48#usize) (kind : Usize) (dealer : U16) (parts : Slice (Std.Array U8 48#usize))
    (len : Usize) (hk : kind.val < 256) (hd : dealer.val < 256) (hl : len.val + 36 < 2 ^ 32) :
    deal.weigh run kind dealer parts len ⦃ v =>
      Is v.val (H.weigh (dig run) kind.val dealer.val (parts.val.map dig) (len.val + 35)) ∧
      (H.weigh (dig run) kind.val dealer.val (parts.val.map dig) (len.val + 35)).length = len.val + 35 ⦄ := by
  have := rows36
  have := usize_big
  unfold deal.weigh
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_mono (CallsAre.weigh_is hH run _ _ parts i1 (by omega)) ?_
  rintro v ⟨h1, h2⟩
  rw [cast8' _ hk, cast8' _ hd, show i1.val = len.val + 35 by omega] at h2
  exact ⟨h2, by rw [← Is.len h2]; scalar_tac⟩

theorem digests_of_spec (parts : Slice (alloc.vec.Vec U8)) :
    deal.digests_of parts ⦃ r => r.val.map dig = (parts.val.map octets).map H.part ⦄ := by
  unfold deal.digests_of deal.digests_of_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec (Std.Array U8 48#usize)) => v.val.length = k ∧
    v.val.map dig = ((parts.val.take k).map octets).map H.part) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' v hj e ⟨a1, a2⟩
    have hj : j.val < parts.val.length := by simpa using hj
    unfold deal.digests_of_loop.body log.part_digest
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    (try dsimp only); refine spec_bind ((CallsAre.log_is hH).1 _) ?_; rintro d hd
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, a1], ?_⟩
    rw [hv1, List.take_succ_eq_append_getElem hj, List.map_append, a2, ← hp]
    simp [hd, deref_eq, octets]
  · rintro it it' v e ⟨-, a2⟩
    unfold deal.digests_of_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩

end Refine.Seed.Session.Proof
