import Refine.PingoHelped.Proof.Dealt.DealsSide
import Refine.PingoHelped.Proof.Dealt.DealsBits
/-! # Deal::new, lengths, parts and the tree -/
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

abbrev cellP := fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose
abbrev cellB := ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645
theorem closedP : Closed cellP fun x => ∃ v, IsFp x v where
  unit := (spec_ok _).2 ⟨1, by unfold fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.UNIT; exact isFp_one⟩
  origin := (spec_ok _).2 trivial
  point q h := by
    show fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.point q ⦃ _ ⦄
    unfold fp.Fp.Insts.Glaze_helpedDealtWedgeCellFpFpLoose.point
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast .U64 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
    step as ⟨i, hi⟩
    exact spec_mono (small_spec i) fun r hr => ⟨_, hr⟩
  neg a := fun ⟨_, h⟩ => spec_mono (neg_spec h) fun _ _ => trivial
  gap a b := fun ⟨_, h⟩ ⟨_, h'⟩ => spec_mono (sub_spec h h') fun _ hr => ⟨_, hr⟩
  product a b := fun ⟨_, h⟩ ⟨_, h'⟩ => spec_mono (mul_spec h h') fun _ hr => ⟨_, hr⟩
  inverse a := fun ⟨_, h⟩ => spec_mono (inverse_spec h) fun _ hr => ⟨_, hr⟩
  clone _ := rfl
theorem closedB (hw : Words64) : Closed cellB fun x => x.val < 32 where
  unit := (spec_ok _).2 (by unfold ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.UNIT; simp)
  origin := (spec_ok _).2 trivial
  point q h := by
    show ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.point q ⦃ _ ⦄
    unfold ArrayU645.Insts.Glaze_helpedDealtWedgeCellU8ArrayArrayU64512ArrayU645.point
    simp only [lift, bind_tc_ok]
    have : (UScalar.cast .U8 q).val = q.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h.trans (by decide))
    step as ⟨i, hi⟩
    omega
  neg a _ := (spec_ok _).2 trivial
  gap a b h h' := (spec_ok _).2 (by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (n := 5) h h')
  product a b h h' := spec_mono ((binary hw).1 a b _ _ ⟨h, rfl⟩ ⟨h', rfl⟩).1 fun _ hr => hr.1
  inverse a h := spec_mono ((binary hw).1 a a _ _ ⟨h, rfl⟩ ⟨h, rfl⟩).2 fun _ hr => hr.1
  clone _ := rfl

/-- The fields of a deal that the calls read. -/
structure DealFields (d : deal.Deal) (D : Deal) : Prop where
  label : bytes d.label.val = D.label ∧ d.label.length = 69
  counts : d.dealer.val = D.dealer ∧ d.residues.val = D.residues ∧ d.small.val = D.small ∧ d.t = 25#usize ∧ D.dealer < 25
  prime : IsSide d.prime D.dealer D.a D.residues
  binary : IsSide d.binary D.dealer D.a D.small
theorem new_is (hw : Words64) (a q n m : Usize) (pid use b) (h1 : 1 ≤ a.val) (h6 : a.val ≤ 6) (hq : q.val < 25) (hn : n.val < 2 ^ 24) (hm : m.val ≤ 64) :
    deal.Deal.new 25#usize 12#usize a pid q q use b n m ⦃
      (DealFields · ⟨bytes pid.val ++ two q.val ++ bytes [use] ++ two b.val, q.val, a.val, n.val, m.val⟩) ⦄ := by
  have mx := hw.max
  unfold deal.Deal.new
  step as ⟨i, hi⟩
  step
  step
  step
  step
  step
  step
  simp only [lift, bind_tc_ok]
  step as ⟨l0, e0⟩
  step as ⟨x, hx⟩
  have : l0.val.length = 64 := by simp [e0]
  step as ⟨l1, e1⟩
  have : l1.val.length = 66 := by simp [e1, e0]
  step as ⟨l2, e2⟩
  step as ⟨y, hy⟩
  have : l2.val.length = 67 := by simp [e2, e1, e0]
  step as ⟨l3, e3⟩
  have l : l3.val.length = 69 := by simp [e3, e2, e1, e0]
  step as ⟨j, hj⟩
  step as ⟨h, hh⟩
  step with side_new hw closedP q a n (alloc.vec.Vec.deref l3) 0#u8 hq h6 hn (by simp [l]) as ⟨p, hp⟩
  step as ⟨k, hk⟩
  step as ⟨e, he⟩
  step as ⟨a', ha'⟩
  rw [show e = 12#usize from UScalar.eq_of_val_eq (by scalar_tac), show a' = a from UScalar.eq_of_val_eq (by scalar_tac)]
  step with side_new hw (closedB hw) q a m (alloc.vec.Vec.deref l3) 1#u8 hq h6 (by omega) (by simp [l]) as ⟨s, hs⟩
  exact ⟨⟨by simp [e3, e2, e1, e0, hx, hy], l⟩, ⟨rfl, rfl, rfl, rfl, hq⟩, hp, hs⟩

variable {d : deal.Deal} {D : Deal}
theorem IsDeal.shaped (hw : Words64) (h : IsDeal d D) : DealFields d D ∧ 0 < D.residues := by
  obtain ⟨h1, h2, h3, h4, h5, h6, a, pid, q, use, b, n, m, e, rfl⟩ := h
  have := new_is hw a q n m pid use b h1 h2 h3 h5 h6
  rw [e, spec_ok] at this
  exact ⟨this, h4⟩
theorem member_iff {q i : ℕ} (hd : D.dealer < 25) : D.member q = some i ↔ i < 11 ∧ q = (D.dealer + 1 + i) % 25 := by
  unfold Deal.member
  dsimp only
  split <;> simp only [Option.some.injEq, reduceCtorEq, false_iff] <;> omega

variable (hw : Words64) (h : DealFields d D) (h0 : 0 < D.residues)
include h h0 in
theorem readers_is : deal.Deal.readers d ⦃ r => nats r.val = (List.range 11).map (fun i => (D.dealer + 1 + i) % 25) ∧ r.length = 11 ∧ r.len.val = 11 ⦄ := by
  have e1 := h.prime.2.1
  have e2 := congrArg List.length h.binary.2.1
  rw [if_pos h0] at e1
  have l : d.prime.readers.val.length = 11 := by simpa using congrArg List.length e1
  have : d.binary.readers.val.length ≤ 11 := by split at e2 <;> simp at e2 <;> simp [e2]
  unfold deal.Deal.readers
  dsimp only
  rw [if_pos (by scalar_tac)]
  exact (spec_ok _).2 ⟨by rw [deref_val, e1], by simpa using l, by simpa using l⟩
include hw in
theorem depth11 (n : Usize) (hn : n.val = 11) : pingo.tree.depth n ⦃ r => r.val = 4 ⦄ :=
  spec_mono (depth_spec hw n (by omega)) fun r hr => by rw [hr, hn]; decide +kernel
include hw h h0
theorem reader_is (q : Usize) (hq : q.val < 25) : deal.Deal.reader d q ⦃ r => r.map (·.val) = D.member q.val ⦄ := by
  have m := hw.max
  obtain ⟨c1, -, -, c4, c5⟩ := h.counts
  unfold deal.Deal.reader Deal.member
  rw [c4]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨i, hi⟩
  have vi : i.val = (q.val + 24 - D.dealer) % 25 := by rw [hi]; congr 1; scalar_tac
  rw [if_pos (by scalar_tac)]
  step with readers_is h h0 as ⟨s, _, _, ls⟩
  split
  · rw [if_pos ⟨hq, by scalar_tac⟩]; exact (spec_ok _).2 (by simp [vi])
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
omit h0 in
theorem listing_len_is : deal.Deal.listing_len d ⦃ r => r.val = D.listingLength ∧ r.val < 2 ^ 40 ⦄ := by
  have m := hw.max
  have := five
  have := bytes10
  unfold deal.Deal.listing_len Deal.listingLength
  step with side_listed hw h.prime as ⟨a, ha, _⟩
  step as ⟨b, hb⟩
  step with side_listed hw h.binary as ⟨c, hc, _⟩
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  scalar_tac
theorem part_len_is (q : Usize) (hq : q.val < 25) : deal.Deal.part_len d q ⦃ r => r.val = D.partLength q.val ∧ r.val < 2 ^ 40 ⦄ := by
  have m := hw.max
  have := five
  have := bytes10
  unfold deal.Deal.part_len Deal.partLength
  step with reader_is hw h h0 q hq as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | i
  · exact (spec_ok _).2 ⟨rfl, by simp⟩
  obtain ⟨hi, e⟩ := (member_iff h.counts.2.2.2.2).1 ho.symm
  simp only [Option.isNone_some, Bool.false_eq_true, if_false, Option.map_some, Option.elim]
  step with side_reads hw h.prime q _ hi e as ⟨u, hu⟩
  step with side_reads hw h.binary q _ hi e as ⟨v, hv⟩
  have b1 := (reads_facts h.prime.2.2.2.2.1 h.prime.2.2.2.2.2 hi).1
  have b2 := (reads_facts h.binary.2.2.2.2.1 h.binary.2.2.2.2.2 hi).1
  rw [← hu, List.length_map] at b1 ⊢
  rw [← hv, List.length_map] at b2 ⊢
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨e, he⟩
  step with readers_is h h0 as ⟨s, _, _, ls⟩
  step with depth11 hw _ ls as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨r, hr⟩
  scalar_tac
omit h h0 hw in
theorem index_trip (v : alloc.vec.Vec (Usize × Usize × Bool)) (y : Usize) (hy : y.val < v.val.length) : ∃ a b c, v.val[y.val] = (a, b, c) ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize × Bool)) v y = ok (a, b, c) := by
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v y hy)
  exact ⟨_, _, _, rfl, by rw [alloc.vec.Vec.index_slice_index, ez, hz]; rfl⟩
theorem part_is (q : Usize) (i : ℕ) (hi : i < 11) (e : q.val = (D.dealer + 1 + i) % 25) (x : Slice U8) (hx : x.length = D.listingLength) :
    deal.Deal.part d q x ⦃ r => bytes r.val = D.part (bytes x.val) i ∧ r.length < 2 ^ 43 ⦄ := by
  have m := hw.max
  have := five
  have ten := bytes10
  have hx : x.val.length = 10 * listed D.a D.residues + (5 * listed D.a D.small + 7) / 8 := hx
  unfold deal.Deal.part Deal.part
  step with side_reads hw h.prime q _ hi e as ⟨u, hu⟩
  step with side_reads hw h.binary q _ hi e as ⟨v, hv⟩
  obtain ⟨b1, f1⟩ := reads_facts h.prime.2.2.2.2.1 h.prime.2.2.2.2.2 hi
  obtain ⟨b2, f2⟩ := reads_facts h.binary.2.2.2.2.1 h.binary.2.2.2.2.2 hi
  have g1 := (listed_lt h.prime.2.2.2.2.1 h.prime.2.2.2.2.2).2
  have g2 := (listed_lt h.binary.2.2.2.2.1 h.binary.2.2.2.2.2).2
  rw [← hu] at b1 f1 ⊢
  rw [← hv] at b2 f2 ⊢
  rw [List.length_map] at b1 b2
  step with readers_is h h0 as ⟨s, _, _, ls⟩
  step with depth11 hw _ ls as ⟨f, hf⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨k, hk⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = (u.val.map trip).flatMap (fun r => ((bytes x.val).drop (10 * r.2.1)).take 10) ∧
    r.length = 10 * u.val.length) ?_ fun o ⟨o1, o2⟩ => ?_
  · unfold deal.Deal.part_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec U8) => bytes r.val = ((u.val.take j).map trip).flatMap (fun r => ((bytes x.val).drop (10 * r.2.1)).take 10) ∧
      r.length = 10 * j) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
    · intro j it it' r hj e ⟨r1, r2⟩
      have hj : j.val < u.val.length := by simpa using hj
      obtain ⟨p1, p2, p3, ep, ix⟩ := index_trip u j hj
      have := (f1 _ (List.mem_map_of_mem (List.getElem_mem hj))).2
      rw [ep] at this
      simp only [trip] at this
      simp only [deal.Deal.part_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ix]
      step as ⟨y1, e1⟩
      step as ⟨y2, e2⟩
      step as ⟨y3, e3⟩
      rw [ten] at e1 e3
      step as ⟨t, ht, lt⟩
      have : r.val.length + t.val.length ≤ Usize.max := by scalar_tac
      step as ⟨r', hr⟩
      refine ⟨r', rfl, ?_, by simp [hr]; scalar_tac⟩
      rw [hr, bytes_append, r1, List.take_succ_eq_append_getElem hj, List.map_append, List.flatMap_append, ep, ht, List.slice, bytes_take, bytes_drop,
        e1, e3, e2, show 10 * (p2.val + 1) - 10 * p2.val = 10 by omega]
      simp [trip]
    · intro it it' r e hr
      simp only [deal.Deal.part_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, by simpa using hr⟩
  step with side_listed hw h.prime as ⟨n, hn, _⟩
  step as ⟨n', hn'⟩
  rw [ten, hn] at hn'
  step as ⟨t, ht, lt⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => nats r.val = (v.val.map trip).map fun r => number (bytes t.val) / 2 ^ (5 * r.2.1) % 32) ?_ fun w hw' => ?_
  · unfold deal.Deal.part_loop1
    refine index_loop _ (fun j (r : alloc.vec.Vec U8) => nats r.val = ((v.val.take j).map trip).map fun r => number (bytes t.val) / 2 ^ (5 * r.2.1) % 32)
      _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
    · intro j it it' r hj e hr
      have hj : j.val < v.val.length := by simpa using hj
      have : r.val.length = j.val := by simpa [hj.le] using congrArg List.length hr
      obtain ⟨p1, p2, p3, ep, ix⟩ := index_trip v j hj
      have := (f2 _ (List.mem_map_of_mem (List.getElem_mem hj))).2
      rw [ep] at this
      simp only [trip] at this
      simp only [deal.Deal.part_loop1.body, e, bind_tc_ok, uncurry_apply_pair, ix]
      step with take_is hw t p2 (by scalar_tac) (by omega) as ⟨y, hy⟩
      step as ⟨r', hr'⟩
      refine ⟨r', rfl, ?_⟩
      rw [hr', nats_append, hr, List.take_succ_eq_append_getElem hj, List.map_append, List.map_append, ep]
      simp [trip, nats, hy]
    · intro it it' r e hr
      simpa [deal.Deal.part_loop1.body, e] using hr
  have lw : w.val.length = v.val.length := by simpa using congrArg List.length hw'
  step with pack_is hw (alloc.vec.Vec.deref w) o (fun y hy => by
    have : y.val ∈ nats w.val := List.mem_map_of_mem (deref_val w ▸ hy)
    rw [hw'] at this
    obtain ⟨z, -, e⟩ := List.mem_map.1 this
    omega) (by simp [lw]; omega) (by omega) as ⟨r, hr⟩
  step with wipe_u8 w
  have lr := congrArg List.length hr
  simp only [bytes_length, List.length_append, putBits_length, List.sum_replicate, smul_eq_mul, Slice.length, deref_val, lw] at lr
  refine ⟨?_, by scalar_tac⟩
  rw [hr, o1, deref_val, hw', ht, bytes_drop, hn']
  simp [lw]
omit h0
theorem leaf_of (q : Usize) (x : Slice U8) (hx : x.length < 2 ^ 56) : deal.Deal.leaf d q x ⦃ r => bytes r.val = D.leaf q.val (bytes x.val) ⦄ := by
  have := h.label.2
  unfold deal.Deal.leaf
  simp only [lift, bind_tc_ok]
  step as ⟨b, hb⟩
  refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, Deal.leaf, hb, h.label.1] using hr
theorem node_of (q : Usize) (x y : Digest) : deal.Deal.node d q x y ⦃ r => bytes r.val = D.node q.val (bytes x.val) (bytes y.val) ⦄ := by
  have := h.label.2
  have e : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 q)).val = le 4 q.val := by
    have (y : U32) : bytes (core.num.U32.to_le_bytes y).val = le 4 y.val := by simpa [core.num.U32.to_le_bytes] using toLE_bytes 4 y.bv
    rw [this, UScalar.cast_val_eq, ← le_mod 4 q.val]; rfl
  unfold deal.Deal.node
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, Deal.node, e, h.label.1] using hr
theorem top_of (x : Digest) : deal.Deal.top d x ⦃ r => bytes r.val = D.top (bytes x.val) ⦄ := by
  have := h.label.2
  unfold deal.Deal.top
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec (laws hw) (namedD _ (by simp)) _ (by simp; scalar_tac)) fun r hr => ?_
  simpa [parts, Deal.top, h.label.1] using hr
include h0 in
theorem tree_is (x : Slice U8) (hx : x.length = D.listingLength) : deal.Deal.tree d x ⦃ ps ns =>
    (owned ps.val = (List.range 11).map (D.part (bytes x.val)) ∧ ∀ v ∈ ps.val, v.length < 2 ^ 43) ∧ ns.length = 32 ∧
      ∀ k, 1 ≤ k → k < 32 → bytes (ns.val[k]!).val = D.nodeAt (bytes x.val) (4 - Nat.log 2 k) k ⦄ := by
  have m := hw.max
  have nb : UScalarTy.Usize.numBits = 64 := hw
  have lg : ∀ k < 32, 1 ≤ k → (16 ≤ k → Nat.log 2 k = 4) ∧ (k < 16 → 4 - Nat.log 2 k = 4 - Nat.log 2 (2 * k) + 1 ∧ Nat.log 2 (2 * k + 1) = Nat.log 2 (2 * k)) := by
    decide +kernel
  unfold deal.Deal.tree
  step with readers_is h h0 as ⟨s, hs, ls', ls⟩
  step with depth11 hw _ ls as ⟨f, hf⟩
  step as ⟨w, hw', _⟩
  have vw : w.val = 16 := by rw [hw', hf]; simp [Usize.size, Usize.numBits, show System.Platform.numBits = 64 from hw]
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n (array_clone _)) fun z ⟨ez, lz⟩ => ?_
  refine spec_bind (Pₘ := fun r => (owned r.1.val = (List.range 11).map (D.part (bytes x.val)) ∧ ∀ v ∈ r.1.val, v.length < 2 ^ 43) ∧ r.2.length = 32 ∧
    ∀ k, 16 ≤ k → k < 32 → bytes (r.2.val[k]!).val = D.nodeAt (bytes x.val) 0 k) ?_ ?_
  · unfold deal.Deal.tree_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec Digest) =>
      (owned r.1.val = (List.range j).map (D.part (bytes x.val)) ∧ ∀ v ∈ r.1.val, v.length < 2 ^ 43) ∧ r.2.length = 32 ∧
      ∀ k, 16 ≤ k → k < 32 → bytes (r.2.val[k]!).val = if k < 16 + j then D.nodeAt (bytes x.val) 0 k else .replicate 64 0) _ _ _ _ (by simp)
      ⟨⟨by simp [owned], by simp⟩, by scalar_tac, fun k h1 h2 => ?_⟩ ?_ ?_
    · rw [if_neg (by simp; omega), ez, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl
    · rintro j it it' ⟨ps, ns⟩ hj e ⟨⟨r1, r2⟩, r3, r4⟩
      dsimp only at r1 r2 r3 r4
      have hj : j.val < 11 := by omega
      have lp : ps.val.length = j.val := by simpa [owned] using congrArg List.length r1
      have vq : ∀ hh, (s.val[j.val]'hh).val = (D.dealer + 1 + j.val) % 25 := fun hh => by
        have := congrArg (·[j.val]?) hs
        simpa [nats, hh, hj] using this
      simp only [deal.Deal.tree_loop0.body, e, bind_tc_ok]
      step as ⟨q, hq⟩
      step with part_is hw h h0 q j.val hj (hq ▸ vq _) x hx as ⟨v, hv, lv⟩
      step as ⟨ps', hp⟩
      step as ⟨q', hq'⟩
      have : ps'.val.length = j.val + 1 := by simp [hp, lp]
      step as ⟨v', hv'⟩
      have : v' = v := by rw [hv']; simp [hp, lp]
      subst this
      step with leaf_of hw h q' (alloc.vec.Vec.deref v') (lt_trans (by rw [Slice.length, deref_val]; exact lv) (by norm_num)) as ⟨a, ha⟩
      step as ⟨k0, hk⟩
      step as ⟨_, put, _, hput⟩
      refine ⟨_, rfl, ?_⟩
      refine ⟨by rw [hp, List.range_succ, List.map_append, ← r1]; simp [owned, hv], fun z hz => (List.mem_append.1 (hp ▸ hz)).elim (r2 z)
        fun c => List.mem_singleton.1 c ▸ lv, by simp [hput]; exact r3, fun k h1 h2 => ?_⟩
      simp only [hput, alloc.vec.Vec.set_val_eq]
      rw [Nm.bang_set _ _ _ _ (show k0.val < ns.val.length by rw [show ns.val.length = 32 from r3]; omega)]
      split_ifs with c1 c2 c3
      · rw [ha, deref_val, hv, hq', vq, Deal.nodeAt, if_pos (by omega), show k - 16 = j.val by omega]
      · omega
      · rw [r4 k h1 h2, if_pos (by omega)]
      · rw [r4 k h1 h2, if_neg (by omega)]
    · rintro it it' ⟨ps, ns⟩ e ⟨r1, r3, r4⟩
      simp only [deal.Deal.tree_loop0.body, e, bind_tc_ok]
      rw [ls] at r1 r4
      refine (spec_ok _).2 ⟨_, rfl, r1, r3, fun k h1 h2 => ?_⟩
      rw [r4 k h1 h2]
      split
      · rfl
      · rw [Deal.nodeAt, if_neg (by omega)]
  rintro ⟨ps, ns⟩ ⟨r1, r2, r3⟩
  simp only [uncurry_apply_pair]
  rw [rev_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.length = 32 ∧ ∀ k, 1 ≤ k → k < 32 → bytes (r.val[k]!).val = D.nodeAt (bytes x.val) (4 - Nat.log 2 k) k) ?_
    fun r hr => (spec_ok _).2 ⟨r1.1, r1.2, hr⟩
  unfold deal.Deal.tree_loop1
  refine Nm.falling_loop _ (fun j (r : alloc.vec.Vec Digest) => r.length = 32 ∧
    ∀ k, j ≤ k → k < 32 → bytes (r.val[k]!).val = D.nodeAt (bytes x.val) (4 - Nat.log 2 k) k) _ _ _ _ (by simp [vw])
    ⟨r2, fun k h1 h2 => by rw [r3 k (vw ▸ h1) h2, (lg k h2 (by omega)).1 (vw ▸ h1)]⟩ ?_ ?_
  · intro j it it' r h1 h2 e ⟨g1, g2⟩
    have h1 : 1 ≤ j.val := h1
    simp only [deal.Deal.tree_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨z', hz⟩
    step with node_of hw h j y z' as ⟨u, hu⟩
    step as ⟨_, put, _, hput⟩
    refine ⟨_, rfl, by simp [hput]; exact g1, fun k k1 k2 => ?_⟩
    simp only [hput, alloc.vec.Vec.set_val_eq]
    rw [Nm.bang_set _ _ _ _ (by scalar_tac)]
    split_ifs with c1
    · obtain ⟨l1, l2⟩ := (lg j.val (by omega) h1).2 (by omega)
      rw [c1, hu, hy, hz, Nm.bang_eq, Nm.bang_eq, g2 _ (by omega) (by omega), g2 _ (by omega) (by omega), l1, Deal.nodeAt, ha, hc, hb, l2]
    · exact g2 k (by omega) k2
  · intro it it' r e hr
    simp only [deal.Deal.tree_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

end Refine.PingoHelped.Dealt
