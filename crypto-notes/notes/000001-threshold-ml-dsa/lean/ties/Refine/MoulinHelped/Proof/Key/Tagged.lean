import Refine.MoulinHelped.Proof.Key.Closing
import Refine.MoulinHelped.Proof.Tags.Test
import Refine.MoulinHelped.Proof.Task.Start
open Refine.Moulin MoulinMajority MoulinHelped
/-! # The share before its tags, the products that make the tags, and the start of the tag test -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ Refine.Helped.Pts Refine.Helped.Tags
variable {G : Setup} {role : Role} {keep : OutputShares}

section
variable {F : Type} {I : field.Scalar F} {m n k : ℕ} {f g : ℕ → ZMod m}
theorem joined_spec (L : Laws I m) (C : Copies I) {key extra : Slice F} (hk : Row L key.val n f) (he : Row L extra.val k g) {held : Usize}
    (h1 : n ≤ held.val) (h2 : held.val ≤ n + k) : moulin_helped.keygen.joined I key extra held ⦃ r =>
      Row L (alloc.vec.Vec.val r.1) held.val (fun i => if i < n then f i else g (i - n)) ∧
      Row L (alloc.vec.Vec.val r.2) (k - (held.val - n)) fun i => g (held.val - n + i) ⦄ := by
  have l1 := hk.1; have l2 := he.1
  unfold moulin_helped.keygen.joined
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (to_vec_any _ L.clone key) fun v ev => ?_
  step as ⟨i, ei⟩
  have ei : i.val = held.val - n := by scalar_tac
  step as ⟨s, es, ls⟩
  refine spec_bind (C.extend v s (by rw [ev]; scalar_tac)) fun all ea => ?_
  step as ⟨j, ej⟩
  have ej : j.val = held.val - n := by scalar_tac
  step as ⟨s1, e1⟩
  refine spec_bind (to_vec_any _ L.clone s1) fun v1 e2 => (spec_ok _).2 ⟨?_, by rw [e2, e1, ej]; exact he.drop _⟩
  rw [ea, ev, es, List.slice, List.drop_zero, Nat.sub_zero, ei]
  have := (hk.congr (g := fun i => if i < n then f i else g (i - n)) fun i hi => (if_pos hi).symm).append
    ((he.take (k := held.val - n) (by omega)).congr fun i _ => by simp)
  rwa [Nat.add_sub_cancel' h1] at this
theorem unmask_spec (L : Laws I m) {held opened : Slice F} (hh : Row L held.val (n + k) f) (ho : Row L opened.val k g) :
    moulin_helped.keygen.unmask I held opened ⦃ r => Row L r.val (n + k) fun i => f i + if i < n then 0 else g (i - n) ⦄ := by
  have l1 := hh.1; have l2 := ho.1; have := held.property
  unfold moulin_helped.keygen.unmask moulin_helped.keygen.unmask_loop
  step as ⟨a, ea⟩
  have ea : a.val = n := by scalar_tac
  have lo : opened.len.val = k := by simpa using l2
  refine span_loop _ (fun p (r : Slice F) => Row L r.val (n + k) fun i => f i + if n ≤ i ∧ i < n + p then g (i - n) else 0) _ _ _ _ (by simp)
    (hh.congr fun i _ => by rw [if_neg (by simp), add_zero]) (fun p it it' s _ hp e J => ?_) fun it it' s e J => ?_ <;>
    unfold moulin_helped.keygen.unmask_loop.body <;> simp only [e, bind_tc_ok]
  · have := J.1
    step as ⟨i, ei⟩
    refine spec_bind (J.at i (by omega)) fun t ht => spec_bind (ho.at p (by omega)) fun t1 h1 => spec_bind (L.add _ _ ht.1 h1.1) fun t2 h2 => ?_
    step as ⟨i1, e1⟩
    step as ⟨s', es⟩
    refine ⟨_, rfl, by simp [es, this], fun j hj => ?_⟩
    simp only [es, Slice.set_val_eq, List.getElem_set]
    split
    · obtain rfl : j = n + p.val := by omega
      exact ⟨h2.1, by rw [h2.2, ht.2, h1.2, ei, ea, if_neg (by omega), if_pos (by omega), add_zero, Nat.add_sub_cancel_left]⟩
    · exact ⟨(J.2 j _).1, (J.2 j _).2.trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
  · exact (spec_ok _).2 ⟨_, rfl, J.congr fun i hi => congrArg _ (by split_ifs <;> first | rfl | omega)⟩
end
theorem public_of_spec {p : Slice U64} {q : Slice U32} {d : Vals} (hp : HoldsP p.val 4269 d) (hq : HoldsQ q.val 2629 d) :
    moulin_helped.keygen.public_of p q ⦃ r => HoldsQ r.val 1280 (ofQ fun k => (d k).1.valMinAbs + (d k).2) ⦄ := by
  have big := Rust.usize_big
  have hp := row_p.1 hp; have hq := row_q.1 hq
  unfold moulin_helped.keygen.public_of moulin_helped.keygen.public_of_loop
  refine spec_bind Fips.len_l_spec fun n hn => span_loop _ (fun i (r : alloc.vec.Vec U32) => Row fqLaws r.val i fun k => (d k).1.valMinAbs + (d k).2)
    _ _ _ _ (by simp) (row_nil _) (fun i it it' t _ hi e K => ?_) fun it it' t e K => ?_ <;>
    unfold moulin_helped.keygen.public_of_loop.body <;> simp only [e, bind_tc_ok]
  · refine spec_bind (hp.at i (by omega)) fun f hf => spec_bind (narrow_spec f hf.1) fun f1 h1 => spec_bind (hq.at i (by omega)) fun f2 h2 =>
      spec_bind (fqLaws.add _ _ h1.1 h2.1) fun f3 h3 => ?_
    have := K.1
    step as ⟨t', et⟩
    exact ⟨_, rfl, et ▸ K.push ⟨h3.1, by rw [h3.2, h2.2, ← hf.2]; exact congrArg (· + _) h1.2⟩⟩
  · exact (spec_ok _).2 ⟨_, rfl, row_q.2 (hn ▸ K)⟩
theorem share_val : committee.SHARE.val = 2944 := by unfold committee.SHARE; rfl
theorem d_val : suite.D.val = 8 ∧ suite.DQ.val = 16 := by unfold suite.D suite.DQ; exact ⟨rfl, rfl⟩
theorem held_sizes : moulin_helped.tags.HELD ⦃ a => nats a.val = [5912, 2608] ⦄ := by
  have := share_val; have := d_val
  unfold moulin_helped.tags.HELD
  step as ⟨i, e⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
  refine spec_bind Fips.len_l_spec fun i3 e3 => ?_
  step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨i6, e6⟩
  show [i2.val, i6.val] = _
  rw [show i2.val = 5912 by omega, show i6.val = 2608 by omega]
variable {s : moulin_helped.keygen.KeyGen}
/-- The record before its tags, and the values of the test. -/
theorem untagged_spec (h : KeptIs .live s.inner keep) : s.untagged ⦃ r =>
    PairIs r.1 (5912, 2608) (keyWithMasks keep) ∧ PairIs r.2 (56, 112) (keep .tagTest) ⦄ := by
  have big := Rust.usize_big
  have t1 := row_p.1 (show HoldsP _ _ _ from h.tied); have t2 := row_p.1 (show HoldsP _ _ _ from h.gram)
  have t3 := row_q.1 (show HoldsQ _ _ _ from h.masksQ)
  have x1 := row_p.1 (show HoldsP _ _ _ from h.extra.1); have x2 := row_q.1 (show HoldsQ _ _ _ from h.extra.2)
  unfold moulin_helped.keygen.KeyGen.untagged keygen.KeyGen.held
  rcases ex : s.inner.extra with ⟨a, b⟩
  rw [ex] at x1 x2
  simp only [secret_new, secret_deref, bind_tc_ok, bind_assoc_eq, Std.uncurry_apply_pair]
  refine spec_bind (min_spec _ _) fun i hi => spec_bind (vec_to _ i (by rw [hi]; simp)) fun u hu => spec_bind (fp_to_vec u) fun v hv =>
    spec_bind (secret_extend _ (fun _ => rfl) v _ (by rw [deref_val, hv, hu, List.length_take, t2.1, t1.1]; omega)) fun p hp =>
    spec_bind Fips.len_l_spec fun j hj => spec_bind (min_spec _ _) fun i' hi' => spec_bind (vec_to _ i' (by rw [hi']; simp)) fun u' hu' =>
    spec_bind (to_vec_q u') fun q hq => spec_bind held_sizes fun z hz => spec_bind (pair_at hz).1 fun n hn => ?_
  have kp : Row fpLaws (alloc.vec.Vec.deref p).val 2944 fun k => (keep .key k).1 := by
    rw [deref_val, show alloc.vec.Vec.val p = _ from hp, deref_val, hv, hu, hi, vec_len_val, t1.1, coords2816]
    exact ((t1.take (k := 2816) (by omega)).congr fun k hk => by rw [if_pos hk]).append t2
  have kq : Row fqLaws (alloc.vec.Vec.deref q).val 1280 fun k => (keep .tieMask k).2 := by
    rw [deref_val, hq, hu', hi', vec_len_val, t3.1, hj]; exact t3.take (by omega)
  refine spec_bind (joined_spec fpLaws copies_p kp ((deref_val a).symm ▸ x1) (by omega) (by omega)) fun ⟨p1, p2⟩ ⟨a1, a2⟩ => ?_
  refine spec_bind held_sizes fun z' hz' => spec_bind (pair_at hz').2 fun n' hn' =>
    spec_bind (joined_spec fqLaws copies_q kq ((deref_val b).symm ▸ x2) (by omega) (by omega)) fun ⟨q1, q2⟩ ⟨b1, b2⟩ => (spec_ok _).2 ?_
  rw [hn] at a1 a2; rw [hn'] at b1 b2
  refine ⟨⟨row_p.2 (a1.congr fun k hk => ?_), row_q.2 (b1.congr fun k hk => ?_)⟩, row_p.2 (a2.congr fun k _ => by simp), row_q.2 (b2.congr fun k _ => by simp)⟩ <;>
    simp only [keyWithMasks, cat] <;> split_ifs <;> first | rfl | omega
/-- What the call before round 24 puts into more. -/
def moreFor (s : moulin_helped.keygen.KeyGen) : Result Tags.Pair := do
  let ((a, b), test) ← s.untagged
  let p ← moulin_helped.tags.tag_products 8#usize field.Fp.Insts.Moulin_coreFieldScalar (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref test.1)
  let q ← moulin_helped.tags.tag_products 16#usize field.Fq.Insts.Moulin_coreFieldScalar (alloc.vec.Vec.deref b) (alloc.vec.Vec.deref test.2)
  ok (p, q)
theorem more_spec (hw : System.Platform.numBits = 64) (h : KeptIs .live s.inner keep) :
    moreFor s ⦃ m => MoreIs { s.inner with more := m } keep ⦄ := by
  unfold moreFor
  refine spec_bind (untagged_spec h) ?_
  rintro ⟨⟨a, b⟩, c, d⟩ ⟨h1, h2⟩
  exact spec_bind (tag_products_p (k := 7) hw ((deref_val a).symm ▸ h1.1) ((deref_val c).symm ▸ h2.1) (by omega)) fun p hp =>
    spec_bind (tag_products_q (k := 7) hw ((deref_val b).symm ▸ h1.2) ((deref_val d).symm ▸ h2.2) (by omega)) fun q hq => (spec_ok _).2 ⟨hp, hq⟩
theorem tagKey_add (a b : Vals) : tagKey (a + cat (2960, 1312) 0 b) = tagKey a := by
  unfold tagKey wide
  congr 2 <;> funext c <;> simp only [skip, cat, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> rw [if_pos (by omega)] <;> exact add_zero _
/-- The test on the record with its tags, from the sums d of round 24. -/
theorem test_spec {ρ y sid d} {H : Here G} (h : Lately role ρ y sid keep s.inner H) (hd : SumsAre s.inner d) : s.test ⦃ r =>
    TagIs H.l.task (role ≠ .follower) r.1 6 (keyTagged d keep) (keep .tagTest) (skip (4253, 2597) d) (fun _ => 0) 0 [] ∧
      ∃ e k1 k2 k3 k4 k5 k6, r.2 = { s with inner := { s.inner with extra := e, tied := k1, gram := k2, bits := k3, masks := k4, masks_q := k5, own := k6 } } ⦄ := by
  have := share_val; have := d_val; have w64 := h.ch.group.sound.wide
  unfold moulin_helped.keygen.KeyGen.test
  rcases es : s.inner.sums with ⟨p, q⟩
  rw [SumsAre, es] at hd
  have rp := row_p.1 hd.1; have rq := row_q.1 hd.2
  have lp := rp.1; have lq := rq.1
  dsimp only at lp lq
  simp only [Std.uncurry_apply_pair, deal_none, forget_eq, bind_tc_ok]
  refine spec_bind wide1301 fun i hi => ?_
  step as ⟨i1, e1⟩; step as ⟨a, ea⟩
  refine spec_bind wide1301 fun i2 h2 => spec_bind Fips.len_l_spec fun i3 h3 => ?_
  step as ⟨i4, e4⟩; step as ⟨b, eb⟩
  have ea : a.val = 4253 := by omega
  have eb : b.val = 2597 := by omega
  refine spec_bind (vec_from p a (by omega)) fun u hu => spec_bind (fp_to_vec u) fun v hv => spec_bind (vec_from q b (by omega)) fun u1 hu1 =>
    spec_bind (to_vec_q u1) fun v1 hv1 => spec_bind h.ch.is_party fun c hc => ?_
  have sm : PairIs (v, v1) (16, 32) (skip (4253, 2597) d) :=
    ⟨row_p.2 (by rw [hv, hu, ea]; exact rp.drop 4253), row_q.2 (by rw [hv1, hu1, eb]; exact rq.drop 2597)⟩
  split
  swap
  · exact spec_bind (Tags.new_spec fun r => absurd (by simpa [hc] using r) ‹¬ c = true›) fun tt u => (spec_ok _).2 ⟨u.1, s.inner.extra, s.inner.tied, s.inner.gram, s.inner.bits, s.inner.masks, s.inner.masks_q, s.inner.own, rfl⟩
  obtain rfl := h.live (by simpa [hc] using ‹c = true›)
  refine spec_bind (untagged_spec h.kept) ?_
  rintro ⟨⟨x1, x2⟩, test⟩ ⟨hx, ht⟩
  simp only [Std.uncurry_apply_pair, secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  refine spec_bind (public_of_spec ((deref_val p).symm ▸ hd.1) ((deref_val q).symm ▸ hd.2)) fun pb hpb => spec_bind wide1301 fun i5 h5 =>
    spec_bind (vec_range p i5 a (by omega) (by omega)) fun s7 e7 => spec_bind (unmask_spec fpLaws (n := 2960) (k := 2952) (row_p.1 hx.1)
      (by rw [e7, List.slice, ea, h5]; exact (rp.drop 1301).take (by omega))) fun s8 h8 => spec_bind wide1301 fun i6 h6 =>
    spec_bind (vec_range q i6 b (by omega) (by omega)) fun s10 e10 => spec_bind (unmask_spec fqLaws (n := 1312) (k := 1296) (row_q.1 hx.2)
      (by rw [e10, List.slice, eb, h6]; exact (rq.drop 1301).take (by omega))) fun s11 h11 =>
    spec_bind (shift_q (x := keyWithMasks keep + cat (2960, 1312) 0 (skip (1301, 1301) d)) w64 (row_q.2 (h11.congr fun k _ => ?_))
      ((deref_val pb).symm ▸ hpb)) fun s15 h15 => spec_bind (Tags.new_spec (t := H.l.task) fun _ => ⟨⟨row_p.2 (h8.congr fun k hk => ?_),
        row_q.2 ((row_q.1 h15).congr fun k hk => ?_)⟩, ht, sm, (if_pos h.plain.2.1).mpr ⟨rfl, rfl⟩, by omega⟩) fun tt u => (spec_ok _).2 ⟨u.1, _, _, _, _, _, _, _, rfl⟩
  · simp only [cat, skip, Pi.add_apply, Prod.snd_add]; split_ifs <;> rfl
  · simp only [keyTagged, cut, cat, skip, MoulinHelped.byCoef, Pi.add_apply, Prod.fst_add, if_pos (show k < 5912 from hk)]; split_ifs <;> simp_all
  · rw [tagKey_add]
    simp only [keyTagged, cut.eq_1 (5912, 2608), if_pos (show k < 2608 from hk), cat, Pi.add_apply, Prod.snd_add]
    split_ifs
    · simp only [Pi.zero_apply, Prod.snd_zero, add_zero]
    · ring
end Refine.Helped.Key
