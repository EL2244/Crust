import Refine.Freshet.Proof.Base
import Refine.Freshet.Proof.Label
import Refine.Nilas.Proof.Vector.Pack
/-! # The writers of holding.rs -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open ControlFlow
open Refine.RangeKeys (sidx srange vpush vext q_val upTo zmut znew uadd umul)

theorem upTo_sum (l : List ℕ) (k : ℕ) (h : k ≤ l.length) : upTo l k = ∑ i ∈ Finset.range k, l[i]! * 2 ^ (23 * i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Refine.RangeKeys.upTo_succ l k (by omega), Finset.sum_range_succ, ih (by omega), mul_comm]
/-- Values that fill whole ring elements pack as FIPS 204 packs them. -/
theorem pack_flat {l : List U32} (hl : Red l) {m : ℕ} (h : l.length = 256 * m) :
    pack (fq l) = bitPack 23 fun i : Fin (m * 256) => l[i.val]!.val := by
  rw [Refine.RangeKeys.pack_eq, Refine.RangeKeys.map_val_fq hl, Refine.RangeKeys.fq_length, upTo_sum _ _ (by simp), h,
    mul_comm 256 m, Finset.sum_range, show Refine.RangeKeys.Spec.packedLen (m * 256) = m * 256 * 23 / 8 by
      unfold Refine.RangeKeys.Spec.packedLen; omega, bitPack, le, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  simp only [Refine.RangeKeys.nats_get]
  rfl
theorem row_spec (a : Words) (row : Std.Array U8 736#usize) (ha : ∀ j < 256, a.val[j]!.val < 2 ^ 23) :
    mldsa.encode.pack a 23#u32 row.to_slice 0#usize ⦃ r => (row.from_slice r).val.length = 736 ∧
      bytes (row.from_slice r).val = bitPack 23 fun j : Fin 256 => a.val[j.val]!.val ⦄ := by
  have hr : row.val.length = 736 := row.property
  refine spec_mono (Refine.Mldsa.pack_spec a 23#u32 _ 0#usize (by decide) (by decide) ha (by simp [hr])) ?_
  rintro r ⟨w1, w2⟩
  have hb : Fips204.bitlen (2 ^ 23 - 1) = 23 := Refine.Nilas.bitlen_mask (by decide)
  have hp := Fips204.simpleBitPack_length (Refine.Mldsa.ri a) (2 ^ 23 - 1)
  rw [hb] at hp
  have e : bytes r.val = Fips204.simpleBitPack (Refine.Mldsa.ri a) (2 ^ 23 - 1) := by
    rw [w1, List.drop_of_length_le (by simp only [bytes_length, to_slice_val, hr]; exact (hp.ge.trans (Nat.le_add_left _ _)))]
    simp
  have l1 : r.val.length = 736 := by rw [← bytes_length, e, hp]
  rw [Array.from_slice_val _ _ l1]
  refine ⟨l1, ?_⟩
  rw [e, Fips204.simpleBitPack_eq, hb]
  · exact congrArg _ (funext fun j => by rw [Refine.Nilas.ri_get])
  · intro j; rw [hb, Refine.Nilas.ri_get]; exact ha j j.isLt
@[step] theorem put_share_spec (out : alloc.vec.Vec U8) (v : Slice U32) (hv : Red v.val) (h256 : 256 ∣ v.val.length)
    (h : out.val.length + 736 * (v.val.length / 256) ≤ Usize.max) : holding.put_share out v ⦃ r =>
      bytes r.val = bytes out.val ++ pack (fq v.val) ∧ r.val.length = out.val.length + 736 * (v.val.length / 256) ⦄ := by
  have h23 : ∀ i : ℕ, v.val[i]!.val < 2 ^ 23 := fun i => (hv.get i).trans (by decide)
  have hm := v.property
  unfold holding.put_share holding.put_share_loop
  step as ⟨n, hn⟩
  have en : n.val = v.val.length / 256 := by simpa using hn
  apply spec_bind (index_loop _ (fun k (y : alloc.vec.Vec U8 × Words × Std.Array U8 736#usize) =>
      y.1.val.length = out.val.length + 736 * k ∧ bytes y.1.val = bytes out.val ++
        (List.range k).flatMap fun r : ℕ => bitPack 23 fun j : Fin 256 => v.val[256 * r + j.val]!.val)
    (fun y => y.1.val.length = out.val.length + 736 * n.val ∧ bytes y.1.val = bytes out.val ++
        (List.range n.val).flatMap fun r : ℕ => bitPack 23 fun j : Fin 256 => v.val[256 * r + j.val]!.val)
    0#usize n _ (by simp) ⟨by simp, by simp⟩ ?_ ?_)
  · rintro ⟨o, p, row⟩ ⟨h1, h2⟩
    apply spec_bind (Refine.Nilas.wipe_array _ (fun _ => ⟨_, rfl⟩) p); intro _ _
    apply spec_bind (Refine.Nilas.wipe_array _ (fun _ => ⟨_, rfl⟩) row); intro _ _
    refine (spec_ok _).2 ⟨?_, by rw [← en]; exact h1⟩
    rw [h2, Refine.Nilas.flat_pack 23 n.val (fun i => v.val[i]!.val) fun i _ => h23 i, pack_flat hv (m := n.val) (by omega)]
  · rintro g it it' ⟨o, p, row⟩ hg hn ⟨h1, h2⟩
    dsimp only at h1 h2
    unfold holding.put_share_loop.body
    dsimp only
    simp only [hn, lift, bind_tc_ok]
    apply spec_bind (umul 256#usize g (by scalar_tac)); intro i hi
    apply spec_bind (uadd g 1#usize (by scalar_tac)); intro i1 hi1
    apply spec_bind (umul 256#usize i1 (by scalar_tac)); intro i2 hi2
    replace hi : i.val = 256 * g.val := hi
    replace hi2 : i2.val = 256 * (g.val + 1) := by rw [hi2, hi1]; rfl
    apply spec_bind (srange _ _ _ 256 (by omega) (by omega)); rintro s1 ⟨e1, l1⟩
    apply spec_bind (copy_whole _ p _ l1); intro s2 e2
    have e : ∀ j < 256, (p.from_slice s2).val[j]! = v.val[256 * g.val + j]! := fun j hj => by
      rw [e2, e1, Refine.RangeKeys.cut_get _ _ _ _ hj, hi]
    apply spec_bind (row_spec _ row fun j hj => by rw [e j hj]; exact h23 _); rintro s4 ⟨l4, e4⟩
    apply spec_bind (vext _ _ (by rw [to_slice_val, l4]; omega)); rintro o1 ⟨a1, a2⟩
    refine (spec_ok _).2 ⟨_, rfl, by rw [a2, to_slice_val, l4, h1]; omega, ?_⟩
    rw [a1, h2, to_slice_val, e4, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    simp only [e _ (Fin.isLt _)]
  · rintro it it' ⟨o, p, row⟩ hn hs
    unfold holding.put_share_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem head_len : holding.HEAD ⦃ r => r.val = 97 ⦄ := by
  unfold holding.HEAD
  step*
@[step] theorem holding_head_spec (hw : Wide) (me : Usize) (tab : A64) (seed : A32) (keys : Slice U32) (hk : Red keys.val)
    (h256 : 256 ∣ keys.val.length) (h : keys.val.length < 2 ^ 56) : holding.Holding.head me tab seed keys ⦃ r =>
      bytes r.val.val = holdingHead me.val (bytes tab.val) (bytes seed.val) (fq keys.val) ∧
      r.val.val.length = 97 + 736 * (keys.val.length / 256) ⦄ := by
  have hp : setting.POLY_LEN.val = 736 := by simp [setting.POLY_LEN]
  have l1 : tab.val.length = 64 := tab.property
  have l2 : seed.val.length = 32 := seed.property
  unfold Wide at hw
  unfold holding.Holding.head
  step as ⟨i1, h1⟩
  have e1 : i1.val = keys.val.length / 256 := by simpa using h1
  step as ⟨i2, h2⟩
  apply spec_bind head_len; intro i3 h3
  step as ⟨i4, h4⟩
  simp only [znew, zmut, lift, bind_tc_ok]
  apply spec_bind (vpush _ _ (by rw [with_capacity_val, List.length_nil]; omega)); rintro v2 ⟨a2, b2⟩
  rw [with_capacity_val] at a2 b2
  simp only [List.length_nil] at b2
  apply spec_bind (vext v2 _ (by rw [to_slice_val]; omega)); rintro v4 ⟨a4, b4⟩
  rw [to_slice_val] at a4 b4
  apply spec_bind (vext v4 _ (by rw [to_slice_val]; omega)); rintro v6 ⟨a6, b6⟩
  rw [to_slice_val] at a6 b6
  apply spec_bind (put_share_spec v6 _ hk h256 (by omega)); rintro v8 ⟨a8, b8⟩
  refine (spec_ok _).2 ⟨?_, by dsimp only; omega⟩
  dsimp only
  rw [a8, a6, a4, a2, holdingHead, ← byte_cast]
  rfl
variable [Lock]
@[step] theorem put_elements_spec (out : alloc.vec.Vec U8) (l : Slice Elem) (hl : ∀ a ∈ l.val, Reduced a)
    (h : out.val.length + 26 * l.val.length ≤ Usize.max) : holding.put_elements out l ⦃ r =>
      bytes r.val = bytes out.val ++ encs (elems l.val) ∧ r.val.length = out.val.length + 26 * l.val.length ⦄ := by
  unfold holding.put_elements holding.put_elements_loop
  dsimp only
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => bytes y.val = bytes out.val ++ elemBytes (l.val.take k) ∧
    y.val.length = out.val.length + 26 * k) _ 0#usize l.len out (by simp) ⟨by simp [elemBytes], by simp⟩ ?_ ?_
  · rintro k it it' y h1 hn ⟨e1, e2⟩
    have hk : k.val < l.val.length := by simpa using h1
    unfold holding.put_elements_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    apply spec_bind (sidx _ _ hk); rintro _ rfl
    apply spec_bind (Refine.QuorumLock.encode_spec _ _ (hl _ (Refine.QuorumLock.get_mem hk)) (by omega)); intro z hz
    refine (spec_ok _).2 ⟨z, rfl, ?_, ?_⟩
    · rw [hz, e1, List.take_succ_eq_append_getElem hk, Refine.QuorumLock.elemBytes_append, Refine.QuorumLock.elemBytes_cons,
        getElem!_pos l.val _ hk]
      simp [elemBytes]
    · have := congrArg List.length hz
      simp only [bytes_length, List.length_append, le_length] at this
      omega
  · rintro it it' y hn ⟨e1, e2⟩
    unfold holding.put_elements_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, by rw [e1, encs_elems hl]; simp, by simpa using e2⟩
@[step] theorem carry_spec (v : Slice Elem) (w : Slice U32) (hv : ∀ a ∈ v.val, Reduced a) (hw : Red w.val)
    (hl : w.val.length ≤ v.val.length) : holding.carry v w ⦃ r => Reduced r ∧ elem U r = carry (elems v.val) (fq w.val) ⦄ := by
  unfold holding.carry holding.carry_loop
  dsimp only
  refine index_loop _ (fun k (y : Elem) => Reduced y ∧
    elem U y = ∑ b ∈ Finset.range k, (elems v.val)[b]! * ((fq w.val)[b]!.val : F)) _ 0#usize w.len _ (by simp)
    ⟨Refine.QuorumLock.zero_reduced, by simp [Refine.QuorumLock.elem_zero]⟩ ?_ ?_
  · rintro k it it' y h1 hn ⟨e1, e2⟩
    have hk : k.val < w.val.length := by simpa using h1
    have hk' : k.val < v.val.length := by omega
    unfold holding.carry_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    apply spec_bind (sidx _ _ hk'); rintro _ rfl
    apply spec_bind (sidx _ _ hk); rintro _ rfl
    apply spec_bind (Refine.QuorumLock.scale_add_spec Lock.root _ _ _ (hv _ (Refine.QuorumLock.get_mem hk')) (hw.get _) e1)
    rintro z ⟨a1, a2⟩
    refine (spec_ok _).2 ⟨z, rfl, a1, ?_⟩
    rw [a2, e2, Finset.sum_range_succ, elems_get _ hk', Refine.RangeKeys.fq_get, Refine.RangeKeys.val_cast (hw.get _), add_comm]
  · rintro it it' y hn ⟨e1, e2⟩
    unfold holding.carry_loop.body
    dsimp only
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, e1, by rw [e2, carry, Refine.RangeKeys.fq_length]; rfl⟩
@[step] theorem value_at_spec (p : Slice Elem) (i : Usize) (hp : ∀ a ∈ p.val, Reduced a) (hi : i.val < q) :
    lock.value_at p i ⦃ r => Reduced r ∧ elem U r = valueAt (elems p.val) i.val ⦄ := by
  rw [q_val] at hi
  have hc : (UScalar.cast .U32 i).val = i.val := by scalar_tac
  unfold lock.value_at
  simp only [lift, bind_tc_ok]
  refine spec_mono (Refine.QuorumLock.eval_spec Lock.root p _ _ _ _ (by omega) hp fun k hk => by simpa using hk) ?_
  rintro r ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [valueAt, elems_length]
  exact Finset.sum_congr rfl fun k hk => by rw [elems_get _ (Finset.mem_range.1 hk), hc]; simp

end Refine.Freshet
