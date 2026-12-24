import Refine.RimeWider.Proof.Bytes
import Refine.AllLive.Proof.Dealer
/-! # Writing a record -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index vec_range_mut word_at packed_add packed_length toVec_vq)

namespace Ports
theorem key_val : group.KEY = 1952#usize := by unfold group.KEY; rfl
@[step] theorem low_len_spec : group.LOW ⦃ n => n.val = 2496 ⦄ := by
  unfold group.LOW; rw [K_val]; step*
theorem record_loop_spec (v : alloc.vec.Vec Poly) (t : Vec 6 Fq) (hl : v.val.length = 6) (hv : AllRed v.val 6)
    (ht : fqs 6 v.val = modq (low t)) (a : Usize) (ha69 : a.val = 69) (out : alloc.vec.Vec U8) (ho : 4517 ≤ out.val.length) :
    group.record_loop ⟨0#usize, 6#usize⟩ v a out ⦃ y => Written y.val out.val 2021 (bitPack 13 fun i => (4096 - low t i).toNat) ⦄ := by
  let f : ℕ → ℕ := fun i => if h : i < 6 * 256 then (4096 - low t ⟨i, h⟩).toNat else 0
  have range (i) : -4096 < low t i ∧ low t i ≤ 4096 := by simp only [low_form, modpm]; split_ifs <;> omega
  have hf (i) : f i < 2 ^ 13 := by
    simp only [f]; split_ifs with h
    · have := range ⟨i, h⟩; omega
    · norm_num
  unfold group.record_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => Written y.val out.val 2021 (AllLive.Tie.packed 13 k f)) _ _ _ _ (by simp)
    (Refine.Mldsa.Written.nil _ (by omega)) ?_ ?_
  · intro l it it' y hl' e hy
    have hl' : l.val < 6 := by simpa using hl'
    have ly : y.slice.val.length = out.val.length := hy.length
    unfold group.record_loop.body
    simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, key_val]
    refine spec_bind (vec_index v l (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have red : Red a := ha ▸ hv.2 _ hl'
    have val (j : Fin 256) : (Refine.Mldsa.centre1 (Refine.Mldsa.rq a))[j] = low t ⟨256 * l.val + j.val, by omega⟩ := by
      have k := congrFun ht ⟨256 * l.val + j.val, by omega⟩
      simp only [fqs, word_at _ _ _ j.isLt, ← ha, modq] at k
      have := range ⟨256 * l.val + j.val, by omega⟩
      rw [Fin.getElem_fin, Refine.Mldsa.centre1, Vector.getElem_map, Refine.Mldsa.rq, Vector.getElem_ofFn, k]
      exact Fips204.modpm_cast _ (by omega)
    refine spec_bind (Refine.Mldsa.pack_centred_spec a _ _ _ i2 (by simp) (by simp) (by simp) red (fun j => ?_) (by simp; omega))
      fun s hs => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := range ⟨256 * l.val + j.val, by omega⟩
      rw [val]; simp; omega
    · rw [packed_add 13 l.val 1 f fun i _ => hf i]
      refine hy.append (j := i2.val) ?_ (by rw [packed_length]; omega)
      have b13 : Fips204.bitlen (4095 + 4096) = 13 := Refine.Mldsa.bitlen_mask 13
      have e : Fips204.bitPack (Refine.Mldsa.centre1 (Refine.Mldsa.rq a)) 4095 4096 =
          AllLive.Tie.packed 13 1 fun i => f (256 * l.val + i) := by
        rw [Fips204.bitPack_eq _ _ _ fun j => by have := range ⟨256 * l.val + j.val, by omega⟩; rw [val, b13]; omega, b13]
        exact congrArg (bitPack 13) (funext fun j : Fin 256 => by
          rw [val]; simp only [f]; rw [dif_pos (by have := j.isLt; omega)]; rfl)
      exact e ▸ hs
  · intro it it' y e hy
    simp only [group.record_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e : AllLive.Tie.packed 13 6 f = bitPack 13 fun i => (4096 - low t i).toNat :=
      congrArg (bitPack 13) (funext fun i => dif_pos i.isLt)
    exact e ▸ hy
theorem bitPack_len {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := by simp [bitPack]

end Ports
open Ports
variable [rime_wider.Ext] {φ : Fns} (hX : Computes φ)
include hX
theorem record_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) (rho : Array U8 32#usize) (t phi : Slice Poly)
    (salt origin : Array U8 64#usize) (digests : Slice U8) (ht : t.val.length = 6 ∧ AllRed t.val 6)
    (hp : phi.val.length = 11 ∧ AllUnder (2 ^ ρ.grid) phi.val 11) (hd : digests.val.length ≤ 2 ^ 16) :
    group.record x rho t phi salt origin digests ⦃ v => bytes v.val =
      record φ ρ (bytes rho.val) (fqs 6 t.val) (word phi.val) (bytes salt.val) (bytes origin.val) (bytes digests.val) ⦄ := by
  have big := usize_big
  have grid : ρ.grid = 10 ∨ ρ.grid = 0 := (tame h.listed).grid.imp (·.1) (·.1)
  have eg : x.grid.val = ρ.grid := h.sizes.2.2.2.2.2
  unfold group.record
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut, key_val, K_val]
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun a _ => ?_) fun t1 e1 => ?_
  · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 a fun _ _ => rfl)
    exact e
  have et : t1.val = t.val := by rw [e1]; rfl
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (fraction_len_spec h) fun i3 hi3 => ?_
  have g10 : ρ.grid ≤ 10 := by omega
  refine spec_bind (Usize.add_spec (by omega)) fun i4 hi4 => ?_
  step as ⟨out, ho⟩
  have a69 : a.val = 69 := ha
  have lo : out.val.length = 4517 + 352 * ρ.grid := by rw [ho]; simp; omega
  step as ⟨s1, back, hs1, _, hback⟩
  refine spec_bind (name_spec h) fun nm hnm => ?_
  step as ⟨s2, hs2⟩
  have f1 : (back s2).val = nm.val ++ out.val.drop 5 := by
    rw [hback, hs2]; simp [List.setSlice!, lo, show min 5 (4517 + 352 * ρ.grid) = 5 by omega]
  have l1 : (back s2).val.length = out.val.length := by rw [f1]; simp; omega
  refine spec_bind (vec_range_mut _ _ a (by simp; omega) (by omega)) ?_
  rintro ⟨s3, back1⟩ ⟨hs3, hback1⟩
  refine spec_bind (digest_spec h hX) fun dg hdg => ?_
  have l3 : s3.val.length = 64 := by rw [hs3]; simp [l1]; omega
  step as ⟨s5, hs5⟩
  have f2 : (back1 s5).val = nm.val ++ dg.val ++ out.val.drop 69 := by
    rw [hback1 s5 (by rw [hs5]; simp; omega), hs5, f1, a69, show (5#usize).val = 5 from rfl, List.take_left' (by simp),
      List.drop_append]
    simp
  have l2 : (back1 s5).val.length = out.val.length := by rw [f2]; simp; omega
  step as ⟨i5, hi5⟩
  refine spec_bind (vec_range_mut _ a i5 (by omega) (by omega)) ?_
  rintro ⟨s7, back2⟩ ⟨hs7, hback2⟩
  have l7 : s7.val.length = 1952 := by rw [hs7]; simp [l2]; omega
  refine spec_bind (Refine.Mldsa.split_public_spec .MlDsa65 rho t1.slice s7 (by rw [← e1]; exact ht.2) l7.ge) ?_
  rintro ⟨t0, pk⟩ ⟨r0, same, e0, hpk⟩
  have epk : bytes pk.val = bytes rho.val ++ bitPack 10 fun i => (high (fqs 6 t.val) i).val := by
    have k := AllLive.Tie.pkEncode_high (fixed 32 rho.val) 0 (Refine.Mldsa.vq t1.val 6)
    rw [toVec_vq, et, ofFn_fixed 32 rho.val (by simp)] at k
    have k' : (PK.of (fixed 32 rho.val, (0 : Mat)) (fqs 6 t.val)).encode = bytes rho.val ++ bitPack 10 fun i => (high (fqs 6 t.val) i).val := by
      rw [PK.encode_form, PK.of, ofFn_fixed 32 rho.val (by simp)]
    rw [k', ← et] at k
    rw [← et]
    exact (hpk.whole (by rw [l7]; exact (congrArg List.length k).trans (by simp [bitPack_len]))).trans k
  have lpk : pk.val.length = 1952 := hpk.length.trans l7
  have f3 : (back2 pk).val = nm.val ++ dg.val ++ pk.val ++ out.val.drop 2021 := by
    rw [hback2 pk (by omega), f2, a69, List.take_left' (by simp), show i5.val = 2021 by omega, List.drop_append]
    simp
  have l4 : (back2 pk).val.length = out.val.length := by rw [f3]; simp [lpk]; omega
  have et0 : fqs 6 t0.val = modq (low (fqs 6 t.val)) := by
    rw [← et, ← toVec_vq, ← toVec_vq]
    refine (congrArg Fips204.toVec e0).trans (funext fun i => ?_)
    simp only [Fips204.toVec, Fips204.modq, Fips204.toRq, Fin.getElem_fin, Vector.getElem_map, modq]
    rewrite [Fips204.power2Round_fun, low_fun]
    rfl
  refine spec_bind (record_loop_spec ⟨t0⟩ _ (same.1.trans (by rw [← e1]; exact ht.1)) r0 et0 a a69 _ (by omega)) fun o4 h4 => ?_
  have lp : (bitPack 13 fun i => (4096 - low (fqs 6 t.val) i).toNat).length = 2496 := by rw [bitPack_len]
  have l5 : o4.val.length = 4517 + 352 * ρ.grid := by rw [h4.length, l4, lo]
  have f4 : (bytes o4.val).take 4517 = ρ.title ++ ρ.digest φ ++ bytes rho.val ++ bitPack 10 (fun p => (high (fqs 6 t.val) p).val) ++
      bitPack 13 (fun p => (4096 - low (fqs 6 t.val) p).toNat) := by
    rw [h4.1, List.take_left' (by simp [lp, l4, lo]; omega), f3, ← bytes_take, List.take_left' (by simp [lpk]), bytes_append, bytes_append,
      hnm, hdg, epk]
    simp only [List.append_assoc]
  have next : (if x.grid != 0#u32 then do
        let i6 ← a + 1952#usize
        let i7 ← group.LOW
        let i8 ← i6 + i7
        let s11 ← pack.put phi x.grid o4.slice i8
        ok (⟨s11⟩ : alloc.vec.Vec U8)
      else ok o4) ⦃ y => y.val.length = o4.val.length ∧ bytes y.val = (bytes o4.val).take 4517 ++ packed ρ.grid 11 (word phi.val) ⦄ := by
    split
    · rename_i c
      have g10 : ρ.grid = 10 := by rcases grid with g | g; exact g; exfalso; scalar_tac
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      refine spec_bind (put_spec phi x.grid o4.slice i8 (by omega) (by omega) (by rw [eg, hp.1]; exact hp.2)
        (by show _ ≤ o4.val.length; rw [hp.1]; omega)) fun s hs => (spec_ok _).2 ⟨hs.length, ?_⟩
      show bytes s.val = _
      rw [hs.1, eg, hp.1, show i8.val = 4517 by omega, List.drop_of_length_le
        (by rw [packed_eq, packed_length, bytes_length]; show o4.val.length ≤ _; omega), List.append_nil]
      rfl
    · rename_i c
      have g0 : ρ.grid = 0 := by rw [← eg]; scalar_tac
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [List.take_of_length_le (by rw [bytes_length]; omega), show packed ρ.grid 11 (word phi.val) = [] from
        List.eq_nil_of_length_eq_zero (by rw [packed_eq, packed_length, g0]), List.append_nil]
  refine spec_bind next fun o5 ⟨l6, h5⟩ => ?_
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o6 h6 => ?_
  have l8 : o6.val.length = o5.val.length + 64 := by rw [h6]; simp
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun o7 h7 => ?_
  have l9 : o7.val.length = o6.val.length + 64 := by rw [h7]; simp
  refine spec_mono (extend_spec _ _ (by omega)) fun o8 h8 => ?_
  rw [h8, h7, h6, bytes_append, bytes_append, bytes_append, h5, f4, record]
  simp only [Array.val_to_slice]
end Refine.RimeWider
