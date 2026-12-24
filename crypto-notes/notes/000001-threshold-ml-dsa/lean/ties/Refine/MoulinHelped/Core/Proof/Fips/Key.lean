import Refine.MoulinHelped.Core.Proof.Fips.Ball
import Refine.MoulinHelped.Core.Proof.Fips.Pure
import Refine.MoulinHelped.Core.Proof.Fips.Round
import Shared.Games.Signatures.FormatZ
open Common Refine.Moulin Refine.Moulin.Fips Shared.Games.Strong.Format
/-! # The commitment hash, the public key, tr and mu -/
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core

namespace Fips
variable {n : ℕ}
theorem read_bitPack (b : ℕ) (x : Fin n → ℕ) (h : n * b % 8 = 0) (hx : ∀ i, x i < 2 ^ b) (i : Fin n) :
    Nat.ofDigits 256 ((bitPack b x).map Fin.val) / 2 ^ (b * i.val) % 2 ^ b = x i := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := hx i; simp only [pow_zero] at this ⊢; omega
  have one : 1 < 2 ^ b := Nat.one_lt_two_pow hb.ne'
  have small : ∀ a ∈ List.ofFn x, a < 2 ^ b := fun a ha => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha; exact hx j
  have e : ∑ i, x i * 2 ^ (b * i.val) = Nat.ofDigits (2 ^ b) (List.ofFn x) := by
    rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]
    simp only [List.get_ofFn, ← pow_mul]
    exact (Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i => by rw [finCongr_apply, Fin.val_cast]).symm
  have lt := Nat.ofDigits_lt_base_pow_length one small
  rw [List.length_ofFn, ← pow_mul, show b * n = 8 * (n * b / 8) by rw [Nat.mul_comm b]; omega, pow_mul] at lt
  rw [show bitPack b x = bytesOf' _ (n * b / 8) from rfl, ofDigits_bytesOf', e, Nat.mod_eq_of_lt (b := 256 ^ _) lt,
    pow_mul, ofDigits_digit' _ one _ small, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

variable [X : moulin_core.Ext]
theorem hash_spec (p : Slice (Slice U8)) (m : Usize) (hm : m.val ≤ 256) :
    (do let s ← fips.hash p
        let (a, _) ← hash.Stream.bytes m s
        ok a) ⦃ a => Rust.bytes a.val = take m.val (X.H (parts p.val).flatten) ⦄ := by
  unfold fips.hash
  refine spec_bind (shake256_spec p) fun s hs => spec_bind (bytes_spec m hs) ?_
  rintro ⟨a, _⟩ ⟨h, -⟩
  rw [first_take _ _ hm] at h
  exact (spec_ok _).2 h

/-- The commitment hash of mu and w1. -/
theorem ctilde_spec (mu : Array U8 64#usize) {w1 : Slice I64} {v : Vec 6 (ZMod 16)} (h : IntsAre w1.val fun i => (v i).val) :
    fips.ctilde mu w1 ⦃ r => Rust.bytes r.val = take 48 (X.H (Rust.bytes mu.val ++ w1Encode v)) ⦄ := by
  have wide_words_spec {n : ℕ} {w : Slice I64} {v : Fin n → ZMod 16} (h : IntsAre w.val fun i => (v i).val) (c : Usize) :
      fips.ctilde_loop ⟨0#usize, w.len⟩ w (alloc.vec.Vec.with_capacity U64 c) ⦃ r => nats r.val = List.ofFn fun i => (v i).val ⦄ := by
    unfold fips.ctilde_loop
    have hl : w.len.val = n := h.length
    refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => (v i).val) i) _ _ (fun k => do
      let i ← w.index_usize k; Std.lift (IScalar.hcast .U64 i))
      (fun i it it' v e => by simp [fips.ctilde_loop.body, e]) (fun it v e => by simp [fips.ctilde_loop.body, e]) ?_)
      fun r hr => nats_eq (hr.1.trans hl) hr.2
    intro k hk
    rw [hl] at hk
    refine spec_bind (map_read h k hk) fun f ef => (spec_ok _).2 ?_
    have := (v ⟨k, hk⟩).val_lt
    rw [IScalar.hcast_val_eq, wide_lt _ hk, show f.val = _ from ef]
    simp only [UScalarTy.numBits]
    omega
  unfold fips.ctilde
  refine spec_bind (wide_words_spec h _) fun x hx => ?_
  step as ⟨k, hk⟩
  simp only [pack.Vector.integers, Std.lift, bind_tc_ok]
  refine spec_bind (pack_spec k _ _ (by rw [deref_val]; exact hx) hk (by decide) le_rfl (Nat.zero_le _) rfl fun i => (v i).val_lt) fun e he => ?_
  refine spec_mono (hash_spec _ 48#usize (by decide)) fun r hr => ?_
  rw [parts_two, Array.val_to_slice, deref_val, he, show Rust.bytes (alloc.vec.Vec.new U8).val = [] from rfl, List.nil_append] at hr
  rewrite [Common.w1Encode_form]; exact hr

variable {k : fips.PublicKey} {m : fips.Matrix} {rho : Fin 32 → Fin 256} {A : Mat} {T : Vec 6 Fq}
omit X in
/-- The key of A and T. -/
theorem new_spec (hm : MatrixIs m rho A) {t : alloc.vec.Vec U32} (ht : Below q t.val T) :
    fips.PublicKey.new m t ⦃ k => PublicKeyIs k rho A T ⦄ := by
  unfold fips.PublicKey.new
  simp only [pack.Vector.integers, Std.lift, Array.to_slice_mut, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun w hw => ?_
  have ew : w.val = m.rho.val := (congrArg Slice.val hw).symm.trans (Array.val_to_slice _)
  step as ⟨c, hc⟩
  refine spec_bind (high_parts_spec (by rwa [deref_val])) fun x hx => ?_
  refine spec_bind (pack_spec c _ w (by rw [deref_val]; exact hx) hc (by decide) le_rfl (by rw [ew, m.rho.property]; decide) rfl fun i => (high T i).isLt) fun e he => ?_
  rw [ew, ← ofFn_fixed 32 _ m.rho.property, hm.1] at he
  have le : e.val.length = 1952 := by
    rw [← Rust.bytes_length, he, List.length_append, List.length_ofFn, bitPack, List.length_ofFn]; rfl
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ ?_) fun s hs => (spec_ok _).2 ⟨hm, ht, ?_⟩
  · rw [Array.length_to_slice, Slice.length, deref_val, le]; rfl
  · rw [Array.from_slice_val _ _ (by rw [hs, deref_val, le]; rfl), hs, deref_val, he]; exact (Common.PK.encode_form ⟨rho, A, _⟩).symm

/-- tr is H of the key's bytes. -/
theorem tr_spec (h : PublicKeyIs k rho A T) : fips.PublicKey.tr k ⦃ r => Rust.bytes r.val = take 64 (X.H (⟨rho, A, high T⟩ : PK).encode) ⦄ := by
  unfold fips.PublicKey.tr
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hash_spec _ 64#usize (by decide)) fun r hr => ?_
  rwa [parts_one, Array.val_to_slice, h.2.2] at hr
/-- The message representative. -/
theorem mu_spec (h : PublicKeyIs k rho A T) (M : Slice U8) :
    fips.PublicKey.mu k M ⦃ r => Rust.bytes r.val = muOf X.H ⟨rho, A, high T⟩ (Rust.bytes M.val) ⦄ := by
  unfold fips.PublicKey.mu
  refine spec_bind (tr_spec h) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hash_spec _ 64#usize (by decide)) fun r hr => ?_
  rwa [parts_two, Array.val_to_slice, ha] at hr
omit X in
theorem key_clone (k : fips.PublicKey) : fips.PublicKey.Insts.CoreCloneClone.clone k = ok k := by
  obtain ⟨a, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 k.bytes fun _ _ => rfl)
  obtain ⟨v, e', h⟩ := spec_imp_exists (Slice.clone_spec (clone := field.Fq.Insts.CoreCloneClone.clone) (s := k.t.slice) fun _ _ => rfl)
  simp only [fips.PublicKey.Insts.CoreCloneClone.clone, matrix_clone, alloc.vec.CloneVec.clone, e, e', bind_tc_ok, ← h]
end Fips
end Refine.Helped
