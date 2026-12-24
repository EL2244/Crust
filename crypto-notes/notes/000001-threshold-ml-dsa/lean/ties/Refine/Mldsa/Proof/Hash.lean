import Refine.Mldsa.Proof.Keccak
import Refine.Mldsa.Proof.EncodeBase
/-! # tr, mu and the commitment hash -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

@[step] theorem tr_spec (pk : Slice U8) : hash.tr pk ⦃ r => bytes r.val = real.h (bytes pk.val) 64 ⦄ := by
  unfold hash.tr
  step*
  rw [r_post, read_h, List.nil_append]
@[step] theorem mu_internal_spec (tr : Array U8 64#usize) (M : Slice U8) :
    hash.mu_internal tr M ⦃ r => bytes r.val = real.h (bytes tr.val ++ bytes M.val) 64 ⦄ := by
  unfold hash.mu_internal
  step*
  rw [r_post, read_h, s_post, List.nil_append, to_slice_val]
@[step] theorem mu_spec (tr : Array U8 64#usize) (ctx M : Slice U8) :
    hash.mu tr ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ mu ∈ r, bytes mu.val = real.h (bytes tr.val ++
      (integerToBytes 0 1 ++ integerToBytes ctx.val.length 1 ++ bytes ctx.val ++ bytes M.val)) 64 ⦄ := by
  unfold hash.mu
  step*
  have hl : ctx.val.length ≤ 255 := by scalar_tac
  have : byte i2 = .ofNat 256 ctx.val.length := Fin.ext (by simp only [byte_val, Fin.val_ofNat]; scalar_tac)
  refine ⟨by simpa using hl, fun _ h => ?_⟩
  rw [← Option.some.inj h, a_post, read_h, s_post, s1_post]
  simp only [to_slice_val, Array.make, Array.from_val, bytes_cons, bytes_nil, this, integerToBytes_one, List.nil_append, List.append_assoc]
  rfl
@[step] theorem mu_hashed_spec (tr : Array U8 64#usize) (ctx : Slice U8) (oid : Array U8 11#usize) (M : Slice U8) :
    hash.mu_hashed tr ctx oid M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ mu ∈ r, bytes mu.val = real.h (bytes tr.val ++
      (integerToBytes 1 1 ++ integerToBytes ctx.val.length 1 ++ bytes ctx.val ++ bytes oid.val ++ bytes M.val)) 64 ⦄ := by
  unfold hash.mu_hashed
  step*
  have hl : ctx.val.length ≤ 255 := by scalar_tac
  have : byte i2 = .ofNat 256 ctx.val.length := Fin.ext (by simp only [byte_val, Fin.val_ofNat]; scalar_tac)
  refine ⟨by simpa using hl, fun _ h => ?_⟩
  rw [← Option.some.inj h, a_post, read_h, s_post, s1_post, s2_post]
  simp only [to_slice_val, Array.make, Array.from_val, bytes_cons, bytes_nil, this, integerToBytes_one, List.nil_append, List.append_assoc]
  rfl
theorem commitment_loop (set : params.Set) (p : params.Params) (hp : ParamsIs p (par set)) (w1 : Slice Poly)
    (hw : AllUnder ((q - 1) / (2 * (par set).gamma2)) w1.val (par set).k) (x : keccak.Xof) (row : Array U8 192#usize)
    (M : Bytes) (hx : Took x 136 24 0x1F M) :
    hash.commitment_hash_loop ⟨0#usize, p.k⟩ w1 p.w_bits x row ⦃ y =>
      Took y 136 24 0x1F (M ++ w1Encode (par set) (vi w1.val _)) ⦄ := by
  unfold hash.commitment_hash_loop
  have bits : 1 ≤ p.w_bits.val ∧ p.w_bits.val ≤ 6 ∧ (q - 1) / (2 * (par set).gamma2) ≤ 2 ^ p.w_bits.val := by
    rw [hp.w_bits]; cases set <;> decide
  refine index_loop _ (fun n (s : keccak.Xof × Array U8 192#usize) => Took s.1 136 24 0x1F (M ++
    ((vi w1.val (par set).k).toList.take n).flatMap (simpleBitPack · ((q - 1) / (2 * (par set).gamma2) - 1)))) _ _ _ _
    (by simp) (by simpa using hx) ?_ ?_
  · rintro r it it' ⟨y, row⟩ hr e ih
    have hr : r.val < (par set).k := hp.k ▸ hr
    have := hw.1
    have under := hw.2 r hr
    simp only [hash.commitment_hash_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [getElem!_pos _ _ (by omega), ← ha] at under
    step as ⟨s, back, hs, hb⟩
    step as ⟨s1, hs1⟩
    · exact fun j hj => (under j hj).trans_le bits.2.2
    have len := hs1.length
    step*
    refine ⟨_, rfl, ?_⟩
    have e : bytes s2.val = simpleBitPack (ri a) (2 ^ p.w_bits.val - 1) := by
      rw [← hs1.take, simpleBitPack_length, bitlen_mask, s2_post, hb, to_slice_val, Array.from_slice_val _ _ (by scalar_tac)]
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      congr 2; scalar_tac
    rw [e, hp.w_bits, simpleBitPack_mask, List.append_assoc] at xof1_post
    rwa [take_succ_flatMap _ _ _ hr, vi, Vector.getElem_ofFn, getElem!_pos _ _ (by omega), ← ha, ← vi]
  · rintro it it' ⟨y, row⟩ e ih
    simp only [hash.commitment_hash_loop.body, e, bind_tc_ok]
    rw [hp.k, List.take_of_length_le (by simp)] at ih
    exact ⟨_, rfl, w1Encode_form .. ▸ ih⟩
@[step] theorem commitment_hash_spec (set : params.Set) (mu : Array U8 64#usize) (w1 : Slice Poly)
    (hw : AllUnder ((q - 1) / (2 * (par set).gamma2)) w1.val (par set).k) :
    hash.commitment_hash set mu w1 ⦃ r => bytes r.val =
      real.h (bytes mu.val ++ w1Encode (par set) (vi w1.val _)) ((par set).lambda / 4) ++
        List.replicate (64 - (par set).lambda / 4) 0 ⦄ := by
  unfold hash.commitment_hash
  step as ⟨p, hp⟩
  step as ⟨x, hx⟩
  step as ⟨s, hs⟩
  step as ⟨xof, hxof⟩
  refine spec_bind (commitment_loop set p hp w1 hw xof _ _ hxof) fun xof1 h1 => ?_
  have := hp.hash
  have : (par set).lambda / 4 ≤ 64 := by cases set <;> decide
  step as ⟨stream, h2⟩
  step as ⟨s1, back, v1, l1, hb⟩
  step as ⟨_, s2, l2, e, _⟩
  have l : s1.val.length = (par set).lambda / 4 := by scalar_tac
  rw [l, read_h, hs, List.nil_append, to_slice_val] at e
  rw [hb, ← e, List.setSlice!, Array.repeat_val]
  simp only [List.length_replicate, List.take_zero, List.nil_append, Nat.zero_add, Nat.sub_zero, List.drop_replicate,
    l2, l, bytes_append]
  rw [Nat.min_eq_left (by scalar_tac), List.take_of_length_le (by omega), bytes, bytes, List.map_replicate]
  rfl

end Refine.Mldsa
