import Refine.Mldsa.Proof.Basic
import Refine.Mldsa.Proof.Scalar
import Fips204.Proof.Pack
import Fips204.Proof.Rounding
/-! # Bit packing -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

theorem bitlen_mask (b : ℕ) : bitlen (2 ^ b - 1) = b := by
  have := Nat.one_le_two_pow (n := b)
  refine le_antisymm (Nat.size_le.2 (by omega)) ?_
  rcases b with _ | b
  · exact Nat.zero_le _
  · exact Nat.lt_size.2 (by rw [pow_succ] at this ⊢; omega)
/-- A shift that stays within 40 bits loses none. -/
theorem shift_fits {x b n : ℕ} (hx : x < 2 ^ b) (h : n + b ≤ 40) : x <<< n % U64.size = x <<< n :=
  Nat.mod_eq_of_lt ((Pack.shift_lt hx).trans_le
    ((Nat.pow_le_pow_right (by norm_num) h).trans (by simp [U64.size, U64.numBits])))
theorem Written.length {w v : List U8} {i : ℕ} {x : Bytes} (h : Written w v i x) : w.length = v.length := by
  have := congrArg List.length h.1
  have := h.2
  simp only [bytes_length, List.length_append, List.length_take, List.length_drop] at *
  omega
/-- One more byte after a write. -/
theorem Written.push {w v : List U8} {i : ℕ} {x : Bytes} (h : Written w v i x) (hl : i + x.length < v.length) (c : U8) :
    Written (w.set (i + x.length) c) v i (x ++ [byte c]) := by
  refine ⟨?_, by rw [List.length_append]; exact hl⟩
  have e : ((bytes v).take i ++ x).length = i + x.length := by simp; omega
  rw [show bytes (w.set _ c) = (bytes w).set (i + x.length) (byte c) from List.map_set .., h.1,
    List.set_append_right _ _ e.le, e, Nat.sub_self, List.drop_eq_getElem_cons (by simpa using hl)]
  simp [add_assoc]

/-- The writer of the values v, from place i of y on, has taken m values. -/
def Packed (b : ℕ) (v : ℕ → ℕ) (y : Slice U8) (i m : ℕ) (s : Slice U8 × Usize × U64 × U32) : Prop :=
  ∃ out, Written s.1.val y.val i out ∧ s.2.1.val = i + out.length ∧ Pack.Wrote b v m out s.2.2.1.val s.2.2.2.val
theorem pack_bytes_spec {b i m : ℕ} {v : ℕ → ℕ} {y : Slice U8} (hm : m ≤ 256) (hy : i + 32 * b ≤ y.val.length)
    (z : Slice U8) (k : Usize) (acc : U64) (n : U32) (h : Packed b v y i m (z, k, acc, n)) :
    encode.pack_loop0_loop0 z k acc n ⦃ r => r.2.2.2.val < 8 ∧ Packed b v y i m r ⦄ := by
  unfold encode.pack_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.2.val) (Packed b v y i m) _ _ _ _ h
  rintro ⟨z, k, acc, n⟩ h
  dsimp only
  unfold encode.pack_loop0_loop0.body
  split
  · obtain ⟨out, hw, hk, ht⟩ := h
    dsimp only at hw hk ht
    have c : 8 ≤ n.val := by scalar_tac
    have hc := ht.count
    have hm' := Nat.mul_le_mul_left b hm
    have hl := hw.length
    step as ⟨x, ex⟩
    step as ⟨z1, ez⟩
    step as ⟨k1, ek⟩
    step as ⟨acc1, ea⟩
    step as ⟨n1, en⟩
    refine ⟨⟨out ++ [byte x], ?_, ?_, ?_⟩, by omega⟩ <;> dsimp only
    · rw [ez, Slice.set_val_eq, hk]; exact hw.push (by omega) x
    · rw [List.length_append, ek, hk]; rfl
    · rw [ea, en]; exact ht.send_byte _ c (by rw [byte_val, ex]; exact UScalar.cast_val_eq .U8 acc)
  · exact (spec_ok _).2 ⟨by scalar_tac, h⟩
@[step] theorem pack_spec (w : Poly) (bits : U32) (y : Slice U8) (i : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hw : Under (2 ^ bits.val) w) (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.pack w bits y i ⦃ r => Written r.val y.val i.val (simpleBitPack (ri w) (2 ^ bits.val - 1)) ⦄ := by
  have hr (j : Fin 256) : (ri w)[j].toNat = (w.val[j.val]!).val := by simp [ri]
  rw [simpleBitPack_eq _ _ fun j => by rw [bitlen_mask, hr]; exact hw _ j.isLt, bitlen_mask]
  unfold encode.pack encode.pack_loop0
  refine range_loop _ 256 (fun m s => s.2.2.2.val < 8 ∧ Packed bits.val (fun j => (w.val[j]!).val) y i.val m s) _ _ _ rfl
    (by simp) ⟨by simp, [], ⟨by simp, by simp only [List.length_nil]; omega⟩, rfl, Pack.Wrote.start⟩ ?_ ?_
  · rintro j it it' ⟨z, k, acc, n⟩ hj e ⟨hn, out, a1, a2, a3⟩
    dsimp only at hn a1 a2 a3 ⊢
    unfold encode.pack_loop0.body
    simp only [e, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨acc1, ea⟩
    step as ⟨n1, en⟩
    have e3 : x1.val = (w.val[j.val]!).val := by rw [← ex]; scalar_tac
    rw [e3, shift_fits (hw _ hj) (by omega)] at e2
    have ht := a3.take (hw _ hj)
    rw [← e2, ← en, ← UScalar.val_or, ← ea] at ht
    apply spec_bind (pack_bytes_spec hj hy z k acc1 n1 ⟨out, a1, a2, ht⟩)
    rintro ⟨z1, k1, acc2, n2⟩ h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it ⟨z, k, acc, n⟩ e ⟨hn, out, a1, a2, a3⟩
    dsimp only at hn a1 a2 a3 ⊢
    unfold encode.pack_loop0.body
    simp only [e, bind_tc_ok]
    have hc := a3.count
    rw [show n.val = 0 by omega] at a3
    exact (spec_ok _).2 ⟨z, rfl, Pack.eq_bitPack _ _ (fun j => (hr j).symm) out (by omega) a3.done ▸ a1⟩

/-- The reader of 32 b bytes, from place i of y on, has given m values. -/
def Unpacked (b : ℕ) (y : Slice U8) (i m : ℕ) (s : Usize × U64 × U32) : Prop :=
  i ≤ s.1.val ∧ Pack.Took b (part (bytes y.val) i (32 * b)) m (s.1.val - i) s.2.1.val s.2.2.val
theorem unpack_bytes_spec {i m : ℕ} {y : Slice U8} (bits : U32) (h32 : bits.val ≤ 32) (hm : m < 256) (hy : i + 32 * bits.val ≤ y.val.length)
    (k : Usize) (acc : U64) (n : U32) (hn : n.val < bits.val + 8) (h : Unpacked bits.val y i m (k, acc, n)) :
    encode.unpack_loop0_loop0 y bits k acc n ⦃ r => bits.val ≤ r.2.2.val ∧ r.2.2.val < bits.val + 8 ∧ Unpacked bits.val y i m r ⦄ := by
  unfold encode.unpack_loop0_loop0
  have hx : (part (bytes y.val) i (32 * bits.val)).length = 32 * bits.val := by
    simp only [part, List.length_take, List.length_drop, bytes_length]; omega
  apply loop.spec_decr_nat (fun x => 40 - x.2.2.val) (fun x => x.2.2.val < bits.val + 8 ∧ Unpacked bits.val y i m x) _ _ _ _ ⟨hn, h⟩
  rintro ⟨k, acc, n⟩ ⟨hn, hk, ht⟩
  dsimp only at hk hn ht ⊢
  unfold encode.unpack_loop0_loop0.body
  split
  · have c : n.val < bits.val := by scalar_tac
    have hc := ht.count
    have hm' : bits.val * (m + 1) ≤ bits.val * 256 := Nat.mul_le_mul_left _ hm
    rw [mul_add] at hm'
    have ht' := ht.fill (by omega)
    step as ⟨x, ex⟩
    step as ⟨x1, e1⟩
    step as ⟨x2, e2⟩
    step as ⟨acc1, ea⟩
    step as ⟨k1, ek⟩
    step as ⟨n1, en⟩
    have e0 : ((part (bytes y.val) i (32 * bits.val))[k.val - i]'(by omega)).val = x1.val := by
      rw [show x1.val = x.val by scalar_tac, ex]; simp [part, bytes, show i + (k.val - i) = k.val by omega]
    rw [shift_fits (b := 8) (by scalar_tac) (by omega)] at e2
    rw [e0, ← e2, ← en, ← UScalar.val_or, ← ea, show k.val - i + 1 = k1.val - i by omega] at ht'
    exact ⟨by omega, ⟨by dsimp only; omega, ht'⟩, by omega⟩
  · exact (spec_ok _).2 ⟨by scalar_tac, hn, hk, ht⟩
@[step] theorem unpack_spec (y : Slice U8) (i : Usize) (bits : U32) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.unpack y i bits ⦃ w => Under (2 ^ bits.val) w ∧
      ri w = simpleBitUnpack (part (bytes y.val) i.val (32 * bits.val)) (2 ^ bits.val - 1) ⦄ := by
  unfold encode.unpack encode.unpack_loop0
  step as ⟨o, eo⟩
  rw [shift_fits (b := 1) (by simp) (by omega), Nat.one_shiftLeft] at eo
  have := Nat.one_le_two_pow (n := bits.val)
  step as ⟨mask, em⟩
  refine range_loop _ 256 (fun m (s : Poly × Usize × U64 × U32) => s.2.2.2.val < 8 ∧ Unpacked bits.val y i.val m s.2 ∧
    ∀ j < m, (s.1.val[j]!).val = Pack.number (part (bytes y.val) i.val (32 * bits.val)) / 2 ^ (bits.val * j) % 2 ^ bits.val)
    _ _ _ rfl (by simp) ⟨by simp, ⟨le_rfl, by simpa using Pack.Took.start⟩, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro j it it' ⟨w, k, acc, n⟩ hj e ⟨hn, ht, hw⟩
    dsimp only at hn ht hw ⊢
    unfold encode.unpack_loop0.body
    simp only [e, bind_tc_ok]
    apply spec_bind (unpack_bytes_spec bits h32 hj hy k acc n (by omega) ht)
    rintro ⟨k1, acc1, n1⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4 ⊢
    step as ⟨x, ex⟩
    step as ⟨x1, e1⟩
    step as ⟨w1, ew⟩
    step as ⟨acc2, ea⟩
    step as ⟨n2, en⟩
    refine ⟨_, rfl, by dsimp only; omega, ⟨a3, by dsimp only; rw [ea, en]; exact a4.give a1⟩, fun t ht => ?_⟩
    dsimp only
    rw [ew, set_get _ _ _ _ hj]
    split_ifs with c
    · have p : 2 ^ bits.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h32
      have l := Nat.mod_lt acc1.val (show 0 < 2 ^ bits.val by omega)
      rw [c, ← a4.low a1, e1, UScalar.cast_val_eq, ex, Scalar.and_low (by rw [em, eo])]
      exact Nat.mod_eq_of_lt (l.trans_le p)
    · exact hw t (by omega)
  · rintro it ⟨w, k, acc, n⟩ e ⟨-, -, hw⟩
    dsimp only at hw ⊢
    unfold encode.unpack_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨w, rfl, fun j hj => by rw [hw j hj]; exact Nat.mod_lt _ (by omega), ri_ext fun j hj => ?_⟩
    rw [hw j hj]; exact (bitlen_mask _ ▸ simpleBitUnpack_get _ _ ⟨j, hj⟩).symm

/-- Each word is taken from b, mod q. -/
theorem reflect_spec (b : U32) (w : Poly) (hb : b.val < q) (hw : Red w) :
    encode.reflect b w ⦃ v => ∀ j < 256, (v.val[j]!).val < q ∧ fv v j = b.val - fv w j ⦄ := by
  unfold encode.reflect encode.reflect_loop
  refine spec_mono (fill_loop _ (fun j (x : U32) => x.val < q ∧ (x.val : Fq) = b.val - fv w j) _ _ _ (by simp) (by simp) ?_ ?_)
    fun v h j hj => h.1 j (by simp) hj
  · intro j it it' v _ hj e _ _
    dsimp only
    unfold encode.reflect_loop.body
    simp only [e, bind_tc_ok]
    step with read_spec as ⟨x, ex⟩
    have := ex ▸ hw _ hj
    step as ⟨r, r1, r2⟩
    step as ⟨v1, ev⟩
    exact ⟨r, r1, by rw [r2, ex]; rfl, by rw [ev]⟩
  · intro it it' v e
    dsimp only
    unfold encode.reflect_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem pow_lt_q {b : ℕ} (h : b ≤ 22) : 2 ^ b < q := (Nat.pow_le_pow_right (by norm_num) h).trans_lt (by decide)
@[step] theorem pack_centred_spec (w : Poly) (b bits : U32) (y : Slice U8) (i : Usize) (h1 : 1 ≤ bits.val) (h22 : bits.val ≤ 22)
    (hb : b.val < 2 ^ bits.val) (hw : Red w)
    (hr : ∀ j : Fin 256, (b.val : ℤ) - 2 ^ bits.val < (centre1 (rq w))[j] ∧ (centre1 (rq w))[j] ≤ b.val)
    (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.pack_centred w b bits y i ⦃ r =>
      Written r.val y.val i.val (bitPack (centre1 (rq w)) (2 ^ bits.val - 1 - b.val) b.val) ⦄ := by
  have hq := pow_lt_q h22
  unfold encode.pack_centred
  apply spec_bind (reflect_spec b w (by omega) hw)
  intro v hv
  have key (j : ℕ) (hj : j < 256) : ((v.val[j]!).val : ℤ) = b.val - (centre1 (rq w))[j] := by
    obtain ⟨r1, r2⟩ := hr ⟨j, hj⟩
    obtain ⟨v1, v2⟩ := hv j hj
    have c : (((centre1 (rq w))[j] : ℤ) : Fq) = fv w j := by
      simp only [centre1, rq, Vector.getElem_map, Vector.getElem_ofFn, cast_modpm, fv]
    have d : (((v.val[j]!).val : ℤ) : Fq) = ((b.val - (centre1 (rq w))[j] : ℤ) : Fq) := by push_cast; rw [c]; exact v2
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega)] at d
    have p : ((2 : ℤ) ^ bits.val) < q := by exact_mod_cast hq
    simp only [Fin.getElem_fin] at r1 r2
    rw [d, Int.emod_eq_of_lt (by omega) (by omega)]
  have hu : Under (2 ^ bits.val) v := fun j hj => by
    have := key j hj
    have := (hr ⟨j, hj⟩).1
    simp only [Fin.getElem_fin] at this
    zify; omega
  refine spec_mono (pack_spec v bits y i h1 (by omega) hu hy) fun r h => ?_
  rw [simpleBitPack] at h
  rwa [bitPack, show 2 ^ bits.val - 1 - b.val + b.val = 2 ^ bits.val - 1 by omega, ← List.flatMap_map
    (fun x : ℤ => b.val - x) (fun x => integerToBits x.toNat _), ← Vector.toList_map,
    ← ri_ext (w := (centre1 (rq w)).map _) fun j hj => by rw [key j hj, Vector.getElem_map]]
@[step] theorem unpack_centred_spec (y : Slice U8) (i : Usize) (b bits : U32) (h1 : 1 ≤ bits.val) (h22 : bits.val ≤ 22)
    (hb : b.val < 2 ^ bits.val) (hy : i.val + 32 * bits.val ≤ y.val.length) :
    encode.unpack_centred y i b bits ⦃ w => Red w ∧
      rq w = toRq (bitUnpack (part (bytes y.val) i.val (32 * bits.val)) (2 ^ bits.val - 1 - b.val) b.val) ⦄ := by
  have hq := pow_lt_q h22
  unfold encode.unpack_centred
  apply spec_bind (unpack_spec y i bits h1 (by omega) hy)
  rintro u ⟨u1, u2⟩
  refine spec_mono (reflect_spec b u (by omega) fun j hj => (u1 j hj).trans hq) fun v hv =>
    ⟨fun j hj => (hv j hj).1, rq_ext fun j => ?_⟩
  have e := (ri_getElem u j j.isLt).symm.trans (congrArg (·[j.val]) u2)
  show _ = (toRq _)[j.val]
  rw [(hv j j.isLt).2, toRq, Vector.getElem_map, bitUnpack, show 2 ^ bits.val - 1 - b.val + b.val = 2 ^ bits.val - 1 by omega]
  simp only [simpleBitUnpack, Vector.getElem_ofFn] at e ⊢
  rw [← e]; push_cast; rfl

end Refine.Mldsa
