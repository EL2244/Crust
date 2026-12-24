import Refine.Pingo.Proof.Wire.Bits
/-! # Values of one width -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open wire

theorem cast8_64 (x : U64) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by rw [byte_val, UScalar.cast_val_eq]; rfl)
theorem nats_get {ty} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [nats]
theorem replicate_get (n b i : ℕ) (h : i < n) : (List.replicate n b)[i]! = b := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp
theorem bytes_get (l : List U8) (i : ℕ) (h : i < l.length) : ((bytes l)[i]'(by simpa using h)).val = l[i].val := by simp [bytes]
theorem shl_lt {a n k m : ℕ} (ha : a < 2 ^ k) (h : n + k ≤ m) : (a <<< n) % 2 ^ m = a * 2 ^ n := by
  rw [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt ((show a * 2 ^ n < 2 ^ (n + k) by rw [pow_add]; nlinarith [Nat.two_pow_pos n]).trans_le
    (Nat.pow_le_pow_right (by norm_num) h))

private theorem flush (hw : Words64) {o V B} (hB : 8 * List.length o + B < 2 ^ 66) (out : alloc.vec.Vec U8) (acc : U64) (n : U32)
    (h : Wrote o (bytes out.val) acc.val n.val V B) :
    pack_loop0_loop0 out acc n ⦃ out' acc' n' => Wrote o (bytes out'.val) acc'.val n'.val V B ∧ n'.val < 8 ⦄ := by
  unfold pack_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => Wrote o (bytes x.1.val) x.2.1.val x.2.2.val V B) _ _ _ ?_ h
  rintro ⟨out, acc, n⟩ h
  dsimp only at h
  simp only [pack_loop0_loop0.body]
  split
  · rename_i c
    have c : 8 ≤ n.val := by scalar_tac
    have l := h.length
    rw [bytes_length] at l
    simp only [lift, bind_tc_ok]
    have := hw.max
    step as ⟨out1, h1⟩
    step as ⟨acc1, h2⟩
    step as ⟨n1, h3⟩
    refine ⟨?_, by omega⟩
    rw [h1, bytes_append, h2, h3, Nat.shiftRight_eq_div_pow]
    simpa [cast8_64] using h.push c
  · rename_i c
    exact (spec_ok _).2 ⟨h, by scalar_tac⟩

theorem pack_spec (hw : Words64) (w : U32) (h2 : w.val ≤ 32) (x : Slice U32) (out : alloc.vec.Vec U8) (hx : ∀ v ∈ x.val, v.val < 2 ^ w.val)
    (hl : out.length + 4 * x.length < 2 ^ 62) :
    pack x w out ⦃ r => bytes r.val = bytes out.val ++ putBits (.replicate x.length w.val) (nats x.val) ⦄ := by
  set W := List.replicate x.length w.val with hW
  have room (k) (hk : k ≤ x.length) : 8 * (bytes out.val).length + off W k < 2 ^ 66 := by
    rw [bytes_length, hW, off_replicate _ _ _ hk]
    have : k * w.val ≤ x.length * 32 := Nat.mul_le_mul hk h2
    have : out.length = out.val.length := rfl
    omega
  unfold pack
  refine spec_bind (Pₘ := fun r => Wrote (bytes out.val) (bytes r.1.val) r.2.1.val r.2.2.val (upTo W (nats x.val) x.length) (off W x.length) ∧
    r.2.2.val < 8) ?_ ?_
  · unfold pack_loop0
    refine index_loop _ (fun k r => Wrote (bytes out.val) (bytes r.1.val) r.2.1.val r.2.2.val (upTo W (nats x.val) k) (off W k) ∧
      r.2.2.val < 8) _ _ _ _ (by simp) ⟨Wrote.start _, by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, acc, n⟩ hi e ⟨h, hn⟩
      have hi : i.val < x.val.length := by simpa using hi
      dsimp only at h hn
      simp only [pack_loop0.body, e, lift, bind_tc_ok]
      step as ⟨v, hv⟩
      have bv : v.val < 2 ^ w.val := hv ▸ hx _ (List.getElem_mem hi)
      step as ⟨s, hs⟩
      rw [U32.cast_U64_val_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], shl_lt bv (by omega)] at hs
      step as ⟨n1, hn1⟩
      have h' := h.add bv
      rw [← Scalar.or_high h.lt hs, ← hn1] at h'
      have e1 : upTo W (nats x.val) i.val + v.val * 2 ^ off W i.val = upTo W (nats x.val) (i.val + 1) := by
        rw [upTo_succ, nats_get _ _ hi, hv]
      have e2 : off W i.val + w.val = off W (i.val + 1) := by
        rw [off_succ _ _ (by simpa [hW] using hi), hW, replicate_get _ _ _ hi]
      rw [e1, e2] at h'
      step with flush hw (room _ hi) o _ n1 h' as ⟨o', acc', n', k1, k2⟩
      exact ⟨_, rfl, k1, k2⟩
    · rintro it it' ⟨o, acc, n⟩ e h
      simpa [pack_loop0.body, e] using h
  · rintro ⟨o, acc, n⟩ ⟨h, hn⟩
    dsimp only at h hn ⊢
    have e : off W x.length = W.sum := by rw [← off_all, hW, List.length_replicate]
    have e' : W.length = x.length := by simp [hW]
    rw [putBits_eq, ← e, e']
    show (if n > 0#u32 then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i c
      have l := h.length
      have := room _ le_rfl
      have := hw.max
      rw [bytes_length o.val] at l
      simp only [lift, bind_tc_ok]
      step as ⟨r, hr⟩
      rw [hr, bytes_append, ← h.last (by scalar_tac) hn]
      simp [cast8_64]
    · rename_i c
      rw [show n.val = 0 by scalar_tac] at h
      exact (spec_ok _).2 h.whole

private theorem fill (b : Slice U8) (w : U32) (h2 : w.val ≤ 32) {B} (hB : B + w.val ≤ 8 * b.length) (acc : U64) (n : U32) (p : Usize)
    (h : Taken (bytes b.val) acc.val n.val p.val B) (hn : n.val < w.val + 8) :
    unpack_loop0_loop0 b w acc n p ⦃ acc' n' p' => Taken (bytes b.val) acc'.val n'.val p'.val B ∧ w.val ≤ n'.val ∧ n'.val < w.val + 8 ⦄ := by
  unfold unpack_loop0_loop0
  refine loop.spec_decr_nat (fun x => w.val + 8 - x.2.1.val)
    (fun x => Taken (bytes b.val) x.1.val x.2.1.val x.2.2.val B ∧ x.2.1.val < w.val + 8) _ _ _ ?_ ⟨h, hn⟩
  rintro ⟨acc, n, p⟩ ⟨h, hn⟩
  dsimp only at h hn
  simp only [unpack_loop0_loop0.body]
  split
  · rename_i c
    have c : n.val < w.val := by scalar_tac
    have hp : p.val < b.val.length := by have := h.1; have : b.length = b.val.length := rfl; omega
    have big : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [U8.cast_U64_val_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], shl_lt (k := 8) v.hBounds (by omega)] at hs
    step as ⟨p1, hp1⟩
    step as ⟨n1, hn1⟩
    have h' := h.fill (by simpa using hp)
    rw [bytes_get _ _ hp, ← hv, ← Scalar.or_high h.lt hs] at h'
    exact ⟨by rw [hp1, hn1]; exact h', by omega, by omega⟩
  · rename_i c
    exact (spec_ok _).2 ⟨h, by scalar_tac, hn⟩

theorem unpack_spec (hw : Words64) (w : U32) (h2 : w.val ≤ 32) (b : Slice U8) (n : Usize) (hn : n.val < 2 ^ 56) :
    unpack b w n ⦃ r => Res (fun a y => nats a.val = y) r (formed (getBits (.replicate n.val w.val) (bytes b.val))) ⦄ := by
  set W := List.replicate n.val w.val with hW
  have sum : W.sum = n.val * w.val := by simp [hW]
  have len : W.length = n.val := by simp [hW]
  have := hw.max
  have : n.val * w.val ≤ n.val * 32 := Nat.mul_le_mul_left _ h2
  unfold unpack
  simp only [lift, bind_tc_ok]
  have cw : (UScalar.cast .Usize w).val = w.val := U32.cast_Usize_val_eq w
  step as ⟨t, ht⟩
  step as ⟨l, hl⟩
  rw [ht, cw] at hl
  split
  · rename_i c
    rw [spec_ok, getBits, if_neg (fun k => by have := k.1; rw [bytes_length, sum] at this; scalar_tac)]
    rfl
  · rename_i c
    have c : (bytes b.val).length = (W.sum + 7) / 8 := by rw [bytes_length, sum]; scalar_tac
    let val (i : ℕ) := number (bytes b.val) / 2 ^ off W i % 2 ^ W[i]!
    refine spec_bind (Pₘ := fun r => nats r.1.val = (List.range n.val).map val ∧ (r.2.val = 0 ↔ number (bytes b.val) < 2 ^ W.sum)) ?_ ?_
    · unfold unpack_loop0
      refine index_loop _ (fun k r => nats r.1.val = (List.range k).map val ∧ Taken (bytes b.val) r.2.1.val r.2.2.1.val r.2.2.2.val (off W k) ∧
        r.2.2.1.val < 8) _ _ _ _ (by simp) ⟨rfl, Taken.start _, by simp⟩ ?_ ?_
      · rintro i it it' ⟨o, acc, m, p⟩ hi e ⟨ho, h, hm⟩
        dsimp only at ho h hm
        simp only [unpack_loop0.body, e, lift, bind_tc_ok]
        have e2 : off W (i.val + 1) = off W i.val + w.val := by rw [off_succ _ _ (by omega), hW, replicate_get _ _ _ hi]
        have le := off_le W (k := i.val + 1) (by omega)
        step with fill b w h2 (by rw [bytes_length] at c; scalar_tac) acc m p h (by omega) as ⟨acc1, m1, p1, k1, k2, k3⟩
        step as ⟨s, hs⟩
        rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], shl_lt (k := 1) (by simp) (by omega)] at hs
        have pos := Nat.two_pow_pos w.val
        have lo : o.val.length = i.val := by simpa using congrArg List.length ho
        step as ⟨s1, hs1⟩
        step as ⟨o1, ho1⟩
        step as ⟨acc2, ha2⟩
        step as ⟨m2, hm2⟩
        obtain ⟨t1, t2⟩ := k1.take k2
        refine ⟨_, rfl, ?_, by rw [e2, ha2, hm2, Nat.shiftRight_eq_div_pow]; exact t2, show m2.val < 8 by omega⟩
        have v : (UScalar.cast .U32 (acc1 &&& s1)).val = val i.val := by
          rw [UScalar.cast_val_eq, Scalar.and_low (k := w.val) (by simpa using by omega), t1]
          show _ = _ / _ % 2 ^ W[i.val]!
          rw [hW, replicate_get _ _ _ hi]
          exact Nat.mod_eq_of_lt ((Nat.mod_lt _ pos).trans_le (Nat.pow_le_pow_right (by norm_num) h2))
        rw [ho1, nats_append, ho, List.range_succ, List.map_append]
        simp [nats, v]
      · rintro it it' ⟨o, acc, m, p⟩ e ⟨ho, h, hm⟩
        simp only [unpack_loop0.body, e, bind_tc_ok]
        rw [← len, off_all] at h
        exact ⟨_, rfl, ho, h.last hm c⟩
    · rintro ⟨o, acc⟩ ⟨ho, ha⟩
      dsimp only at ho ha
      show (if acc = 0#u64 then _ else _ : Result _) ⦃ _ ⦄
      split
      · rename_i z
        rw [spec_ok, getBits, if_pos ⟨c, ha.1 (by scalar_tac)⟩, len]
        exact ho
      · rename_i z
        rw [spec_ok, getBits, if_neg fun k => z (by have := ha.2 k.2; scalar_tac)]
        rfl

end Refine.Pingo
