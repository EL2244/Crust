import Refine.Pingo.Proof.Wire.Pack
/-! # Masked values -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open wire

theorem cast8_128 (x : U128) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by rw [byte_val, UScalar.cast_val_eq]; rfl)
theorem ints_get {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l)[i]! = l[i].val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [ints]
@[simp] theorem widths_length (m : List U8) (e : U32) : (widths m e).length = m.length := by simp [widths]
theorem widths_get (m : List U8) (e : U32) (i : ℕ) (h : i < m.length) : (widths m e)[i]! = m[i].val + e.val := by
  rw [getElem!_pos _ _ (by simpa using h)]; simp [widths, nats]
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
/-- The widths lie from 1 to 120 bits. -/
abbrev Narrow (m : List U8) (e : U32) : Prop := ∀ n ∈ widths m e, 1 ≤ n ∧ n ≤ 120
theorem Narrow.get {m e} (h : Narrow m e) (i : ℕ) (hi : i < m.length) : 1 ≤ m[i].val + e.val ∧ m[i].val + e.val ≤ 120 := by
  rw [← widths_get m e i hi, getElem!_pos _ _ (by simpa using hi)]; exact h _ (List.getElem_mem _)
theorem Narrow.off {m e} (h : Narrow m e) (k : ℕ) (hk : k ≤ m.length) : off (widths m e) k ≤ 120 * k := by
  induction k with
  | zero => simp [Pingo.off]
  | succ k ih =>
    rw [off_succ _ _ (by simpa using hk), widths_get _ _ _ hk]
    have := ih (by omega); have := h.get k hk; omega

@[step] theorem masked_len_spec (hw : Words64) (m : Slice U8) (e : U32) (hm : m.length < 2 ^ 32) (h : Narrow m.val e) :
    masked_len m e ⦃ r => r.val = ((widths m.val e).sum + 7) / 8 ⦄ := by
  unfold masked_len
  have := hw.max
  have L : masked_len_loop ⟨0#usize, m.len⟩ m e 0#usize ⦃ r => r.val = off (widths m.val e) m.length ⦄ := by
    unfold masked_len_loop
    refine index_loop _ (fun k r => r.val = off (widths m.val e) k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' r hi e' hr
      have hi : i.val < m.val.length := by simpa using hi
      simp only [masked_len_loop.body, e', lift, bind_tc_ok]
      have := h.get _ hi
      have := h.off i.val hi.le
      have : m.length = m.val.length := rfl
      step as ⟨s, hs⟩
      have c : (UScalar.cast .U32 s).val = m.val[i.val].val := by rw [U8.cast_U32_val_eq, hs]
      step as ⟨b, hb⟩
      have c' : (UScalar.cast .Usize b).val = b.val := U32.cast_Usize_val_eq b
      step as ⟨r1, h1⟩
      exact ⟨_, rfl, by rw [off_succ _ _ (by simpa using hi), widths_get _ _ _ hi]; omega⟩
    · intro it it' r e' hr
      simpa [masked_len_loop.body, e'] using hr
  step with L as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, show m.length = (widths m.val e).length by simp, off_all]
  rfl

/-- A value moved up by half its range, as an unsigned word. -/
theorem lifted (v s : I128) {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 120) (hs : s.val = 2 ^ (b - 1)) :
    let u := (IScalar.hcast .U128 (core.num.I128.wrapping_add v s)).val
    (u < 2 ^ b ↔ Relation.Fits b v.val) ∧ (Relation.Fits b v.val → u = (v.val + 2 ^ (b - 1)).toNat) := by
  intro u
  have e : (u : ℤ) = (v.val + 2 ^ (b - 1)) % 2 ^ 128 := by
    have : (u : ℤ) = (core.num.I128.wrapping_add v s).val % 2 ^ 128 := by
      simp only [u, IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    rw [this, core.num.I128.wrapping_add_val_eq, hs]
    exact Int.bmod_emod (m := 2 ^ 128)
  have bv : -2 ^ 127 ≤ v.val ∧ v.val < 2 ^ 127 := v.hBounds
  have t := two_half h1
  have p : (0 : ℤ) < 2 ^ (b - 1) := by positivity
  have q : (2 : ℤ) ^ (b - 1) ≤ 2 ^ 119 := pow_le_pow_right₀ (by norm_num) (by omega)
  have c : u < 2 ^ b ↔ (u : ℤ) < 2 ^ b := by norm_cast
  rw [c, t]
  unfold Relation.Fits
  generalize (2 : ℤ) ^ (b - 1) = H at *
  omega
theorem half_spec (k : U32) (h : k.val ≤ 120) : (1#i128 <<< k : Result I128) ⦃ s => s.val = 2 ^ k.val ⦄ := by
  step as ⟨s, hs⟩
  have q : (2 : ℤ) ^ k.val ≤ 2 ^ 120 := pow_le_pow_right₀ (by norm_num) h
  have p : (0 : ℤ) < 2 ^ k.val := by positivity
  rw [hs, Int.shiftLeft_eq, one_mul]
  exact Int.bmod_eq_of_le (by simp [I128.size, I128.numBits]; omega) (by simp [I128.size, I128.numBits]; omega)

theorem masked_fit_spec (v : Slice I128) (m : Slice U8) (e : U32) (h : Narrow m.val e) (hv : m.length ≤ v.length) :
    masked_fit v m e ⦃ r => (r = true ↔ ∀ i < m.length, Relation.Fits (widths m.val e)[i]! (ints v.val)[i]!) ⦄ := by
  unfold masked_fit
  have L : masked_fit_loop ⟨0#usize, m.len⟩ v m e 0#u128 ⦃ r =>
      (r.val = 0 ↔ ∀ i < m.length, Relation.Fits (widths m.val e)[i]! (ints v.val)[i]!) ⦄ := by
    unfold masked_fit_loop
    refine index_loop _ (fun k r => r.val = 0 ↔ ∀ i < k, Relation.Fits (widths m.val e)[i]! (ints v.val)[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e' hr
      have hi : i.val < m.val.length := by simpa using hi
      have hi' : i.val < v.val.length := hi.trans_le hv
      simp only [masked_fit_loop.body, e', lift, bind_tc_ok]
      have := h.get _ hi
      step as ⟨s, hs⟩
      have c : (UScalar.cast .U32 s).val = m.val[i.val].val := by rw [U8.cast_U32_val_eq, hs]
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      step as ⟨k, hk⟩
      step with half_spec k (by omega) as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have l := (lifted x y (b := b.val) (by omega) (by omega) (by rw [hy, hk])).1
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hr, hz, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity), l,
        Nat.forall_lt_succ_right, widths_get _ _ _ hi, ints_get _ _ hi', ← hx, ← c, ← hb]
    · intro it it' r e' hr
      simpa [masked_fit_loop.body, e'] using hr
  step with L as ⟨r, hr⟩
  rw [← hr]
  simp [UScalar.eq_equiv]

private theorem flush (hw : Words64) {o V B} (hB : 8 * List.length o + B < 2 ^ 66) (out : alloc.vec.Vec U8) (acc : U128) (n : U32)
    (h : Wrote o (bytes out.val) acc.val n.val V B) :
    pack_masked_loop0_loop0 out acc n ⦃ out' acc' n' => Wrote o (bytes out'.val) acc'.val n'.val V B ∧ n'.val < 8 ⦄ := by
  unfold pack_masked_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => Wrote o (bytes x.1.val) x.2.1.val x.2.2.val V B) _ _ _ ?_ h
  rintro ⟨out, acc, n⟩ h
  dsimp only at h
  simp only [pack_masked_loop0_loop0.body]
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
    simpa [cast8_128] using h.push c
  · rename_i c
    exact (spec_ok _).2 ⟨h, by scalar_tac⟩

theorem pack_masked_spec (hw : Words64) (v : Slice I128) (m : Slice U8) (e : U32) (out : alloc.vec.Vec U8) (hm : m.length < 2 ^ 32)
    (h : Narrow m.val e) (hv : v.length = m.length) (fit : ∀ i < m.length, Relation.Fits (widths m.val e)[i]! (ints v.val)[i]!)
    (hl : out.length < 2 ^ 62) :
    pack_masked v m e out ⦃ r => bytes r.val = bytes out.val ++ putSigned (widths m.val e) (ints v.val) ⦄ := by
  set W := widths m.val e with hW
  set X := List.zipWith (fun n (x : ℤ) => (x + 2 ^ (n - 1)).toNat) W (ints v.val) with hX
  have room (k) (hk : k ≤ m.length) : 8 * (bytes out.val).length + off W k < 2 ^ 66 := by
    have := h.off k hk
    have : out.length = out.val.length := rfl
    rw [bytes_length, hW]; omega
  unfold pack_masked
  have L : pack_masked_loop0 ⟨0#usize, m.len⟩ v m e out 0#u128 0#u32 ⦃ o acc n =>
      Wrote (bytes out.val) (bytes o.val) acc.val n.val (upTo W X m.length) (off W m.length) ∧ n.val < 8 ⦄ := by
    unfold pack_masked_loop0
    refine index_loop _ (fun k r => Wrote (bytes out.val) (bytes r.1.val) r.2.1.val r.2.2.val (upTo W X k) (off W k) ∧
      r.2.2.val < 8) _ _ _ _ (by simp) ⟨Wrote.start _, by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, acc, n⟩ hi e' ⟨k, hn⟩
      have hi : i.val < m.val.length := by simpa using hi
      have hi' : i.val < v.val.length := hi.trans_le hv.ge
      dsimp only at k hn
      simp only [pack_masked_loop0.body, e', lift, bind_tc_ok]
      have := h.get _ hi
      step as ⟨s, hs⟩
      have c : (UScalar.cast .U32 s).val = m.val[i.val].val := by rw [U8.cast_U32_val_eq, hs]
      step as ⟨b, hb⟩
      have wb : W[i.val]! = b.val := by rw [hW, widths_get _ _ _ hi, hb, c]
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step with half_spec j (by omega) as ⟨y, hy⟩
      have f := fit _ hi
      rw [wb, ints_get _ _ hi', ← hx] at f
      obtain ⟨l1, l2⟩ := lifted x y (b := b.val) (by omega) (by omega) (by rw [hy, hj])
      step as ⟨z, hz⟩
      rw [size128, shl_lt (l1.2 f) (by omega)] at hz
      step as ⟨n1, hn1⟩
      have k' := k.add (l1.2 f)
      rw [← Scalar.or_high k.lt hz, ← hn1, ← wb, ← off_succ _ _ (by simpa [hW] using hi), l2 f] at k'
      have e1 : upTo W X (i.val + 1) = upTo W X i.val + (x.val + 2 ^ (b.val - 1)).toNat * 2 ^ off W i.val := by
        rw [upTo_succ, hX, zip_get _ _ _ _ (by simpa [hW] using hi) (by simpa using hi'), wb, ints_get _ _ hi', ← hx]
      rw [← e1] at k'
      step with flush hw (room _ hi) o _ n1 k' as ⟨o', acc', n', k1, k2⟩
      exact ⟨_, rfl, k1, k2⟩
    · rintro it it' ⟨o, acc, n⟩ e' k
      simpa [pack_masked_loop0.body, e'] using k
  step with L as ⟨o, acc, n, k, hn⟩
  have e1 : W.length = m.length := by simp [hW]
  rw [putSigned, putBits_eq, ← off_all, e1]
  split
  · rename_i c
    have l := k.length
    have := room _ le_rfl
    have := hw.max
    rw [bytes_length o.val] at l
    simp only [lift, bind_tc_ok]
    step as ⟨r, hr⟩
    rw [hr, bytes_append, ← k.last (by scalar_tac) hn]
    simp [cast8_128]
  · rename_i c
    rw [show n.val = 0 by scalar_tac] at k
    exact (spec_ok _).2 k.whole

private theorem fill (b : Slice U8) (w : U32) (h2 : w.val ≤ 120) {B} (hB : B + w.val ≤ 8 * b.length) (acc : U128) (n : U32) (p : Usize)
    (h : Taken (bytes b.val) acc.val n.val p.val B) (hn : n.val < w.val + 8) :
    unpack_masked_loop0_loop0 b acc n p w ⦃ acc' n' p' =>
      Taken (bytes b.val) acc'.val n'.val p'.val B ∧ w.val ≤ n'.val ∧ n'.val < w.val + 8 ⦄ := by
  unfold unpack_masked_loop0_loop0
  refine loop.spec_decr_nat (fun x => w.val + 8 - x.2.1.val)
    (fun x => Taken (bytes b.val) x.1.val x.2.1.val x.2.2.val B ∧ x.2.1.val < w.val + 8) _ _ _ ?_ ⟨h, hn⟩
  rintro ⟨acc, n, p⟩ ⟨h, hn⟩
  dsimp only at h hn
  simp only [unpack_masked_loop0_loop0.body]
  split
  · rename_i c
    have c : n.val < w.val := by scalar_tac
    have hp : p.val < b.val.length := by have := h.1; have : b.length = b.val.length := rfl; omega
    have big : b.val.length ≤ Usize.max := by scalar_tac
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨s, hs⟩
    rw [U8.cast_U128_val_eq, size128, shl_lt (k := 8) v.hBounds (by omega)] at hs
    step as ⟨p1, hp1⟩
    step as ⟨n1, hn1⟩
    have h' := h.fill (by simpa using hp)
    rw [bytes_get _ _ hp, ← hv, ← Scalar.or_high h.lt hs] at h'
    exact ⟨by rw [hp1, hn1]; exact h', by omega, by omega⟩
  · rename_i c
    exact (spec_ok _).2 ⟨h, by scalar_tac, hn⟩

theorem unpack_masked_spec (hw : Words64) (b m : Slice U8) (e : U32) (hm : m.length < 2 ^ 32) (h : Narrow m.val e) :
    unpack_masked b m e ⦃ r => Res (fun a y => ints a.val = y) r (formed (getSigned (widths m.val e) (bytes b.val))) ⦄ := by
  set W := widths m.val e with hW
  have len : W.length = m.val.length := by simp [hW]
  have := hw.max
  unfold unpack_masked
  step with masked_len_spec hw m e hm h as ⟨l, hl⟩
  rw [← hW] at hl
  split
  · rename_i c
    rw [spec_ok, getSigned, getBits, if_neg (fun k => by have := k.1; rw [bytes_length] at this; scalar_tac)]
    rfl
  · rename_i c
    have c : (bytes b.val).length = (W.sum + 7) / 8 := by rw [bytes_length]; scalar_tac
    let val (i : ℕ) : ℤ := (number (bytes b.val) / 2 ^ off W i % 2 ^ W[i]! : ℕ) - 2 ^ (W[i]! - 1)
    have L : unpack_masked_loop0 ⟨0#usize, m.len⟩ b m e (alloc.vec.Vec.with_capacity I128 m.len) 0#u128 0#u32 0#usize ⦃ o acc =>
        ints o.val = (List.range m.length).map val ∧ (acc.val = 0 ↔ number (bytes b.val) < 2 ^ W.sum) ⦄ := by
      unfold unpack_masked_loop0
      refine index_loop _ (fun k r => ints r.1.val = (List.range k).map val ∧ Taken (bytes b.val) r.2.1.val r.2.2.1.val r.2.2.2.val (off W k) ∧
        r.2.2.1.val < 8) _ _ _ _ (by simp) ⟨rfl, Taken.start _, by simp⟩ ?_ ?_
      · rintro i it it' ⟨o, acc, n, p⟩ hi e' ⟨ho, k, hn⟩
        have hi : i.val < m.val.length := by simpa using hi
        dsimp only at ho k hn
        simp only [unpack_masked_loop0.body, e', lift, bind_tc_ok]
        have := h.get _ hi
        step as ⟨s, hs⟩
        have cs : (UScalar.cast .U32 s).val = m.val[i.val].val := by rw [U8.cast_U32_val_eq, hs]
        step as ⟨w, hw'⟩
        have wb : W[i.val]! = w.val := by rw [hW, widths_get _ _ _ hi, hw', cs]
        have e2 : off W (i.val + 1) = off W i.val + w.val := by rw [off_succ _ _ (by omega), wb]
        have le := off_le W (k := i.val + 1) (by omega)
        step with fill b w (by omega) (by rw [bytes_length] at c; scalar_tac) acc n p k (by omega) as ⟨acc1, n1, p1, k1, k2, k3⟩
        step as ⟨t, ht⟩
        rw [size128, shl_lt (k := 1) (by simp) (by omega)] at ht
        have pos := Nat.two_pow_pos w.val
        have lo : o.val.length = i.val := by simpa using congrArg List.length ho
        step as ⟨t1, ht1⟩
        obtain ⟨u1, u2⟩ := k1.take k2
        have a1 : (acc1 &&& t1).val = acc1.val % 2 ^ w.val := Scalar.and_low (by simpa using by omega)
        have a2 : (acc1 &&& t1).val < 2 ^ 120 := a1 ▸ (Nat.mod_lt _ pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
        have a3 : (UScalar.hcast .I128 (acc1 &&& t1)).val = (acc1 &&& t1).val := by
          rw [UScalar.hcast_val_eq]
          generalize (acc1 &&& t1).val = y at a2
          exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
        step as ⟨j, hj⟩
        step with half_spec j (by omega) as ⟨y, hy⟩
        have q : (2 : ℤ) ^ j.val ≤ 2 ^ 120 := pow_le_pow_right₀ (by norm_num) (by omega)
        have q0 : (0 : ℤ) < 2 ^ j.val := by positivity
        step as ⟨z, hz⟩
        step as ⟨o1, ho1⟩
        step as ⟨acc2, ha2⟩
        step as ⟨n2, hn2⟩
        refine ⟨_, rfl, ?_, by rw [e2, ha2, hn2, Nat.shiftRight_eq_div_pow]; exact u2, show n2.val < 8 by omega⟩
        have v : z.val = val i.val := by rw [hz, a3, a1, u1, hy, hj, ← wb]
        rw [ho1, List.range_succ, List.map_append, ← ho]
        simp [ints, v]
      · rintro it it' ⟨o, acc, n, p⟩ e' ⟨ho, k, hn⟩
        simp only [unpack_masked_loop0.body, e', bind_tc_ok]
        rw [show m.len.val = W.length from len.symm, off_all] at k
        exact ⟨_, rfl, ho, k.last hn c⟩
    step with L as ⟨o, acc, ho, ha⟩
    split
    · rename_i z
      have w : ∀ l : List I128, ∃ m, zeroize.each (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes).zeroize l = ok m := fun l => by
        induction l with
        | nil => exact ⟨_, rfl⟩
        | cons x l ih => obtain ⟨m, e'⟩ := ih; simp [zeroize.each, e', zeroize.Zeroize.Blanket.zeroize]
      obtain ⟨m', e'⟩ := w o.val
      rw [getSigned, getBits, if_neg fun k => by have := ha.2 k.2; scalar_tac]
      simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e', bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rename_i z
      rw [getSigned, getBits, if_pos ⟨c, ha.1 (by scalar_tac)⟩]
      refine (spec_ok _).2 (ho.trans ?_)
      refine List.ext_getElem (by simp [len]) fun i hi hj => ?_
      have hi' : i < W.length := by simpa [len] using hi
      rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, List.getElem_map, List.getElem_range, ← getElem!_pos W i hi']
      rfl

end Refine.Pingo
