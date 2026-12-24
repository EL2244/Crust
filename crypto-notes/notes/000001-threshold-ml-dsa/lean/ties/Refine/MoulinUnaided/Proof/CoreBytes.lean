import Refine.MoulinUnaided.Statement.Forms
import Refine.MoulinUnaided.Proof.LeftEncode
import Refine.MoulinUnaided.Proof.Bytes
import Rust.Std.Spec
import Refine.MoulinUnaided.Proof.Scalar
import Refine.MoulinUnaided.Proof.CoreStream
import Refine.MoulinCore.Proof.Pack.Base
import Refine.MoulinCore.Proof.Pack.Wide
import Refine.MoulinCore.Proof.Pack.Side
import Refine.MoulinCore.Proof.Encode.Encode
import Refine.MoulinCore.Proof.Encode.Decode
import Refine.MoulinCore.Proof.Encode.As
/-! # Packing and parts in moulin-core, in the readings of the wire -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core

/-- A form whose sizes the calls bear. Sums of integers are a few bits wider than a sane form. -/
def Form.Fine (f : Form) : Prop :=
  f.count * f.bits + 64 ≤ Usize.max ∧ f.bits ≤ 128 ∧ (f.modulus ≠ 0 → f.bits ≤ 62 ∧ f.modulus ≤ 2 ^ f.bits)

/-! ## The readings of the packing lemmas -/
section Bridge
open Refine.Moulin.Bits (win packed num wrote taken)
theorem pack_eq (b : ℕ) (l : List ℕ) : pack b l = wrote b l := by
  rw [wrote, Refine.Moulin.Bits.le_ofFn, pack, packed, Nat.mul_comm]
theorem unpack_eq (b n : ℕ) (y : Bytes) : unpack b n y = taken b n y := by
  simp only [unpack, taken, win, num, packed]
  norm_num
theorem read_eq (f : Form) (y : Bytes) : f.read y = taken f.bits f.count y := unpack_eq ..
theorem wrote_length (b : ℕ) (l : List ℕ) : (wrote b l).length = (b * l.length + 7) / 8 := by
  simp [wrote, Refine.Moulin.Bits.le_ofFn]
theorem holds_iff (f : Form) (y : Bytes) : f.Holds y ↔ y.length = f.len ∧ num y < 2 ^ (f.count * f.bits) ∧
    (f.modulus ≠ 0 → ∀ x ∈ taken f.bits f.count y, x < f.modulus) := by
  rw [Form.Holds, read_eq, pack_eq]
  constructor
  · rintro ⟨e, h⟩
    have hl : y.length = f.len := by rw [e, wrote_length]; simp [taken, Form.len, Nat.mul_comm]
    refine ⟨hl, ?_, fun h0 x hx => (h x hx).resolve_left h0⟩
    rw [e, Refine.Moulin.Bits.num_wrote Refine.Moulin.Bits.taken_lt]
    have := Refine.Moulin.Bits.packed_lt (b := f.bits) (l := taken f.bits f.count y) Refine.Moulin.Bits.taken_lt
    simpa [taken, Nat.mul_comm] using this
  · rintro ⟨hl, hn, hm⟩
    refine ⟨?_, fun x hx => ?_⟩
    · have := Refine.Moulin.Bits.wrote_taken (b := f.bits) (n := f.count) (y := y) (by rw [hl, Form.len, Nat.mul_comm])
        (by rwa [Nat.mul_comm])
      simpa [taken] using this.symm
    · by_cases h0 : f.modulus = 0
      · exact .inl h0
      · exact .inr (hm h0 x hx)
end Bridge

section Fits
open Refine.Moulin.Bits (win packed num wrote taken Held FitsAll Sane lenOf lenAll)
theorem lenOf_eq (v : pack.Vector) : lenOf v = (formOf v).len := rfl
theorem lenAll_eq (l : List pack.Vector) : lenAll l = len (formsOf l) := by
  simp only [lenAll, len, formsOf, List.map_map]; rfl
theorem held_iff (v : pack.Vector) (y : Bytes) : Held v y ↔ (formOf v).Holds y := by
  rw [holds_iff]; rfl
theorem fitsAll_iff : ∀ (l : List pack.Vector) (y : Bytes), FitsAll l y ↔ Fits (formsOf l) y
  | [], y => by simp [FitsAll, Fits, formsOf, len, cut, List.length_eq_zero_iff]
  | v :: l, y => by
    rw [FitsAll, fitsAll_iff l, held_iff, Fits, Fits]
    simp only [formsOf, List.map_cons, cut, List.forall₂_cons, len, List.sum_cons, ← lenOf_eq]
    have hv : ∀ z, (formOf v).Holds z → z.length = lenOf v := fun z h => ((holds_iff _ _).1 h).1
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 := hv _ h1
      simp only [List.length_take] at e1 h2
      refine ⟨?_, h1, h3⟩
      simp only [List.length_drop] at h2
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, ?_, h3⟩
      simp only [List.length_drop]
      omega
/-- The premises under which holds reads a vector. -/
theorem sane_of {v : pack.Vector} (h : (formOf v).Fine) (h0 : v.modulus.val ≠ 0) : Sane v :=
  ⟨by have := (h.2.2 h0).1; simp only [formOf] at this; omega, fun _ => h.2.2 h0, h.1⟩
end Fits

section Holds
open Refine.Moulin.Bits (num Held FitsAll Sane lenOf lenAll closed_iff)
theorem holds_gen (v : pack.Vector) (b : Slice U8) (hf : (formOf v).Fine) (hb : b.val.length = lenOf v) :
    v.holds b ⦃ r => r = true ↔ Held v (bytes b.val) ⦄ := by
  by_cases h0 : v.modulus.val = 0
  swap
  · exact Refine.Moulin.Bits.holds_spec v b (sane_of hf h0) hb
  have hc1 := hf.1
  simp only [formOf] at hc1
  unfold pack.Vector.holds
  step as ⟨i, hi⟩
  have ei : i.val = v.bits.val := by scalar_tac
  step as ⟨k, hk⟩
  step as ⟨u, hu⟩
  have hm : v.modulus = 0#u64 := by scalar_tac
  simp only [hm, if_true, bind_tc_ok]
  have hc := closed_iff (k := v.count.val * v.bits.val) (y := bytes b.val) (by simpa [lenOf] using hb)
  refine spec_bind (Pₘ := fun r => r = true ↔ num (bytes b.val) < 2 ^ (v.count.val * v.bits.val)) ?_ fun closed hcl => ?_
  · rw [hc, ← ei, ← hk, ← hu]
    split
    · simp_all
    · have hu0 : u.val ≠ 0 := by scalar_tac
      step as ⟨e, he⟩
      split
      · simp_all [bytes]
      · have hne : b.val ≠ [] := fun e0 => by simp_all
        have := List.length_pos_iff.2 hne
        step as ⟨j, hj⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy, _⟩
        have e : j.val = b.val.length - 1 := by scalar_tac
        simp only [decide_eq_true_eq, UScalar.eq_equiv, hy, Nat.shiftRight_eq_div_pow, hx]
        have hj' : b.val.length - 1 < b.val.length := by omega
        simp [hu0, hne, bytes, List.getD_eq_getElem?_getD, e, hj']
  simp only [Held, bytes_length, hb, true_and, ← hcl, h0, ne_eq, not_true_eq_false, false_implies, and_true]
  split <;> simp_all
end Holds

section FitsGen
open Refine.Moulin.Bits (num Held FitsAll Sane lenOf lenAll lenAll_take_succ lenAll_take_le wire_len_spec)
theorem fits_gen (l : Slice pack.Vector) (b : Slice U8) (hs : ∀ v ∈ l.val, (formOf v).Fine) (h : lenAll l.val ≤ Usize.max) :
    pack.fits l b ⦃ r => r = true ↔ FitsAll l.val (bytes b.val) ⦄ := by
  unfold pack.fits
  refine spec_bind (wire_len_spec l (fun v hv => by have := (hs v hv).1; simp only [formOf] at this; omega) h) fun n hn => ?_
  unfold pack.fits_loop
  refine loop.spec_decr_nat (fun s => l.val.length - s.2.2.val) (fun s => s.2.2.val ≤ l.val.length ∧
    s.2.1.val = lenAll (l.val.take s.2.2.val) ∧ (s.1 = true → b.val.length = n.val) ∧
    (FitsAll l.val (bytes b.val) ↔ s.1 = true ∧ FitsAll (l.val.drop s.2.2.val) ((bytes b.val).drop s.2.1.val)))
    _ _ _ ?_ ⟨by simp, rfl, by scalar_tac, ?_⟩
  · rintro ⟨ok, a, i⟩ ⟨a1, a2, a3, a4⟩
    unfold pack.fits_loop.body
    dsimp only at *
    cases ok
    · simpa using a4
    · have a3' := a3 rfl
      simp only [true_and, if_true] at *
      by_cases hi : i.val < l.val.length
      · have e := lenAll_take_succ hi
        have := lenAll_take_le l.val (i.val + 1)
        rw [List.drop_eq_getElem_cons hi] at a4
        rw [if_pos (by scalar_tac)]
        step as ⟨v, hv⟩
        rw [← hv] at e
        have fine := hs v (hv ▸ List.getElem_mem _)
        have f1 := fine.1
        simp only [formOf] at f1
        refine spec_bind (Refine.Moulin.Bits.len_spec v (by omega)) fun m (hm : _ = lenOf v) => ?_
        step as ⟨z, hz⟩
        step as ⟨v', hv'⟩
        step as ⟨s, hs1, hs2⟩
        obtain rfl : v = v' := hv.trans hv'.symm
        refine spec_bind (holds_gen v s fine (by scalar_tac)) fun r hr => ?_
        step as ⟨i', hi'⟩
        refine ⟨by omega, by rw [hi']; omega, fun _ => a3 trivial, ?_, by omega⟩
        rw [a4, FitsAll, hr, hs1, ← hv, hi', List.drop_drop, hz, hm, List.slice, bytes_take, bytes_drop, Nat.add_sub_cancel_left]
      · rw [if_neg (by scalar_tac)]
        rw [List.take_of_length_le (by omega)] at a2
        rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by simp; omega)] at a4
        simp [a4, FitsAll]
  · refine (iff_and_self.2 fun hf => ?_ : _ ↔ _ ∧ FitsAll l.val (bytes b.val))
    have := hf.length
    simp only [bytes_length] at this
    scalar_tac
end FitsGen


section Values
open Refine.Moulin (fpLaws fqLaws fpOf fqOf FpOk FqOk fpLaws_val fqLaws_val fpLaws_good fqLaws_good)
open Refine.Moulin.Bits (residues taken)
variable {ty : UScalarTy} {m : ℕ}
/-- Each word of a list that holds values lies below the modulus. -/
theorem Holding.lt [NeZero m] {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) : ∀ a ∈ l, a.val < m := by
  intro a ha
  have : a.val ∈ v.map ZMod.val := h ▸ List.mem_map_of_mem ha
  obtain ⟨w, -, e⟩ := List.mem_map.1 this
  exact e ▸ w.val_lt
theorem Holding.size_eq {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) : l.length = v.length := by
  simpa [nats] using congrArg List.length h
theorem holding_append {l l' : List (UScalar ty)} {v v' : List (ZMod m)} (h : Holding l v) (h' : Holding l' v') :
    Holding (l ++ l') (v ++ v') := by
  unfold Holding at *; simp [nats] at *; rw [h, h']
theorem residues_p {x : List U64} {v : List Fp} (h : Holding x v) : residues fpLaws x = v.map ZMod.val := by
  rw [← show nats x = v.map ZMod.val from h, residues, nats]
  exact List.map_congr_left fun a ha => by rw [fpLaws_val, fpOf, ZMod.val_cast_of_lt (h.lt a ha)]
theorem residues_q {x : List U32} {v : List Fq} (h : Holding x v) : residues fqLaws x = v.map ZMod.val := by
  rw [← show nats x = v.map ZMod.val from h, residues, nats]
  exact List.map_congr_left fun a ha => by rw [fqLaws_val, fqOf, ZMod.val_cast_of_lt (h.lt a ha)]
/-- Words read back by a law hold the values that they read as. -/
theorem holding_of_p {l : List U64} {w : List ℕ} (good : ∀ a ∈ l, fpLaws.good a) (e : l.map fpLaws.val = w.map Nat.cast) :
    Holding l (w.map (Nat.cast : ℕ → Fp)) := by
  unfold Holding nats
  have e' := congrArg (List.map ZMod.val) e
  simp only [List.map_map] at e'
  rw [List.map_map, ← e']
  exact List.map_congr_left fun a ha => by
    simp only [Function.comp_apply, fpLaws_val, fpOf]; rw [ZMod.val_cast_of_lt (good a ha)]
theorem holding_of_q {l : List U32} {w : List ℕ} (good : ∀ a ∈ l, fqLaws.good a) (e : l.map fqLaws.val = w.map Nat.cast) :
    Holding l (w.map (Nat.cast : ℕ → Fq)) := by
  unfold Holding nats
  have e' := congrArg (List.map ZMod.val) e
  simp only [List.map_map] at e'
  rw [List.map_map, ← e']
  exact List.map_congr_left fun a ha => by
    simp only [Function.comp_apply, fqLaws_val, fqOf]; rw [ZMod.val_cast_of_lt (good a ha)]
end Values

theorem vector_len {v : pack.Vector} (h : v.count.val * v.bits.val ≤ Usize.max) :
    pack.Vector.len v ⦃ r => r.val = (formOf v).len ⦄ := by
  unfold pack.Vector.len
  step as ⟨i, hi⟩
  have hb : i.val = v.bits.val := by rw [hi]; simp
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, hb]
  simp only [formOf, Form.len]
  omega
theorem clog_of {x y : ℕ} (h1 : x ≤ 2 ^ y) (h2 : 2 ^ (y - 1) < x) (hy : 0 < y) : Nat.clog 2 x = y :=
  le_antisymm (Nat.clog_le_of_le_pow h1) (by have := (Nat.lt_clog_iff_pow_lt one_lt_two).2 h2; omega)
theorem clog_p : bitsOf Moulin.P = 44 := clog_of (by norm_num) (by norm_num) (by norm_num)
theorem clog_q : bitsOf q = 23 := clog_of (by norm_num [q]) (by norm_num [q]) (by norm_num)
theorem bits_p : moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS.val = 44 := by
  unfold moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS; rfl
theorem bits_q : moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS.val = 23 := by
  unfold moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS; rfl
theorem vector_values (n : Usize) : pack.Vector.values n ⦃ v => formOf v = .mod P n.val ⦄ := by
  unfold pack.Vector.values moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  refine spec_bind p_spec fun p hp => (spec_ok _).2 ?_
  simp only [formOf, Form.mod, hp, clog_p, bits_p]
theorem vector_values_q (n : Usize) : pack.Vector.values_q n ⦃ v => formOf v = .mod q n.val ⦄ := by
  unfold pack.Vector.values_q moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.MODULUS
  simp only [bind_tc_ok, spec_ok, formOf, Form.mod, clog_q, bits_q, Form.mk.injEq, true_and]
  unfold moulin_core.field.Q
  simp
theorem vector_bytes (n : Usize) : pack.Vector.bytes n ⦃ v => formOf v = .bytes n.val ⦄ := by
  unfold pack.Vector.bytes pack.Vector.integers
  simp only [spec_ok, formOf, Form.bytes]
  rfl
theorem len_spec {l : Slice pack.Vector} (h : ∀ f ∈ formsOf l.val, f.count * f.bits ≤ Usize.max)
    (h' : len (formsOf l.val) ≤ Usize.max) : pack.len l ⦃ r => r.val = len (formsOf l.val) ⦄ :=
  spec_mono (Refine.Moulin.Bits.wire_len_spec l (fun v hv => h _ (List.mem_map_of_mem hv)) (by rwa [lenAll_eq]))
    fun r hr => by rw [hr, lenAll_eq]
theorem fits_spec {l : Slice pack.Vector} (h : ∀ f ∈ formsOf l.val, f.Fine) (h' : len (formsOf l.val) ≤ Usize.max)
    (y : Slice U8) : pack.fits l y ⦃ r => r = true ↔ Fits (formsOf l.val) (bytes y.val) ⦄ :=
  spec_mono (fits_gen l y (fun v hv => h _ (List.mem_map_of_mem hv)) (by rwa [lenAll_eq]))
    fun r hr => by rw [hr, fitsAll_iff]
theorem read_words {v : pack.Vector} (h : (formOf v).Fine) (hb : v.bits.val ≤ 64) {y : Slice U8}
    (hy : y.val.length = (formOf v).len) : pack.Vector.read_words v y ⦃ r => nats r.val = (formOf v).read (bytes y.val) ⦄ := by
  have f1 := h.1
  simp only [formOf, Form.len] at f1 hy
  have e : v.bits.val * (v.count.val - 1) ≤ v.count.val * v.bits.val := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  refine spec_mono (Refine.Moulin.Bits.read_words_spec v y hb ?_ f1) fun r hr => by rw [hr, read_eq]; rfl
  rw [hy]; exact (Nat.div_le_div_right e).trans (Nat.div_le_div_right (by omega))
theorem read_wide {v : pack.Vector} (h : (formOf v).Fine) (hw : 64 < v.bits.val) {y : Slice U8} (hy : y.val.length = (formOf v).len) :
    pack.Vector.read_wide v y ⦃ r => nats r.val = (formOf v).read (bytes y.val) ⦄ := by
  have f1 := h.1
  have f2 := h.2.1
  simp only [formOf, Form.len] at f1 f2 hy
  refine spec_mono (Refine.Moulin.Bits.read_wide_spec v y hw f2 ?_ f1) fun r hr => by rw [hr, read_eq]; rfl
  rcases Nat.eq_zero_or_pos v.count.val with c0 | c0
  · exact .inl c0
  · refine .inr ?_
    obtain ⟨c, hc⟩ : ∃ c, v.count.val = c + 1 := ⟨v.count.val - 1, by omega⟩
    rw [hy, hc, Nat.add_sub_cancel, Nat.succ_mul]
    have : v.bits.val * c = c * v.bits.val := Nat.mul_comm _ _
    exact Nat.div_le_div_right (by omega)
theorem write_words {v : pack.Vector} (h : (formOf v).Fine) (hb : v.bits.val ≤ 64) (out : alloc.vec.Vec U8) {x : Slice U64}
    (hn : x.val.length = v.count.val) (hx : ∀ a ∈ nats x.val, a < 2 ^ v.bits.val)
    (room : out.val.length + (formOf v).len ≤ Usize.max) :
    pack.Vector.write_words v out x ⦃ r => bytes r.val = bytes out.val ++ Wire.pack v.bits.val (nats x.val) ⦄ := by
  have f1 := h.1
  simp only [formOf, Form.len] at f1 room
  exact spec_mono (Refine.Moulin.Bits.write_words_spec v out x hb hn hx (by omega) room) fun r hr => by rw [hr, pack_eq]
theorem write_wide {v : pack.Vector} (h : (formOf v).Fine) (hw : 64 < v.bits.val) (out : alloc.vec.Vec U8) {x : Slice U128}
    (hn : x.val.length = v.count.val) (hx : ∀ a ∈ nats x.val, a < 2 ^ v.bits.val)
    (room : out.val.length + (formOf v).len ≤ Usize.max) :
    pack.Vector.write_wide v out x ⦃ r => bytes r.val = bytes out.val ++ Wire.pack v.bits.val (nats x.val) ⦄ := by
  have f1 := h.1
  have f2 := h.2.1
  simp only [formOf, Form.len] at f1 f2 room
  exact spec_mono (Refine.Moulin.Bits.write_wide_spec v out x hw f2 hn hx (by omega) room) fun r hr => by rw [hr, pack_eq]
theorem write_values_p {x : Slice U64} {v : List Fp} (h : Holding x.val v) (hn : 44 * v.length ≤ Usize.max) :
    pack.write_values field.Fp.Insts.Moulin_coreFieldScalar x ⦃ r => bytes r.val = packMod v ⦄ := by
  refine spec_mono (Refine.Moulin.Bits.write_values_spec Refine.Moulin.fpLaws (b := moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS) rfl (by rw [bits_p]; decide) x
    (fun a ha => by simpa [Refine.Moulin.FpOk] using h.lt a ha) (by rw [h.size_eq, bits_p]; simpa [Nat.mul_comm] using hn)) fun r hr => ?_
  rw [hr, residues_p h, packMod, clog_p, pack_eq, bits_p]
theorem write_values_q {x : Slice U32} {v : List Fq} (h : Holding x.val v) (hn : 23 * v.length ≤ Usize.max) :
    pack.write_values field.Fq.Insts.Moulin_coreFieldScalar x ⦃ r => bytes r.val = packMod v ⦄ := by
  refine spec_mono (Refine.Moulin.Bits.write_values_spec Refine.Moulin.fqLaws (b := moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS) rfl (by rw [bits_q]; decide) x
    (fun a ha => by simpa [Refine.Moulin.FqOk] using h.lt a ha) (by rw [h.size_eq, bits_q]; simpa [Nat.mul_comm] using hn)) fun r hr => ?_
  rw [hr, residues_q h, packMod, clog_q, pack_eq, bits_q]
theorem read_into_p (y : Slice U8) {out : alloc.vec.Vec U64} {v : List Fp} (h : Holding out.val v)
    (hn : 8 * y.val.length + 64 ≤ Usize.max) (room : out.val.length + y.val.length ≤ Usize.max) :
    pack.read_into field.Fp.Insts.Moulin_coreFieldScalar y out ⦃ r => Holding r.val (v ++ readMod P (bytes y.val)) ⦄ := by
  refine spec_mono (Refine.Moulin.Bits.read_into_spec Refine.Moulin.fpLaws (b := moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS) rfl (by rw [bits_p]; decide) (by rw [bits_p]; decide) y out hn
    (by have : 8 * y.val.length / 44 ≤ y.val.length := by omega
        rw [bits_p]; omega)) ?_
  rintro r ⟨l, e, good, hm⟩
  rw [e]
  refine holding_append h ?_
  rw [bits_p] at hm
  rw [readMod, clog_p, unpack_eq, bytes_length]
  exact holding_of_p good hm
theorem read_into_q (y : Slice U8) {out : alloc.vec.Vec U32} {v : List Fq} (h : Holding out.val v)
    (hn : 8 * y.val.length + 64 ≤ Usize.max) (room : out.val.length + y.val.length ≤ Usize.max) :
    pack.read_into field.Fq.Insts.Moulin_coreFieldScalar y out ⦃ r => Holding r.val (v ++ readMod q (bytes y.val)) ⦄ := by
  refine spec_mono (Refine.Moulin.Bits.read_into_spec Refine.Moulin.fqLaws (b := moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS) rfl (by rw [bits_q]; decide) (by rw [bits_q]; decide) y out hn
    (by have : 8 * y.val.length / 23 ≤ y.val.length := by omega
        rw [bits_q]; omega)) ?_
  rintro r ⟨l, e, good, hm⟩
  rw [e]
  refine holding_append h ?_
  rw [bits_q] at hm
  rw [readMod, clog_q, unpack_eq, bytes_length]
  exact holding_of_q good hm

section Encode
theorem mod_pow_div_mod (x b w j : ℕ) (h : j < w) : x % b ^ w / b ^ j % b = x / b ^ j % b := by
  have e : b ^ w = b ^ j * b ^ (w - j) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega))]
theorem le_old (w x : ℕ) : le w x = MoulinMajority.le w x := by
  rw [le, pack_eq, Refine.Moulin.Bits.wrote]
  simp only [List.length_singleton, Refine.Moulin.Bits.packed, Nat.ofDigits_singleton, Nat.mul_one]
  rw [show (8 * w + 7) / 8 = w by omega]
  apply List.ext_getElem (by simp [MoulinMajority.le]) fun i h1 h2 => ?_
  simp only [MoulinMajority.le, List.getElem_map, List.getElem_range]
  apply Fin.ext
  simp only [Fin.val_ofNat]
  have hi : i < w := by simpa [MoulinMajority.le] using h1
  rw [show (256 : ℕ) ^ w = 2 ^ (8 * w) by rw [pow_mul]; norm_num] at *
  rw [← show (256 : ℕ) ^ w = 2 ^ (8 * w) by rw [pow_mul]; norm_num, mod_pow_div_mod _ _ _ _ hi]
theorem clog_size (x : ℕ) : Nat.clog 256 (x + 1) = (Nat.size x + 7) / 8 := by
  have key : ∀ k, Nat.clog 256 (x + 1) ≤ k ↔ (Nat.size x + 7) / 8 ≤ k := fun k => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.add_one_le_iff, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [pow_mul]; norm_num,
      ← Nat.size_le]
    omega
  exact le_antisymm ((key _).2 le_rfl) (by have := (key (Nat.clog 256 (x + 1))).1 le_rfl; omega)
theorem leftEncode_eq (x : ℕ) : leftEncode x = Refine.Moulin.Code.leftEncode x := by
  rw [leftEncode, Refine.Moulin.Code.leftEncode, Refine.Moulin.Code.digits_size, clog_size, ← le_old]
theorem encode_old (ps : List Bytes) : encode ps = MoulinMajority.encode ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Refine.Moulin.Code.encode_cons, encode, List.flatMap_cons, ← encode, ih, Refine.Moulin.Code.one, leftEncode_eq]
theorem decode_of {n : ℕ} {y : Bytes} {ps : List Bytes} (hs : Refine.Moulin.Code.ShortParts ps) (hn : ps.length = n)
    (hy : MoulinMajority.encode ps = y) : decode n y = some ps := by
  rw [← encode_old] at hy
  have ex : ∃ qs : List Bytes, qs.length = n ∧ encode qs = y ∧ ∀ p ∈ qs, p.length < 2 ^ 61 := ⟨ps, hn, hy, hs⟩
  rw [decode, dif_pos ex]
  exact congrArg some (Refine.Moulin.Code.encode_inj ex.choose_spec.2.2 hs
    (by rw [← encode_old, ← encode_old, ex.choose_spec.2.1, hy]))
theorem decode_none {n : ℕ} {y : Bytes} (h : ∀ ps, Refine.Moulin.Code.ShortParts ps → ps.length = n → MoulinMajority.encode ps ≠ y) :
    decode n y = none :=
  dif_neg fun ⟨ps, hn, hy, hs⟩ => h ps hs hn (encode_old ps ▸ hy)
theorem room_le (ps : List Bytes) : Refine.Moulin.Code.roomOf ps ≤ (ps.map (·.length + 10)).sum :=
  List.sum_le_sum fun _ _ => by omega
end Encode
/-- The spans mark these parts of y. -/
def Spans (y : Bytes) (l : List hash.Span) (ps : List Bytes) : Prop :=
  List.Forall₂ (fun s p => s.start.val ≤ s.end.val ∧ s.end.val ≤ y.length ∧ p = (y.take s.end.val).drop s.start.val) l ps
theorem spans_of {y : Bytes} {l : List hash.Span} {ps : List Bytes} (h : Refine.Moulin.Parts y l ps) : Spans y l ps :=
  h.imp fun _ _ e => ⟨e.1, e.2.1, by rw [← e.2.2, Refine.Moulin.Code.between, List.drop_take]⟩
theorem span_of {s : hash.Span} {y : Slice U8} (h : s.start.val ≤ s.end.val ∧ s.end.val ≤ y.val.length) :
    hash.Span.of s y ⦃ r => r.val = (y.val.take s.end.val).drop s.start.val ⦄ := by
  unfold hash.Span.of
  step as ⟨r, hr⟩
  rw [hr, List.drop_take]
  simp [List.slice]

variable [X : moulin_unaided.Ext]
theorem encode_spec (p : Slice (Slice U8)) (short : ∀ x ∈ parts p.val, x.length < 2 ^ 61)
    (room : ((parts p.val).map (·.length + 10)).sum ≤ Usize.max) :
    hash.encode p ⦃ r => bytes (alloc.vec.Vec.val r) = encode (parts p.val) ⦄ :=
  spec_mono (Refine.Moulin.encode_spec' p short ((room_le _).trans room)) fun _ hr => by rw [hr, encode_old]
theorem encode_owned_spec (p : Slice (alloc.vec.Vec U8)) (short : ∀ x ∈ owned p.val, x.length < 2 ^ 61)
    (room : ((owned p.val).map (·.length + 10)).sum ≤ Usize.max) :
    hash.encode_owned p ⦃ r => bytes (alloc.vec.Vec.val r) = encode (owned p.val) ⦄ :=
  spec_mono (Refine.Moulin.encode_owned_spec' p short ((room_le _).trans room)) fun _ hr => by rw [hr, encode_old]
theorem spans_spec (y : Slice U8) (n : Usize) :
    hash.spans y n ⦃ r => Option.Rel (fun l ps => Spans (bytes y.val) l.val ps) r (decode n.val (bytes y.val)) ⦄ := by
  refine spec_mono (Refine.Moulin.spans_spec y n) fun r hr => ?_
  cases r with
  | none => rw [decode_none hr]; exact .none
  | some l =>
    obtain ⟨ps, h1, h2, h3, h4⟩ := hr
    rw [decode_of h2 h3 h4]; exact .some (spans_of h1)
theorem spans_most_spec (y : Slice U8) (n : Usize) : hash.spans_most y n ⦃ r => match r with
    | none => ∀ k ≤ n.val, decode k (bytes y.val) = none
    | some l => l.val.length ≤ n.val ∧ ∃ ps, decode l.val.length (bytes y.val) = some ps ∧ Spans (bytes y.val) l.val ps ⦄ := by
  refine spec_mono (Refine.Moulin.spans_most_spec y n) fun r hr => ?_
  cases r with
  | none => exact fun k hk => decode_none fun ps hs hn => hr ps hs (hn.trans_le hk)
  | some l =>
    obtain ⟨ps, h1, h2, h3, h4⟩ := hr
    have e : l.val.length = ps.length := h1.length_eq
    exact ⟨e.trans_le h3, ps, decode_of h2 e.symm h4, spans_of h1⟩
theorem spans_as_spec (y : Slice U8) (l : Slice Usize) (short : ∀ n ∈ nats l.val, n < 2 ^ 32) (few : l.val.length ≤ 8) (w : Wide) :
    hash.spans_as y l ⦃ r => match r with
    | none => ∀ ps : List Bytes, ps.map List.length = nats l.val → encode ps ≠ bytes y.val
    | some s => ∃ ps, ps.map List.length = nats l.val ∧ encode ps = bytes y.val ∧ Spans (bytes y.val) s.val ps ⦄ := by
  unfold Wide at w
  have room := List.sum_le_card_nsmul ((nats l.val).map fun n => 1 + Refine.Moulin.Code.digits (8 * n) + n) (2 ^ 33) fun x hx => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have := short n hn; have := Refine.Moulin.Code.digits_le (x := 8 * n) (by omega); omega
  simp only [nats, List.length_map, smul_eq_mul] at room
  refine spec_mono (Refine.Moulin.spans_as_spec y l (fun n hn => by have := short n hn; omega)
    (by simp only [Refine.Moulin.Code.total, nats]; omega)) fun r hr => ?_
  cases r with
  | none =>
    refine fun ps e c => hr ps (fun p hp => ?_) e (encode_old ps ▸ c)
    have := short _ (e ▸ List.mem_map_of_mem (f := List.length) hp); omega
  | some s =>
    obtain ⟨ps, h1, -, h3, h4⟩ := hr
    exact ⟨ps, h3, (encode_old ps).trans h4, spans_of h1⟩
omit X in
theorem first_eq (f : Xof) (n : ℕ) : f.first n = Stream.first f n :=
  List.ext_getElem (by simp [Xof.first, Stream.first]) fun _ _ _ => by simp [Xof.first, Stream.first]
theorem stream_fill {s f} (h : Yields s f) (out : Slice U8) : hash.Stream.fill s out ⦃ r =>
    Yields r.1 (fun i => f (out.val.length + i)) ∧ bytes r.2.val = Stream.first f out.val.length ⦄ :=
  spec_mono (fill_yields h out) fun _ hr => ⟨hr.2, hr.1.trans (first_eq ..)⟩
theorem stream_bytes {s f} (h : Yields s f) (N : Usize) : hash.Stream.bytes N s ⦃ r =>
    bytes r.1.val = Stream.first f N.val ∧ Yields r.2 fun i => f (N.val + i) ⦄ :=
  spec_mono (bytes_yields N h) fun _ hr => ⟨hr.1.trans (first_eq ..), hr.2⟩
end Refine.MoulinUnaided.Wire
