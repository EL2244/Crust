import Refine.MoulinCore.Proof.Field.Fp
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Pack.Fits
import Refine.MoulinCore.Proof.Pack.Pack
import Refine.MoulinCore.Proof.Pack.Values
import Refine.MoulinCore.Statement.Readings.Held
open Common MoulinMajority
/-! # Vectors of values mod P and mod q against the protocol's pack and unpack -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Shared.Games

/-- The vector holds x.2 values mod q (x.1 set) or mod P. -/
def FormIs (v : pack.Vector) (x : Bool × ℕ) : Prop := v.count.val = x.2 ∧ v.bits.val = width x.1 ∧ v.modulus.val = modulus x.1
namespace Bits
theorem bits_p : field.Fp.Insts.Moulin_coreFieldScalar.BITS.val = 44 := by unfold field.Fp.Insts.Moulin_coreFieldScalar.BITS; rfl
theorem bits_q : field.Fq.Insts.Moulin_coreFieldScalar.BITS.val = 23 := by unfold field.Fq.Insts.Moulin_coreFieldScalar.BITS; rfl
theorem of_p (n : Usize) : pack.Vector.of field.Fp.Insts.Moulin_coreFieldScalar n ⦃ v => FormIs v (false, n.val) ⦄ :=
  spec_bind (Pₘ := fun b => b.val = 44) ((spec_ok _).2 bits_p) fun _ hb => spec_bind fpLaws.modulus fun _ hm => (spec_ok _).2 ⟨rfl, hb, hm⟩
theorem of_q (n : Usize) : pack.Vector.of field.Fq.Insts.Moulin_coreFieldScalar n ⦃ v => FormIs v (true, n.val) ⦄ :=
  spec_bind (Pₘ := fun b => b.val = 23) ((spec_ok _).2 bits_q) fun _ hb => spec_bind fqLaws.modulus fun _ hm => (spec_ok _).2 ⟨rfl, hb, hm⟩
variable {v : pack.Vector} {x : Bool × ℕ}
theorem lenOf_form (e : FormIs v x) : lenOf v = Form.size [x] := by rw [lenOf, e.1, e.2.1]; exact (size_one ..).symm
theorem sane_form (e : FormIs v x) (h : 8 * Form.size [x] + 64 ≤ Usize.max) : Sane v := by
  have : width x.1 ≤ 44 := by cases x.1 <;> decide
  rw [← lenOf_form e, lenOf] at h
  exact ⟨by rw [e.2.1]; omega, fun _ => ⟨by rw [e.2.1]; omega, by rw [e.2.1, e.2.2]; exact modulus_le _⟩, by omega⟩
theorem held_form (e : FormIs v x) {y : Bytes} : Held v y ↔ ∃ z, y = pack [x] z := by
  have : modulus x.1 ≠ 0 := by cases x.1 <;> decide
  rw [show x = (x.1, x.2) from rfl, packs_iff, Held, lenOf_form e, e.1, e.2.1, e.2.2]
  simp only [ne_eq, this, not_false_eq_true, forall_true_left]
theorem form_len_spec (e : FormIs v x) (h : 8 * Form.size [x] ≤ Usize.max) : v.len ⦃ r => r.val = Form.size [x] ⦄ := by
  rw [← lenOf_form e, lenOf] at h ⊢
  exact len_spec v (by omega)
theorem forms_fit : ∀ {l : List pack.Vector} {f : Form}, List.Forall₂ FormIs l f → lenAll l = Form.size f ∧
    (∀ x ∈ f, Form.size [x] ≤ Form.size f) ∧ ∀ y, FitsAll l y ↔ ∃ z, y = pack f z
  | _, _, .nil => ⟨rfl, by simp, fun y => by simp [FitsAll, pack]⟩
  | _, _, .cons (a := v) (b := x) (l₂ := f) e h => by
    obtain ⟨a, b, c⟩ := forms_fit h
    refine ⟨by rw [Byte.size_cons, ← a, ← lenOf_form e]; simp [lenAll], fun z hz => ?_, fun y => ?_⟩
    · rw [Byte.size_cons x f]
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · have := b z hz; omega
    · rw [packs_cons, FitsAll, held_form e, c, lenOf_form e]
/-- fits takes just the packed strings of the form. -/
theorem fits_forms (l : Slice pack.Vector) {f : Form} (e : List.Forall₂ FormIs l.val f) (h : 8 * Form.size f + 64 ≤ Usize.max)
    (b : Slice U8) : pack.fits l b ⦃ r => r = true ↔ ∃ z, Rust.bytes b.val = pack f z ⦄ := by
  obtain ⟨a1, a2, a3⟩ := forms_fit e
  rw [← a3]
  refine fits_spec l b (fun v hv => ?_) (by omega)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hf : i < f.length := e.length_eq ▸ hi
  exact sane_form (e.get hi hf) (by have := a2 _ (List.get_mem f ⟨i, hf⟩); omega)

variable {n : ℕ} {z : Vals}
theorem holdsP_iff {l : List U64} : HoldsP l n z ↔ (∀ a ∈ l, FpOk a) ∧ l.map fpOf = (wordsOf false n z).map Nat.cast := by
  have e : ∀ {l : List U64}, l.map fpOf = (nats l).map Nat.cast := by simp [nats, fpOf]
  refine ⟨fun h => ⟨fun a ha => wordsOf_lt (h := false) _ (by
    rw [← show nats l = wordsOf false n z from h]; exact List.mem_map_of_mem ha), by rw [e, h]; rfl⟩,
    fun ⟨a, b⟩ => ?_⟩
  have := congrArg (List.map ZMod.val) b
  simp only [List.map_map, wordsOf, Function.comp_def, Bool.false_eq_true, if_false, ZMod.natCast_val, ZMod.cast_id', id] at this
  rw [HoldsP, ← this]
  exact List.map_congr_left fun x hx => (ZMod.val_natCast_of_lt (a x hx)).symm
theorem holdsQ_iff {l : List U32} : HoldsQ l n z ↔ (∀ a ∈ l, FqOk a) ∧ l.map fqOf = (wordsOf true n z).map Nat.cast := by
  have e : ∀ {l : List U32}, l.map fqOf = (nats l).map Nat.cast := by simp [nats, fqOf]
  refine ⟨fun h => ⟨fun a ha => wordsOf_lt (h := true) _ (by
    rw [← show nats l = wordsOf true n z from h]; exact List.mem_map_of_mem ha), by rw [e, h]; rfl⟩,
    fun ⟨a, b⟩ => ?_⟩
  have := congrArg (List.map ZMod.val) b
  simp only [List.map_map, wordsOf, Function.comp_def, if_true, ZMod.natCast_val, ZMod.cast_id', id] at this
  rw [HoldsQ, ← this]
  exact List.map_congr_left fun x hx => (ZMod.val_natCast_of_lt (a x hx)).symm
/-- write_values packs values mod P. -/
theorem write_p {s : Slice U64} (h : HoldsP s.val n z) (hn : 44 * n ≤ Usize.max) :
    pack.write_values field.Fp.Insts.Moulin_coreFieldScalar s ⦃ r => Rust.bytes r.val = pack [(false, n)] z ⦄ := by
  have l : s.val.length = n := by simpa using congrArg List.length h
  have ok := (holdsP_iff.1 h).1
  refine spec_mono (write_values_spec fpLaws rfl (by rw [bits_p]; decide) s ok (by rw [bits_p]; omega)) fun r hr => ?_
  rw [hr, pack_one, bits_p, show residues fpLaws s.val = nats s.val from
    List.map_congr_left fun x hx => ZMod.val_natCast_of_lt (ok x hx), h]; rfl
/-- write_values packs values mod q. -/
theorem write_q {s : Slice U32} (h : HoldsQ s.val n z) (hn : 23 * n ≤ Usize.max) :
    pack.write_values field.Fq.Insts.Moulin_coreFieldScalar s ⦃ r => Rust.bytes r.val = pack [(true, n)] z ⦄ := by
  have l : s.val.length = n := by simpa using congrArg List.length h
  have ok := (holdsQ_iff.1 h).1
  refine spec_mono (write_values_spec fqLaws rfl (by rw [bits_q]; decide) s ok (by rw [bits_q]; omega)) fun r hr => ?_
  rw [hr, pack_one, bits_q, show residues fqLaws s.val = nats s.val from
    List.map_congr_left fun x hx => ZMod.val_natCast_of_lt (ok x hx), h]; rfl
theorem taken_unpack (h : Bool) {y : Bytes} (hl : y.length = Form.size [(h, n)]) {i : ℕ} (hi : i < (taken (width h) n y).length) :
    unpack [(h, n)] y i = if h then (0, ((taken (width h) n y)[i] : Fq)) else (((taken (width h) n y)[i] : Moulin.Fp), 0) := by
  rw [unpack_one h hl (by simpa using hi)]; simp only [taken, List.getElem_ofFn]
/-- read_into appends the values mod P of one vector. -/
theorem into_p (y : Slice U8) (hl : y.val.length = Form.size [(false, n)]) (out : alloc.vec.Vec U64) (fits : 8 * y.val.length + 64 ≤ Usize.max)
    (room : out.val.length + n ≤ Usize.max) : pack.read_into field.Fp.Insts.Moulin_coreFieldScalar y out ⦃ r =>
      ∃ l, r.val = out.val ++ l ∧ HoldsP l n (unpack [(false, n)] (Rust.bytes y.val)) ⦄ := by
  have c : 8 * y.val.length / 44 = n := hl ▸ count_of_size false n
  refine spec_mono (read_into_spec fpLaws rfl (by rw [bits_p]; decide) (by rw [bits_p]; decide) y out fits (by rw [bits_p]; omega))
    fun r ⟨l, e, a, b⟩ => ⟨l, e, holdsP_iff.2 ⟨a, b.trans ?_⟩⟩
  rw [bits_p, c]
  exact List.ext_getElem (by simp) fun i h1 _ => by
    simp [wordsOf, taken_unpack false (y := Rust.bytes y.val) (by simpa using hl) (show i < (taken 44 n _).length by simpa using h1), width]
/-- read_into appends the values mod q of one vector. -/
theorem into_q (y : Slice U8) (hl : y.val.length = Form.size [(true, n)]) (out : alloc.vec.Vec U32) (fits : 8 * y.val.length + 64 ≤ Usize.max)
    (room : out.val.length + n ≤ Usize.max) : pack.read_into field.Fq.Insts.Moulin_coreFieldScalar y out ⦃ r =>
      ∃ l, r.val = out.val ++ l ∧ HoldsQ l n (unpack [(true, n)] (Rust.bytes y.val)) ⦄ := by
  have c : 8 * y.val.length / 23 = n := hl ▸ count_of_size true n
  refine spec_mono (read_into_spec fqLaws rfl (by rw [bits_q]; decide) (by rw [bits_q]; decide) y out fits (by rw [bits_q]; omega))
    fun r ⟨l, e, a, b⟩ => ⟨l, e, holdsQ_iff.2 ⟨a, b.trans ?_⟩⟩
  rw [bits_q, c]
  exact List.ext_getElem (by simp) fun i h1 _ => by
    simp [wordsOf, taken_unpack true (y := Rust.bytes y.val) (by simpa using hl) (show i < (taken 23 n _).length by simpa using h1), width]
theorem read_p (y : Slice U8) (hl : y.val.length = Form.size [(false, n)]) (fits : 8 * y.val.length + 64 ≤ Usize.max) :
    pack.read_values field.Fp.Insts.Moulin_coreFieldScalar y ⦃ r => HoldsP r.val n (unpack [(false, n)] (Rust.bytes y.val)) ⦄ :=
  spec_mono (into_p y hl _ fits (by have : 8 * y.val.length / 44 = n := hl ▸ count_of_size false n; show 0 + n ≤ _; omega))
    fun r ⟨l, e, h⟩ => (show r.val = l from e) ▸ h
theorem read_q (y : Slice U8) (hl : y.val.length = Form.size [(true, n)]) (fits : 8 * y.val.length + 64 ≤ Usize.max) :
    pack.read_values field.Fq.Insts.Moulin_coreFieldScalar y ⦃ r => HoldsQ r.val n (unpack [(true, n)] (Rust.bytes y.val)) ⦄ :=
  spec_mono (into_q y hl _ fits (by have : 8 * y.val.length / 23 = n := hl ▸ count_of_size true n; show 0 + n ≤ _; omega))
    fun r ⟨l, e, h⟩ => (show r.val = l from e) ▸ h
theorem holdsP_pack {l : List U64} : HoldsP l n (unpack [(false, n)] (pack [(false, n)] z)) ↔ HoldsP l n z := by
  rw [HoldsP, HoldsP, Byte.unpack_pack, List.map_congr_left (g := fun i => (z i).1.val) fun i hi => by
    simp [cut, Form.span, span, List.mem_range.1 hi]]
theorem holdsQ_pack {l : List U32} : HoldsQ l n (unpack [(true, n)] (pack [(true, n)] z)) ↔ HoldsQ l n z := by
  rw [HoldsQ, HoldsQ, Byte.unpack_pack, List.map_congr_left (g := fun i => (z i).2.val) fun i hi => by
    simp [cut, Form.span, span, List.mem_range.1 hi]]
end Bits
end Refine.Moulin
