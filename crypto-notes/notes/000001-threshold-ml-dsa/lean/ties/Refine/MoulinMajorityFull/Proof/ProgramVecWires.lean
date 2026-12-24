import Refine.MoulinMajorityFull.Proof.ProgramIs
import Rust.MoulinMajorityFull.Funs.Program
open moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Vec
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem cast32 (x : Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by simpa using h)
theorem wv_of {w : program.Wires} {v : Wv} (h : IsW c w v) :
    v.base = w.at.val ∧ v.len = w.len.val ∧ v.step = w.step.val ∧ (v.listed = 0 ↔ w.listed.val = 0) := by
  obtain ⟨rfl, -⟩ := h
  simp only [wv, true_and]
  split <;> simp_all
theorem u32_eq_zero (x : U32) : x = 0#u32 ↔ x.val = 0 := by
  constructor
  · rintro rfl; rfl
  · intro e; exact UScalar.eq_of_val_eq (by simpa using e)

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with e | e <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, e]
theorem getD_two {α : Type} (a : Std.Array α 2#usize) (d : α) (i : ℕ) (hi : i < 2) : a.val.getD i d = a.val[i]'(by simp; omega) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : i < a.val.length)]

theorem is_with_taken (h : Is c m) (a : Std.Array Usize 2#usize) (t : Bool → ℕ)
    (ha : (a.val.getD 0 0#usize).val = t false ∧ (a.val.getD 1 0#usize).val = t true) :
    Is { c with taken := a } { m with taken := t } :=
  { h with taken := ha }

theorem isW_run {w : program.Wires} (e : w.listed.val = 0) : IsW c w (wv w) := ⟨rfl, fun h => absurd e h⟩
theorem dealt_wv (places : core.ops.range.Range Usize) (h : places.start.val ≤ places.end.val) (h' : places.end.val < 2 ^ 32) :
    program.Wires.dealt places ⦃ w => w.listed.val = 0 ∧ wv w = Wv.run places.start.val (places.end.val - places.start.val) ⦄ := by
  unfold program.Wires.dealt
  simp only [Std.lift, bind_tc_ok]
  step as ⟨d, hd⟩
  refine ⟨rfl, ?_⟩
  simp only [wv, Wv.run, cast32 _ (by omega : places.start.val < 2 ^ 32), cast32 d (by omega), hd]; rfl
theorem Wires.dealt_spec (c : program.Program) (places : core.ops.range.Range Usize) (h : places.start.val ≤ places.end.val)
    (h' : places.end.val < 2 ^ 32) :
    program.Wires.dealt places ⦃ w => IsW c w (Wv.run places.start.val (places.end.val - places.start.val)) ⦄ :=
  spec_mono (dealt_wv places h h') fun _ ⟨e, e'⟩ => e' ▸ isW_run e

theorem Wires.run_spec (c : program.Program) (first : Wire) (len : Usize) (h : len.val < 2 ^ 32) :
    program.Wires.run first len ⦃ w => IsW c w (Wv.run first.val len.val) ⦄ := by
  unfold program.Wires.run
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨?_, fun e => absurd rfl e⟩
  simp only [wv, Wv.run, cast32 len h]; rfl
theorem Wires.repeat_spec (c : program.Program) (wire : Wire) (len : Usize) (h : len.val < 2 ^ 32) :
    program.Wires.repeat wire len ⦃ w => IsW c w (Wv.rep wire.val len.val) ⦄ := by
  unfold program.Wires.repeat
  simp only [Std.lift, bind_tc_ok, spec_ok]
  refine ⟨?_, fun e => absurd rfl e⟩
  simp only [wv, Wv.rep, cast32 len h]; rfl
theorem Wires.len_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) :
    program.Wires.impl.len w ⦃ r => r.val = v.len ⦄ := by
  unfold program.Wires.impl.len
  simp only [spec_ok, (wv_of h).2.1, U32.cast_Usize_val_eq]
theorem Wires.is_empty_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) :
    program.Wires.is_empty w ⦃ r => r = decide (v.len = 0) ⦄ := by
  unfold program.Wires.is_empty
  simp only [spec_ok, (wv_of h).2.1, u32_eq_zero]
theorem Wires.slice_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (r : core.ops.range.Range Usize)
    (ab : r.start.val ≤ r.end.val) (hb : r.end.val ≤ v.len)
    (ha : (if v.listed ≠ 0 then v.base + r.start.val else v.base + v.step * r.start.val) < 2 ^ 32) :
    program.Wires.slice w r ⦃ w' => IsW c w' (v.slice r.start.val r.end.val) ⦄ := by
  obtain ⟨hb0, hl0, hs0, hi0⟩ := wv_of h
  have ub := usize_big
  have hv := h.1
  have hlt : r.end.val < 2 ^ 32 := by have := w.len.hBounds; simp at this; omega
  unfold program.Wires.slice
  step as ⟨⟩
  step with Wires.len_spec h as ⟨i, hi⟩
  step as ⟨⟩
  have cs := cast32 r.start (by omega)
  by_cases hL : w.listed.val = 0
  · have e : (w.listed != 0#u32) = false := by simp [(u32_eq_zero _).2 hL]
    have hv0 : v.listed = 0 := hi0.2 hL
    simp only [hv0, ne_eq, not_true_eq_false, ↓reduceIte] at ha
    simp only [e, Bool.false_eq_true, ↓reduceIte, Std.lift, bind_tc_ok]
    step as ⟨i2, hi2⟩
    step as ⟨a, ha'⟩
    step as ⟨d, hd⟩
    refine ⟨?_, fun e' => absurd hL e'⟩
    rw [hv]
    simp only [wv, Wv.slice, hL, ↓reduceIte, ha', hi2, cs, cast32 d (by omega), hd]
    simp
  · have e : (w.listed != 0#u32) = true := by simp [(u32_eq_zero _).not.2 hL]
    have hv0 : v.listed ≠ 0 := fun x => hL (hi0.1 x)
    rw [if_pos hv0] at ha
    simp only [e, ↓reduceIte, Std.lift, bind_tc_ok]
    step as ⟨a, ha'⟩
    step as ⟨d, hd⟩
    refine ⟨?_, fun hl hn => ?_⟩
    · rw [hv]
      simp only [wv, Wv.slice, hL, ↓reduceIte, ha', cs, cast32 d (by omega), hd]
      simp
    · have hd' : (UScalar.cast UScalarTy.U32 d).val = r.end.val - r.start.val := by rw [cast32 d (by omega), hd]
      simp only [hd'] at hn ⊢
      obtain ⟨b1, b2, b3⟩ := h.2 hL (by omega)
      refine ⟨b1, by rw [ha', cs]; omega, fun j hj => ?_⟩
      rw [ha', cs, Nat.add_assoc]
      exact b3 _ (by omega)
theorem Wires.at_wire_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (e : v.listed = 0) (hl : 0 < v.len) :
    program.Wires.at_wire w ⦃ r => r.val = v.base ⦄ := by
  obtain ⟨hb0, hl0, -, hi0⟩ := wv_of h
  unfold program.Wires.at_wire
  have e' : w.listed = 0#u32 := (u32_eq_zero _).2 (hi0.1 e)
  have e'' : w.len > 0#u32 := by simp only [GT.gt, UScalar.lt_equiv]; simp; omega
  simp only [e', e'', massert, ite_true, bind_tc_ok, spec_ok, hb0]

theorem Wires.every_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (e : v.listed = 0) (s : Usize) (hs : 0 < s.val)
    (hs' : s.val < 2 ^ 32) (hst : v.step * s.val < 2 ^ 32) :
    program.Wires.every w s ⦃ w' => IsW c w' (v.every s.val) ⦄ := by
  obtain ⟨hb0, hl0, hs0, hi0⟩ := wv_of h
  have hL := hi0.1 e
  have e' : w.listed = 0#u32 := (u32_eq_zero _).2 hL
  have cs := cast32 s hs'
  unfold program.Wires.every
  simp only [e', massert, ↓reduceIte, bind_tc_ok, Std.lift]
  step with core.num.U32.div_ceil_spec as ⟨q, hq⟩
  step as ⟨t, ht⟩
  refine ⟨?_, fun x => absurd rfl x⟩
  rw [h.1]
  simp only [wv, Wv.every, hL, ↓reduceIte, hq, ht, cs]
  simp

end Refine.MoulinMajorityFull.Prog.Vec
