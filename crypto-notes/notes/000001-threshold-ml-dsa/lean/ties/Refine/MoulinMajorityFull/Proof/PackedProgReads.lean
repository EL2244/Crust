import Refine.MoulinMajorityFull.Proof.PackedProgNamedBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem on_w_spec (number : Usize) (h : number.val < c.outs.val.length) (hl : (outW c number.val).len.val ≠ 0) :
    c.on_w number ⦃ w => w = outW c number.val ⦄ := by
  unfold packed.program.Packed.on_w program.Wires.is_empty
  have hg : c.outs.val[number.val]'h = outW c number.val := by
    simp [outW, List.getElem?_eq_getElem h]
  step*
theorem clear_at_spec (place : Usize) (h : ∃ e ∈ c.clear.val, e.1 = place) :
    c.clear_at place ⦃ s => ∃ e ∈ c.clear.val, e.1 = place ∧ s.val = e.2.val ⦄ := by
  have hb : packed.program.Packed.clear_at_loop.body c place = findBody c.clear place := by funext i; rfl
  unfold packed.program.Packed.clear_at packed.program.Packed.clear_at_loop
  rw [hb]
  obtain ⟨⟨v, i⟩, e, hv, hle, hj, hk⟩ := spec_imp_exists (find_spec c.clear place)
  simp only [e, bind_tc_ok]
  dsimp only at hv hle hj hk
  subst hv
  obtain ⟨x, hx, hxp⟩ := h
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hx
  have hi : i.val < c.clear.val.length := by
    by_contra hc
    exact hj k (by omega) (by simp [List.getElem?_eq_getElem hk', hxp])
  have hi' : i < alloc.vec.Vec.len c.clear := by show i.val < (alloc.vec.Vec.len c.clear).val; simpa using hi
  step*
  refine ⟨_, List.getElem_mem hi, ?_, by rw [← __post]; simp [alloc.vec.Vec.deref]⟩
  have := hk hi
  simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
  exact this
theorem read_at_spec (place : Usize) :
    c.read_at place ⦃ s => s.val = ((c.reads.val.find? fun e => e.1 = place).map fun e => e.2.val).getD [] ⦄ := by
  have hb : packed.program.Packed.read_at_loop.body c place = findBody c.reads place := by funext i; rfl
  unfold packed.program.Packed.read_at packed.program.Packed.read_at_loop
  rw [hb]
  obtain ⟨⟨v, i⟩, e, hv, hle, hj, hk⟩ := spec_imp_exists (find_spec c.reads place)
  simp only [e, bind_tc_ok]
  dsimp only at hv hle hj hk
  subst hv
  by_cases hi : i.val < c.reads.val.length
  · have hi' : i < alloc.vec.Vec.len c.reads := by show i.val < (alloc.vec.Vec.len c.reads).val; simpa using hi
    have hfind : (c.reads.val.find? fun e => decide (e.1 = place)) = some (c.reads.val[i.val]'hi) := by
      rw [List.find?_eq_some_iff_getElem]
      have hk' := hk hi
      simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hk'
      refine ⟨by simp only [hk', decide_true], i.val, hi, rfl, fun j hj' => ?_⟩
      have := hj j hj'
      simp only [List.getElem?_eq_getElem (by omega : j < c.reads.val.length), Option.map_some, ne_eq] at this
      simpa using this
    show (if i < c.reads.len then (do
        let (_, v1) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × alloc.vec.Vec field.Fp)) c.reads i
        alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v1)
      else ok (alloc.vec.Vec.new field.Fp)) ⦃ s => _ ⦄
    rw [if_pos hi']
    step*
    rw [fp_vec_clone]
    simp only [spec_ok, hfind, Option.map_some, Option.getD_some]
    rw [← __post]
  · have hi' : ¬ i < alloc.vec.Vec.len c.reads := by show ¬ i.val < (alloc.vec.Vec.len c.reads).val; simpa using hi
    have hfind : (c.reads.val.find? fun e => decide (e.1 = place)) = none := by
      rw [List.find?_eq_none]
      intro x hx hp
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hx
      have := hj j (by omega)
      simp only [List.getElem?_eq_getElem hj', Option.map_some, ne_eq, Option.some.injEq] at this
      exact this (by simpa using hp)
    show (if i < c.reads.len then (do
        let (_, v1) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × alloc.vec.Vec field.Fp)) c.reads i
        alloc.vec.CloneVec.clone field.Fp.Insts.CoreCloneClone v1)
      else ok (alloc.vec.Vec.new field.Fp)) ⦃ s => _ ⦄
    rw [if_neg hi']
    simp [hfind, alloc.vec.Vec.new]
theorem served_spec (h : Is c t seat keeps V vq cov γ n mw ms) (number : U32) :
    packed.program.Packed.impl.served c number ⦃ b => b = decide (number.val < Packed.width t * (mixing t + tied t) ∧ number.val ∈ namedCovers c) ⦄ := by
  have hL := h.layout
  have hs := h.served
  unfold packed.program.Packed.impl.served packed.program.Layout.first_zero
  have hR := room_of_ok h.okT
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  have hW := hR.1
  have hm := hR.2.2.2.2
  simp only [coverCount] at hW
  have hcast : (UScalar.cast UScalarTy.Usize number).val = number.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have hb : number.val < 2 ^ 32 := by scalar_tac
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by
      simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega))
  step*
  · rw [hL.mixing, hL.tied]; omega
  · rw [x_post, hL.mixing, hL.tied, hL.width]; omega
  · have h0 : number1 < i := by assumption
    have hn1 : number1.val = number.val := by rw [number1_post, hcast]
    have hiv : i.val = Packed.width t * (mixing t + tied t) := by rw [i_post, x_post, hL.width, hL.mixing, hL.tied]
    have : number1.val < i.val := h0
    show i1.val < c.served.val.length
    rw [hs.1, i1_post]
    omega
  · have h0 : number1 < i := by assumption
    have hn1 : number1.val = number.val := by rw [number1_post, hcast]
    have hiv : i.val = Packed.width t * (mixing t + tied t) := by rw [i_post, x_post, hL.width, hL.mixing, hL.tied]
    have hlt : number.val < Packed.width t * (mixing t + tied t) := by
      have : number1.val < i.val := h0
      omega
    have hb := hs.2 number.val hlt
    simp only [servedBit] at hb
    have hk : i3.val < 64 := by rw [i3_post]; omega
    have h4 : i4.val = 2 ^ (number.val % 64) := by
      rw [i4_post, Nat.one_shiftLeft, i3_post, hn1]
      exact Nat.mod_eq_of_lt (by have : 2 ^ (number.val % 64) < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega); simpa [U64.size, UScalar.size, U64.numBits, UScalarTy.numBits] using this)
    have hi1 : i1.val = number.val / 64 := by rw [i1_post, hn1]
    have hlen : i1.val < c.served.val.length := by rw [hs.1]; omega
    have h2 : i2 = c.served.val.getD (number.val / 64) 0#u64 := by
      rw [i2_post, ← hi1, List.getD_eq_getElem _ _ hlen]
    have hi5 : i5.val = i2.val &&& 2 ^ (number.val % 64) := by rw [i5_post, and_val64, h4]
    have key : (i5 != 0#u64) = (i2.val.testBit (number.val % 64)) := by
      by_cases e : i5.val = 0
      · have hz : i5 = 0#u64 := UScalar.eq_of_val_eq (by rw [e]; rfl)
        have hf : ¬ (i2.val.testBit (number.val % 64) = true) := fun hbt => (and_pow_ne_zero _ _).2 hbt (hi5 ▸ e)
        simp only [Bool.not_eq_true] at hf
        simp [hz, hf]
      · have hne : i5 ≠ 0#u64 := fun e' => e (by rw [e']; rfl)
        have ht : i2.val.testBit (number.val % 64) = true := (and_pow_ne_zero _ _).1 (hi5 ▸ e)
        simp [hne, ht]
    rw [key, h2, hb]
    simp [namedCovers, hlt]
  · have h0 : ¬ number1 < i := by assumption
    have hn1 : number1.val = number.val := by rw [number1_post, hcast]
    have hiv : i.val = Packed.width t * (mixing t + tied t) := by rw [i_post, x_post, hL.width, hL.mixing, hL.tied]
    have hlt : ¬ number.val < Packed.width t * (mixing t + tied t) := by
      intro hh; apply h0; show number1.val < i.val; omega
    simp [namedCovers, hlt]
end Refine.MoulinMajorityFull.Packed
