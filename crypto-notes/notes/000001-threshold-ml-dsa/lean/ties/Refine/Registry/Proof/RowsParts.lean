import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Circuit.Statement.Fidelity.Value
import Digest.Ring
import Refine.Mldsa.Proof.Parts
import Refine.Registry.Proof.Base
import Rust.Registry.Funs.Rows

/-! # The rows of one index: its key's rows and its matrix's residues -/

noncomputable section
namespace Refine.Registry
open Aeneas Aeneas.Std Aeneas.Std.WP Result aggregate_registry ControlFlow Rust

abbrev Row32 := Array U32 256#usize
abbrev q0 : ℕ := 8380417
abbrev q1 : ℕ := 8257537

theorem negated_spec (t1 : Row32) (h : ∀ u < 256, t1.val[u]!.val < 1024) :
    rows.negated t1 ⦃ r => ∀ u < 256, r.val[u]!.val < q0 ∧
      (r.val[u]!.val : ZMod q0) = -(2 ^ 13 * (t1.val[u]!.val : ZMod q0)) ⦄ := by
  unfold rows.negated rows.negated_loop
  refine Base.range_loop _ 256#usize (fun k (r : Row32) => ∀ u < 256, u < k → r.val[u]!.val < q0 ∧
      (r.val[u]!.val : ZMod q0) = -(2 ^ 13 * (t1.val[u]!.val : ZMod q0))) _ ?_ ?_ 0#usize _ (by simp)
    (fun u _ h => by simp at h)
  · intro k it it' s hi hI hx
    simp only [rows.negated_loop.body, hx, bind_tc_ok]
    have hq : code.Q0 = 8380417#u64 := by simp [code.Q0]
    have ht := h k.val (by scalar_tac)
    step*
    step with Base.from_u32_spec as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have e2 : i2.val = i.val * 2 ^ 13 := by
      rw [h2, Nat.shiftLeft_eq, h1, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; scalar_tac)]
    rw [hq]
    have hi1024 : i.val < 1024 := by rw [i_post, ← getElem!_pos t1.val _ (by scalar_tac)]; exact ht
    have hle : i2.val ≤ (8380417#u64).val := by rw [e2]; simp; omega
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun u hu hu' => ?_⟩
    rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
    by_cases e : u = k.val
    · subst e
      rw [if_pos rfl]
      have v5 : i5.val = (8380417 - i.val * 2 ^ 13) % 8380417 := by
        rw [h5, UScalar.cast_val_eq, h4, h3, e2]; simp; scalar_tac
      refine ⟨by rw [v5]; exact Nat.mod_lt _ (by norm_num), ?_⟩
      rw [v5, ZMod.natCast_mod, Nat.cast_sub (by scalar_tac), i_post, getElem!_pos t1.val _ (by scalar_tac)]
      push_cast
      simp
      ring
    · rw [if_neg e]
      exact hI u hu (by omega)
  · intro it it' s hI hx
    simp only [rows.negated_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun u hu => hI u hu hu⟩

theorem half_bytes_spec (tr : Array U8 64#usize) :
    rows.half_bytes tr ⦃ r => ∀ u < 256, r.val[u]!.val = if u < 128 then tr.val[u / 2]!.val >>> (4 * (u % 2)) % 16 else 0 ⦄ := by
  unfold rows.half_bytes rows.half_bytes_loop
  refine Base.range_loop _ 128#usize (fun k (r : Row32) => ∀ u < 256,
      r.val[u]!.val = if u < k then tr.val[u / 2]!.val >>> (4 * (u % 2)) % 16 else 0) _ ?_ ?_ 0#usize _ (by scalar_tac)
    (fun u hu => by rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hu), List.getElem_replicate, if_neg (by simp)]; rfl)
  · intro k it it' s hi hI hx
    simp only [rows.half_bytes_loop.body, hx, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    step as ⟨m4, hm4⟩
    have hs : m4.val < 8 := by scalar_tac
    refine spec_bind (UScalar.ShiftRight_spec b m4 (by simpa using hs)) fun b4 hb4 => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    have hv : (core.convert.num.FromU32U8.from (b4 &&& 15#u8)).val = b4.val % 16 := by
      have e1 : (core.convert.num.FromU32U8.from (b4 &&& 15#u8)).val = (b4 &&& 15#u8).val := by
        simp only [core.convert.num.FromU32U8.from]
        show ((b4 &&& 15#u8).bv.setWidth 32).toNat = (b4 &&& 15#u8).bv.toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ((b4 &&& 15#u8).bv.isLt.trans_le (by decide))]
      rw [e1, show (b4 &&& 15#u8).val = b4.val &&& 15 from BitVec.toNat_and _ _]
      exact Nat.and_two_pow_sub_one_eq_mod _ 4
    refine ⟨_, rfl, fun u hu => ?_⟩
    rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
    by_cases e : u = k.val
    · subst e
      rw [if_pos rfl, if_pos (by omega), hv, hb4.1, hb, hm4, hm, ← getElem!_pos tr.val j.val (by scalar_tac), hj]
    · rw [if_neg e, hI u hu]
      by_cases f : u < k.val
      · rw [if_pos f, if_pos (by omega)]
      · rw [if_neg f, if_neg (by omega)]
  · intro it it' s hI hx
    simp only [rows.half_bytes_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

theorem residues_spec (Q : U64) (entry : Array U64 256#usize) (hQ : 0 < Q.val) (hQ' : Q.val ≤ 2 ^ 32) :
    rows.residues Q entry ⦃ r => ∀ u < 256, r.val[u]!.val = entry.val[u]!.val % Q.val ⦄ := by
  unfold rows.residues rows.residues_loop
  refine Base.range_loop _ 256#usize (fun k (r : Row32) => ∀ u < 256, u < k →
      r.val[u]!.val = entry.val[u]!.val % Q.val) _ ?_ ?_ 0#usize _ (by simp) (fun u _ h => by simp at h)
  · intro k it it' s hi hI hx
    simp only [rows.residues_loop.body, hx, bind_tc_ok]
    step as ⟨x, hx'⟩
    step as ⟨m, hm⟩
    step as ⟨c, hc⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun u hu hu' => ?_⟩
    rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
    by_cases e : u = k.val
    · subst e
      have hxk : x = entry.val[k.val]! := by rw [hx', getElem!_pos entry.val _ (by scalar_tac)]
      rw [if_pos rfl, hc, UScalar.cast_val_eq, hm, hxk, Nat.mod_eq_of_lt]
      exact lt_of_lt_of_le (Nat.mod_lt _ hQ) (by simpa using hQ')
    · rw [if_neg e]
      exact hI u hu (by omega)
  · intro it it' s hI hx
    simp only [rows.residues_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, fun u hu => hI u hu hu⟩

theorem absent_loop_spec :
    rows.absent_loop ⟨0#usize, 128#usize⟩ (Array.repeat 256#usize 0#u32) ⦃ r =>
      ∀ u < 256, r.val[u]!.val = if u < 128 then 16 else 0 ⦄ := by
  unfold rows.absent_loop
  refine Base.range_loop _ 128#usize (fun k (r : Row32) => ∀ u < 256,
      r.val[u]!.val = if u < k then 16 else 0) _ ?_ ?_ 0#usize _ (by scalar_tac)
    (fun u hu => by rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hu), List.getElem_replicate, if_neg (by simp)]; rfl)
  · intro k it it' s hi hI hx
    simp only [rows.absent_loop.body, hx, bind_tc_ok]
    step as ⟨a, ha⟩
    refine ⟨_, rfl, fun u hu => ?_⟩
    rw [ha, Base.set_get _ _ _ _ (by scalar_tac)]
    by_cases e : u = k.val
    · subst e; rw [if_pos rfl, if_pos (by omega)]; rfl
    · rw [if_neg e, hI u hu]
      by_cases f : u < k.val
      · rw [if_pos f, if_pos (by omega)]
      · rw [if_neg f, if_neg (by omega)]
  · intro it it' s hI hx
    simp only [rows.absent_loop.body, hx, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

end Refine.Registry
