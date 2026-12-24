import Refine.SeedEngine.Proof.Roots.Base
import Refine.SeedEngine.Statement.Roots
import Rust.SeedEngine.Funs.Link
/-! # The larger preimage and the weights of γ -/
noncomputable section
namespace Refine.SeedEngine.Proof.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine

theorem preimage_spec (x : U32) (h : x.val < q) : link.preimage x ⦃ r => r.val = min (x.val + x.val / 1023) (2 ^ 23 - 1) ⦄ := by
  have h : x.val < 8380417 := h
  unfold link.preimage
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have c : (UScalar.cast .U64 x).val = x.val := by scalar_tac
  have hi : i.val = x.val / 1023 := by
    rw [hi, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, c, Nat.shiftRight_eq_div_pow]
    show x.val * 8396809 % 18446744073709551616 / 2 ^ 33 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have c' : (UScalar.cast .U32 i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  have hb : (core.num.U32.wrapping_add x (UScalar.cast .U32 i)).val = x.val + x.val / 1023 := by
    rw [core.num.U32.wrapping_add_val_eq, Refine.Mldsa.size32, c', hi]; omega
  generalize core.num.U32.wrapping_add x (UScalar.cast .U32 i) = b at hb
  step as ⟨j, hj⟩
  have hj : j.val = b.val / 2 ^ 23 := by rw [hj, Nat.shiftRight_eq_div_pow]
  rw [core.num.U32.wrapping_sub_val_eq, Refine.Mldsa.size32]
  omega

theorem gamma_weight_spec (i : Usize) (h : i.val < 23) :
    link.gamma_weight i ⦃ r => r.val = SeedEngine.gammaWeight ⟨i.val, h⟩ ⦄ := by
  have all : ∀ j : Fin 23, SeedEngine.gammaWeight j =
      if j.val < 10 then 1 <<< j.val % 2 ^ 32 else 1023 <<< (j.val - 10) % 2 ^ 32 := by decide +kernel
  have s : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [all]
  unfold link.gamma_weight
  split
  · rename_i l
    have l : i.val < 10 := by simpa using l
    step as ⟨r, hr⟩
    rw [hr, if_pos l, s]
  · rename_i l
    have l : ¬ i.val < 10 := by simpa using l
    step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    rw [hr, if_neg l, s, hj]

theorem gammaCalls : GammaCalls :=
  ⟨fun x h => spec_mono (preimage_spec x h) fun r e => ⟨e, fun n i => by rw [e, isQ_val (isQ_self h)]⟩, gamma_weight_spec⟩

end Refine.SeedEngine.Proof.Roots
