import Refine.RimeEarned.Proof.Base
import Refine.Mldsa.Proof.Basic
/-! # Conversions and wrapping steps on small words -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Word
theorem of_u8 (y : U8) : lift (core.convert.num.FromUsizeU8.from y) ⦃ j => j.val = y.val ⦄ := (spec_ok _).2 (by simp)
theorem of_u32 (y : U32) : lift (core.convert.num.FromU64U32.from y) ⦃ j => j.val = y.val ⦄ := (spec_ok _).2 (by simp)
theorem of_i16 (y : I16) : lift (core.convert.num.FromI32I16.from y) ⦃ j => j.val = y.val ⦄ := (spec_ok _).2 (by simp)
theorem size_of_bool (b : Bool) : lift (core.convert.num.FromUsizeBool.from b) ⦃ j => j.val = if b then 1 else 0 ⦄ :=
  (spec_ok _).2 (by cases b <;> simp [core.convert.num.FromUsizeBool.from])
theorem i16_of_bool (b : Bool) : lift (core.convert.num.FromI16Bool.from b) ⦃ j => j.val = if b then 1 else 0 ⦄ :=
  (spec_ok _).2 (by cases b <;> simp [core.convert.num.FromI16Bool.from])
theorem add16 (a b : I16) (h : |a.val + b.val| < 2 ^ 15) : lift (core.num.I16.wrapping_add a b) ⦃ r => r.val = a.val + b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I16.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem sub16 (a b : I16) (h : |a.val - b.val| < 2 ^ 15) : lift (core.num.I16.wrapping_sub a b) ⦃ r => r.val = a.val - b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I16.wrapping_sub, IScalar.wrapping_sub_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem mul16 (a b : I16) (h : |a.val * b.val| < 2 ^ 15) : lift (core.num.I16.wrapping_mul a b) ⦃ r => r.val = a.val * b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I16.wrapping_mul, IScalar.wrapping_mul_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem add32 (a b : I32) (h : |a.val + b.val| < 2 ^ 31) : lift (core.num.I32.wrapping_add a b) ⦃ r => r.val = a.val + b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I32.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem sub32 (a b : I32) (h : |a.val - b.val| < 2 ^ 31) : lift (core.num.I32.wrapping_sub a b) ⦃ r => r.val = a.val - b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem mul32 (a b : I32) (h : |a.val * b.val| < 2 ^ 31) : lift (core.num.I32.wrapping_mul a b) ⦃ r => r.val = a.val * b.val ⦄ := by
  refine (spec_ok _).2 ?_
  simp only [core.num.I32.wrapping_mul, IScalar.wrapping_mul_val_eq, IScalarTy.numBits]
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem abs32 (a : I32) : core.num.I32.unsigned_abs a ⦃ r => r.val = a.val.natAbs ⦄ := by
  unfold core.num.I32.unsigned_abs
  rw [spec_ok]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
theorem repeat_at {T : Type} [Inhabited T] (n : Usize) (v : T) {k : ℕ} (h : k < n.val) : (Array.repeat n v).val[k]! = v := by
  rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos h]; rfl
end Word
/-! ## Lists of words, place by place -/
theorem natsAre_iff {ty} {n} {l : List (UScalar ty)} {f} : NatsAre n l f ↔ l.length = n ∧ ∀ j < n, (l[j]!).val = f j := by
  unfold NatsAre nats
  refine ⟨fun h => ?_, fun ⟨hl, h⟩ => List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun j hj => ?_⟩
    have := congrArg (·[j]?) h
    simpa [List.getElem?_eq_getElem (hl ▸ hj : j < l.length), List.getElem?_range hj, getElem!_pos l j (hl ▸ hj)] using this
  · simp only [List.length_map] at h1
    simpa [getElem!_pos l j h1] using h j (hl ▸ h1)
theorem intsAre_iff {ty} {n} {l : List (IScalar ty)} {f} : IntsAre' n l f ↔ l.length = n ∧ ∀ j < n, (l[j]!).val = f j := by
  unfold IntsAre' ints
  refine ⟨fun h => ?_, fun ⟨hl, h⟩ => List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
  · have hl : l.length = n := by simpa using congrArg List.length h
    refine ⟨hl, fun j hj => ?_⟩
    have := congrArg (·[j]?) h
    simpa [List.getElem?_eq_getElem (hl ▸ hj : j < l.length), List.getElem?_range hj, getElem!_pos l j (hl ▸ hj)] using this
  · simp only [List.length_map] at h1
    simpa [getElem!_pos l j h1] using h j (hl ▸ h1)
end Refine.RimeEarned
