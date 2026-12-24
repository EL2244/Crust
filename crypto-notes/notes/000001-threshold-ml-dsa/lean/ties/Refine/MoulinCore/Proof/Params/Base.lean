import Refine.MoulinCore.Statement.Readings.Signing
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Moulin.Proof
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

@[step] theorem class_lift_spec (c : params.Params) (g : Usize) :
    params.Params.lift c g ⦃ r => r = if 1280 ≤ g.val then at2 c.lifts 1 else at2 c.lifts 0 ⦄ := by
  unfold params.Params.lift params.PART_1
  step*
  all_goals (split_ifs <;> simp_all [at2])

/-- lift and scale read the row. -/
theorem lift_reads {c : params.Params} {k : Moulin.Proof.Class} (h : ClassReads c k) (g : Usize) :
    params.Params.lift c g ⦃ r => r.val = if g.val < 1280 then k.row.lift1 else k.row.lift2 ⦄ := by
  obtain ⟨-, -, h1, h2, -⟩ := h
  refine spec_mono (class_lift_spec c g) ?_
  rintro r rfl
  split_ifs <;> omega

@[step] theorem class_scale_spec (c : params.Params) (b : Usize) :
    params.Params.scale c b ⦃ r => r = if 5 ≤ b.val then at2 c.scales 1 else at2 c.scales 0 ⦄ := by
  unfold params.Params.scale params.PART_1
  step*
  all_goals (split_ifs <;> simp_all [at2])

theorem scale_reads {c : params.Params} {k : Moulin.Proof.Class} (h : ClassReads c k) (b : Usize) :
    params.Params.scale c b ⦃ r => r.val = if b.val < 5 then (k.row.sc1 : ℤ) else k.row.sc2 ⦄ := by
  obtain ⟨h1, h2, -⟩ := h
  refine spec_mono (class_scale_spec c b) ?_
  rintro r rfl
  split_ifs <;> omega

/-- FIPS_SMALL and FIPS_LARGE are the rows for small and for large committees. -/
@[step] theorem fips_small_spec : params.FIPS_SMALL ⦃ c => ClassReads c .c32 ∧ c.id.val = 1 ∧ c.signers.val = 40 ∧ c.key = .Fips204 ⦄ := by
  unfold params.FIPS_SMALL gauss.Gaussian.plus
  step*
  simp [ClassReads, at2, Class.row, *, U64.size, U64.numBits]
@[step] theorem fips_large_spec : params.FIPS_LARGE ⦃ c => ClassReads c .c128 ∧ c.id.val = 2 ∧ c.signers.val = 128 ∧ c.key = .Fips204 ⦄ := by
  unfold params.FIPS_LARGE gauss.Gaussian.plus
  step*
  simp [ClassReads, at2, Class.row, *, U64.size, U64.numBits]

theorem usize_of_u32 {i2 : Usize} {x : U32} (h : i2 = UScalar.cast UScalarTy.Usize x) : i2.val = x.val := by
  rw [h, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hb : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hb)

end Refine.Moulin
