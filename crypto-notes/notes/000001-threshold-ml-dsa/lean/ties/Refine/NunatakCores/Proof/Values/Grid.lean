import Refine.NunatakCores.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Roots.Gamma
/-! # The map γ and the grid -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


@[step] theorem preimage_spec' (x : U32) (h : x.val < q) : values.preimage x ⦃ r => r.val = min (x.val + x.val / 1023) (2 ^ 23 - 1) ⦄ :=
  Roots.preimage_spec x h
@[step] theorem weight_spec (i : Usize) (h : i.val < 23) : values.weight i ⦃ r => r.val = SeedEngine.gammaWeight ⟨i.val, h⟩ ⦄ := by
  have all : ∀ j : Fin 23, SeedEngine.gammaWeight j =
      (if j.val < 10 then 1 <<< j.val % 2 ^ 32 else 1 <<< j.val % 2 ^ 32 - 1 <<< (j.val - 10) % 2 ^ 32) ∧
      1 <<< (j.val - 10) % 2 ^ 32 ≤ 1 <<< j.val % 2 ^ 32 := by decide +kernel
  have s : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  obtain ⟨e, le⟩ := all ⟨i.val, h⟩
  rw [e]
  dsimp only at le ⊢
  unfold values.weight
  split
  · rename_i l
    have l : i.val < 10 := by simpa using l
    step as ⟨r, hr⟩
    rw [hr, if_pos l, s]
  · rename_i l
    have l : ¬ i.val < 10 := by simpa using l
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    rw [s] at ha hb
    rw [hj] at hb
    step as ⟨r, hr⟩
    rw [hr, if_neg l, ha, hb]
theorem remainder_eq (d m : ℕ) : remainder d m = -(((nearest d m * q : ℕ) - (d * 2 ^ (m + 4) : ℕ) : ℤ) / (2 ^ m : ℕ)) := by
  have := Rat.ceil_intCast_div_natCast ((d * 2 ^ (m + 4) : ℕ) - (nearest d m * q : ℕ) : ℤ) (2 ^ m)
  rw [neg_sub] at this
  rw [← this, remainder]
  congr 1
  push_cast
  field_simp
  ring
/-- J q lies within q / 2 of 2^(m + 4) D. -/
theorem nearest_near (d m : ℕ) : 2 * (nearest d m * q) ≤ 2 * (d * 2 ^ (m + 4)) + q ∧ 2 * (d * 2 ^ (m + 4)) + q < 2 * (nearest d m * q) + 2 * q := by
  have e : 2 ^ (m + 5) * d = 2 * (d * 2 ^ (m + 4)) := by ring
  unfold nearest
  rw [e]
  generalize d * 2 ^ (m + 4) = x
  unfold q
  omega
@[step] theorem grid_spec (d : U32) (m : Usize) (h : m.val ≤ 16) :
    values.grid d m ⦃ j r => j.val = nearest d.val m.val ∧ r.val = remainder d.val m.val ⦄ := by
  have s : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have hd : d.val < 2 ^ 32 := by scalar_tac
  have c : (UScalar.cast .U64 d).val = d.val := by scalar_tac
  have cq : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]
  have p4 : d.val * 2 ^ (m.val + 4) ≤ 2 ^ 32 * 2 ^ 20 := Nat.mul_le_mul hd.le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have near := nearest_near d.val m.val
  unfold q at near
  unfold values.grid
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast .U64 d = d1 at c
  generalize UScalar.cast .U64 mldsa.ring.Q = q1 at cq
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = 2 * (d.val * 2 ^ (m.val + 4)) := by
    rw [h1, hi, c, s, Nat.shiftLeft_eq, show d.val * 2 ^ (m.val + 5) = 2 * (d.val * 2 ^ (m.val + 4)) by ring]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨j, hj⟩
  have ej : j.val = nearest d.val m.val := by
    rw [hj, h2, h3, e1, cq, nearest, show 2 ^ (m.val + 5) * d.val = 2 * (d.val * 2 ^ (m.val + 4)) by ring]
  step as ⟨i5, h5⟩
  have e5 : i5.val = nearest d.val m.val * 8380417 := by rw [h5, ej, cq]
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e8 : i8.val = d.val * 2 ^ (m.val + 4) := by
    rw [h8, h7, c, s, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have signed : ∀ x : U64, x.val < 2 ^ 62 → (UScalar.hcast .I64 x).val = x.val := fun x hx => by
    rw [UScalar.hcast_val_eq]; simp only [IScalarTy.I64_numBits_eq, Int.bmod_def]; split_ifs <;> omega
  have e6 := signed i5 (by omega)
  have e9 := signed i8 (by omega)
  generalize UScalar.hcast .I64 i5 = i6 at e6
  generalize UScalar.hcast .I64 i8 = i9 at e9
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  rw [Int.shiftRight_eq_div_pow] at h11
  have b11 : -2 ^ 24 ≤ i11.val := by
    rw [h11]
    have : (0 : ℤ) < (2 ^ m.val : ℕ) := by positivity
    refine Int.le_ediv_of_mul_le this ?_
    nlinarith
  step as ⟨i12, h12⟩
  refine ⟨?_, ?_⟩
  · rw [UScalar.cast_val_eq, ej]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  · rw [remainder_eq, h12, h11, h10, e6, e9, e5, e8]
theorem remainder_le (d m : ℕ) : |remainder d m| ≤ 2 ^ 23 := by
  have near := nearest_near d m
  rw [remainder_eq, abs_neg]
  refine (Int.abs_ediv_le_abs ..).trans ?_
  unfold q at *
  rw [abs_le]; omega

end Refine.NunatakCores.Proof
