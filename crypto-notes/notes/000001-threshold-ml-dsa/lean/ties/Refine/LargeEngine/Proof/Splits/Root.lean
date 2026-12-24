import Refine.LargeEngine.Proof.Splits.Packed
import Refine.LargeEngine.Proof.Splits.Words
import Refine.LargeEngine.Proof.Chk
import Refine.SeedEngine.Proof.Images
/-! # The table holds in the check rings -/
noncomputable section
namespace Refine.LargeEngine.Proof.Splits
open Aeneas Aeneas.Std Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)

def zetaAt (i : ℕ) : ℕ := zetaWords.getD i 0
/-- Entry c of row i of the table. -/
def entry (c i : ℕ) : ℕ := (nats (poly.MINIMAL.val[i]!).val).getD c 0

theorem low_check : (Nat.ofBits fun c : Fin 256 => (zetaAt c).testBit 0) = Rings.zetaBits 8 := by decide +kernel
theorem root_check : (horner (pack zetaAt 256) 9 fun c => pack (fun _ => ((283 : ℕ).testBit c).toNat) 1).1 = 0 := by decide +kernel
theorem table_check : (fold (plus (horner (pack zetaAt 256) 8 fun c => pack (entry c) 32)
    (pack (fun i => if i = 32 then 2 ^ 64 - 1 else 0) 33))).1 = 0 := by decide +kernel

theorem zeta_words : along (genL 64) 256 zetaAt = zetaL 8 64 := by
  have two : (2 : Lam 64) ^ 64 = 0 := two_pow_L le_rfl
  refine eq_zetaL eight (by norm_num) ?_ (by rw [redL_along, low_check, Rings.zeta_root_eq eight])
  have := (rep_horner two (root_L 64) (rep_pack two zetaAt 256) 9 _ _ fun c => rep_pack two _ 1).zero root_check
  generalize along (genL 64) 256 zetaAt = y at this
  rw [← this, modulusE_eq eight, if_pos rfl]
  simp [along, sum_range_succ, Nat.testBit]
  ring

theorem table_wide : genL 64 ^ 32 = ∑ c ∈ range 8, along (genL 64) 32 (entry c) * zetaL 8 64 ^ c := by
  have two : (2 : Lam 64) ^ 64 = 0 := two_pow_L le_rfl
  have := (((rep_horner two (root_L 64) (rep_pack two zetaAt 256) 8 _ _ fun c => rep_pack two (entry c) 32).plus
    (rep_pack two _ 33)).fold two (root_L 64)).zero table_check
  have top : along (genL 64) 33 (fun i => if i = 32 then 2 ^ 64 - 1 else 0) = -1 * genL 64 ^ 32 := by
    rw [along, sum_eq_single 32 (fun i _ ne => by rw [if_neg ne, Nat.cast_zero, zero_mul]) (by simp), if_pos rfl, cast_top two]
  rw [zeta_words, top] at this
  linear_combination -this

theorem table_map {R : Type} [CommRing R] (φ : Lam 64 →+* R) {x z : R} (hx : φ (genL 64) = x) (hz : φ (zetaL 8 64) = z) :
    x ^ 32 = ∑ c ∈ range 8, along x 32 (entry c) * z ^ c := by
  have := congrArg φ table_wide
  simpa only [map_pow, map_sum, map_mul, along_map, hx, hz] using this

theorem table_holds {ρ : Ring} (q : ρ ≠ .Q) (h : ρ ≠ .Huge) : ex ρ ^ 32 = ∑ c ∈ range 8, along (ex ρ) 32 (entry c) * rootOf ρ ^ c := by
  cases ρ
  · exact table_map (redL (by norm_num)) (redL_gen _) (zetaL_spec eight _).2
  · exact table_map (SeedEngine.Proof.down (by norm_num)) (down_gen _) (down_zeta eight (by norm_num) _)
  · exact table_wide
  · exact absurd rfl q
  · exact absurd rfl h

end Refine.LargeEngine.Proof.Splits
