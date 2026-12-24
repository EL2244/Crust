import Refine.SeedEngine.Statement.Galois
/-! # Stars under ring maps -/
namespace Refine.SeedEngine.Polys.Ring
open Finset
variable {R : Type} [CommRing R]

theorem starAt_map {S : Type} [CommRing S] (g : R →+* S) (p : ℕ) (u v : ℕ → R) (a b : ℕ) :
    g (starAt p u v a b) = starAt p (fun i => g (u i)) (fun i => g (v i)) a b := by
  simp only [starAt, map_sum, map_mul, apply_ite g, map_one, map_neg]
theorem star_index {p G g l b : ℕ} (hg : g < G) (hl : l < p) : 256 * (p * g + l) + b % 256 < 256 * (p * G) := by
  have := Nat.mod_lt b (show 0 < 256 by norm_num)
  have : p * (g + 1) ≤ p * G := Nat.mul_le_mul_left _ hg
  rw [Nat.mul_succ] at this; omega
theorem starAt_congr {p G g : ℕ} (hg : g < G) {u u' v v' : ℕ → R} (hu : ∀ i < 256 * (p * G), u i = u' i) (hv : ∀ i < 256 * p, v i = v' i) (a : ℕ) :
    starAt p u v g a = starAt p u' v' g a :=
  sum_congr rfl fun l hl => sum_congr rfl fun b hb => by
    have h1 := mem_range.1 hl; have := mem_range.1 hb
    rw [hu _ (star_index hg h1), hv _ (by omega)]

end Refine.SeedEngine.Polys.Ring
