import Aggregate.Flat.Proof.Digest.Field
import Aggregate.Flat3.Statement.Rounds

/-! # Category 3: the two fields -/

noncomputable section
namespace Aggregate.Flat3
open Polynomial Aggregate.Iop Aggregate.Flat

instance : Fact (Irreducible (X ^ 9 - C 2 : (ZMod 8380417)[X])) :=
  ⟨Inner.nine_irreducible 8380417 2793472 (by norm_num) (by norm_num) (by decide +kernel)⟩
instance : Fact (Irreducible (X ^ 5 - C 2 : (ZMod p)[X])) := ⟨by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_five fun b hb => ?_
  have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow (by norm_num)] at hb; exact absurd hb (by decide)
  have h1 : b ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  rw [show p - 1 = 5 * 439804387328 by norm_num, pow_mul, hb] at h1
  exact absurd h1 (by show (2 : ZMod 2199021936641) ^ 439804387328 ≠ 1; reduce_mod_char; decide)⟩

theorem nine_ok : nine.Ok 8380417 6 :=
  ext_ok (by norm_num) nine rfl rfl (fun _ _ => rfl) (by norm_num) (root_mass (by norm_num)
    (fun w => w.val % 2 ^ 23 + 8191 * (w.val / 2 ^ 32 % 2 ^ 23)) word_mass)
theorem five_ok : five.Ok p 2 :=
  ext_ok (by norm_num) five rfl rfl (fun _ _ => rfl) (by norm_num) (root_mass (by norm_num) Fin.val word_mass_p)
theorem nine_small : nine.ε ≤ 1 / 2 ^ 206 := by norm_num [nine]
theorem five_small : five.ε ≤ 1 / 2 ^ 204 := by norm_num [five]
open Finset Aggregate.Iop.WordReading Aggregate.Iop.Inner in
theorem nine_onto : Function.Surjective nine.read := fun f => by
  have lt (t : ℕ) : nine.coord f t < 2 ^ 23 := (nine_ok.2.1 f t).trans (by norm_num)
  have e (w : Fin 5 → Word) : nine.read w = ∑ t ∈ range 9,
    (((point w (t / 2)).val / 2 ^ (32 * (t % 2)) % 2 ^ 23 : ℕ) : F9) * nine.x ^ t := rfl
  have o : ∑ t ∈ range 9, (nine.coord f t : F9) * nine.x ^ t = f := nine_ok.2.2.1 f
  generalize nine.coord f = c at lt o
  refine ⟨fun i : Fin 5 => ⟨c (2 * i) + 2 ^ 32 * c (2 * i + 1), by
    have := lt (2 * i); have := lt (2 * i + 1); omega⟩, (e _).trans (Eq.trans (sum_congr rfl fun t ht => ?_) o)⟩
  have ht : t < 9 := mem_range.1 ht
  have a := lt (2 * (t / 2))
  have b := lt (2 * (t / 2) + 1)
  simp only [point, dif_pos (show t / 2 < 5 by omega)]
  congr 2
  obtain h | h : t % 2 = 0 ∨ t % 2 = 1 := by omega
  · rw [h, show c t = c (2 * (t / 2)) from congrArg _ (by omega)]; omega
  · rw [h, show c t = c (2 * (t / 2) + 1) from congrArg _ (by omega)]; omega
open Finset Aggregate.Iop.WordReading in
theorem five_onto : Function.Surjective five.read := fun f =>
  ⟨fun t => ⟨five.coord f t, (five_ok.2.1 f t).trans (by norm_num)⟩,
    Eq.trans (Fin.sum_univ_eq_sum_range (fun t => (five.coord f t : G5) * five.x ^ t) 5) (five_ok.2.2.1 f)⟩

end Aggregate.Flat3
