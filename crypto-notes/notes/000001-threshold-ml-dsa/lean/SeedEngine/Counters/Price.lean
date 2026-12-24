import SeedEngine.Specified.Statement.Layer
import SeedEngine.Specified.Statement.Whole
import SeedEngine.MoreRings.Proof

/-! # The price of streams that run out, at the caps -/
noncomputable section
namespace SeedEngine.Specified.Enough
open Finset Classical Common
open SeedEngine.Setting (Counts bound)

set_option exponentiation.threshold 512 in
/-- At the caps of `PriceAtSize`, the price in one world of streams of the hash that run out and of keys of pages that meet is under `2⁻¹³² + 2⁻¹⁸³`. -/
theorem layerCost_lt (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (z : Sizes) (N : Counts) (p m : ℕ)
    (digest : Fintype.card E.Dg = 2 ^ 512) (most : z.most ≤ 3) (hη : z.η ≤ 1 / 2 ^ 260)
    (cap : Counts.Capped { N with hashes := N.hashes + p + N.steps } X) (hm : m ≤ 2 ^ 128)
    (first : Y.first.keys ≤ 2) (sets : Fintype.card E.Sets ≤ 2 ^ 31) :
    layerCost Y z N p m < 1 / 2 ^ 132 + 1 / 2 ^ 183 := by
  have calls : N.hashes + p + N.steps + N.steps ≤ 2 ^ 128 :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) cap.1
  have c : ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have c₃ : ((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m ≤ 2 ^ 129 := by
    exact_mod_cast (by omega : N.hashes + p + N.steps + N.steps + m ≤ 2 ^ 129)
  have c₅ : (z.most : ℝ) ≤ 3 := by exact_mod_cast most
  have c₆ : (Y.first.keys : ℝ) ≤ 2 := by exact_mod_cast first
  have c₇ : (Fintype.card E.Sets : ℝ) ≤ 2 ^ 31 := by exact_mod_cast sets
  unfold layerCost
  dsimp only
  rw [digest, Nat.cast_pow 2 512, Nat.cast_ofNat]
  generalize ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ)) = n at c ⊢
  have d₂ : (n : ℝ) * z.η ≤ 2 ^ 128 * (1 / 2 ^ 260) :=
    (mul_le_mul_of_nonneg_left hη (by positivity)).trans (by gcongr)
  have d₄ : 3 * ((1 + Y.first.keys + 3 * z.most * Fintype.card E.Sets : ℝ) *
      (((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m)) ^ 2 / 2 ^ 512 ≤
      3 * ((1 + 2 + 3 * 3 * 2 ^ 31) * 2 ^ 129) ^ 2 / 2 ^ 512 := by gcongr
  have d₅ : (2 : ℝ) ^ 128 * (1 / 2 ^ 260) + 3 * ((1 + 2 + 3 * 3 * 2 ^ 31) * 2 ^ 129) ^ 2 / 2 ^ 512 < 1 / 2 ^ 132 + 1 / 2 ^ 183 := by norm_num
  linarith only [d₂, d₄, d₅]

set_option exponentiation.threshold 512 in
/-- Under the premises of `MoreRings.PriceAtSize`, which those of `PriceAtSize` imply, the printed figure has room for this price once more. -/
theorem price_add (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (l : ℕ) (s : E.Measured l) (r : E.FewRings l X.rowed)
    (z : Sizes) (N : Counts) (p m : ℕ) (hk : z.k = q ^ 11) (hl : z.link ≤ 1) (ha : z.apart ≤ 1) (most : z.most ≤ 3) (hη : z.η ≤ 1 / 2 ^ 260)
    (hδ : E.perStep * m * z.δ ≤ 1 / 2 ^ 129) (cap : Counts.Capped { N with hashes := N.hashes + p + N.steps } X) (hm : m ≤ 2 ^ 128)
    (fresh : Fintype.card Y.Fresh = 2 ^ 512) (first : Y.first.keys ≤ 2) (sets : Fintype.card E.Sets ≤ 2 ^ 31) :
    price Y X z N p m + layerCost Y z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 := by
  have digest : Fintype.card E.Dg = 2 ^ 512 := MoreRings.Proof.digest s
  have one := layerCost_lt E Y X z N p m digest most hη cap hm first sets
  have b : bound X { N with hashes := N.hashes + p + N.steps } z.k z.link < 1 / 2 ^ 120 :=
    hk ▸ (MoreRings.Proof.wholeBound E X l s r).2 _ _ hl cap
  have calls : N.hashes + p + N.steps + N.steps ≤ 2 ^ 128 :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) cap.1
  have c : ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have c₁ : (p : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : p ≤ 2 ^ 128)
  have c₂ : (N.salts : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.2.2.2.1
  have c₄ : (z.apart : ℝ) ≤ 1 := by exact_mod_cast ha
  have split : price Y X z N p m = bound X { N with hashes := N.hashes + p + N.steps } z.k z.link + E.perStep * m * z.δ +
      z.apart * ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ) : ℝ) ^ 2 / 2 ^ 512 +
      N.salts * (p + N.salts) / 2 ^ 512 + 2 * layerCost Y z N p m := by
    unfold price layerCost Setting.readCost
    dsimp only
    rw [digest, fresh, Nat.cast_pow 2 512, Nat.cast_ofNat]
    ring
  rw [split]
  generalize ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ)) = n at c ⊢
  have d₁ : z.apart * (n : ℝ) ^ 2 / 2 ^ 512 ≤ 1 * (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have d₃ : (N.salts : ℝ) * (p + N.salts) / 2 ^ 512 ≤ 2 ^ 128 * (2 ^ 128 + 2 ^ 128) / 2 ^ 512 := by gcongr
  have d₅ : (1 : ℝ) / 2 ^ 129 + 1 * (2 ^ 128) ^ 2 / 2 ^ 512 + 2 ^ 128 * (2 ^ 128 + 2 ^ 128) / 2 ^ 512 +
      3 * (1 / 2 ^ 132 + 1 / 2 ^ 183) ≤ 1 / 2 ^ 128 := by norm_num
  linarith only [b, hδ, one, d₁, d₃, d₅]

end SeedEngine.Specified.Enough
