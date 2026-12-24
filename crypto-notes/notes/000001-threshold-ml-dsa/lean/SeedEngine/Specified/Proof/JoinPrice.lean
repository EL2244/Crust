import SeedEngine.Specified.Statement.Whole
import SeedEngine.Proof.HonestFigures
/-! The price at the sizes of the specification. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Classical Common
open SeedEngine.Setting (Counts bound)

set_option exponentiation.threshold 512 in
/-- The price from the engine's bound. -/
theorem price_lt (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (z : Sizes) (N : Counts) (p m : ℕ) (digest : Fintype.card E.Dg = 2 ^ 512)
    (b : bound X { N with hashes := N.hashes + p + N.steps } z.k z.link < 1 / 2 ^ 120) (ha : z.apart ≤ 1) (most : z.most ≤ 3)
    (hη : z.η ≤ 1 / 2 ^ 260) (hδ : E.perStep * m * z.δ ≤ 1 / 2 ^ 129) (cap : Counts.Capped { N with hashes := N.hashes + p + N.steps } X)
    (hm : m ≤ 2 ^ 128) (fresh : Fintype.card Y.Fresh = 2 ^ 512) (first : Y.first.keys ≤ 2) (sets : Fintype.card E.Sets ≤ 2 ^ 31) :
    price Y X z N p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 := by
  have calls : N.hashes + p + N.steps + N.steps ≤ 2 ^ 128 :=
    le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) cap.1
  have c : ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.1
  have c₁ : (p : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (by omega : p ≤ 2 ^ 128)
  have c₂ : (N.salts : ℝ) ≤ 2 ^ 128 := by exact_mod_cast cap.2.2.2.1
  have c₃ : ((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m ≤ 2 ^ 129 := by
    exact_mod_cast (by omega : N.hashes + p + N.steps + N.steps + m ≤ 2 ^ 129)
  have c₄ : (z.apart : ℝ) ≤ 1 := by exact_mod_cast ha
  have c₅ : (z.most : ℝ) ≤ 3 := by exact_mod_cast most
  have c₆ : (Y.first.keys : ℝ) ≤ 2 := by exact_mod_cast first
  have c₇ : (Fintype.card E.Sets : ℝ) ≤ 2 ^ 31 := by exact_mod_cast sets
  unfold price Setting.readCost
  dsimp only
  rw [digest, fresh, Nat.cast_pow 2 512, Nat.cast_ofNat]
  generalize ((Counts.calls { N with hashes := N.hashes + p + N.steps } E : ℕ)) = n at c ⊢
  have d₁ : z.apart * (n : ℝ) ^ 2 / 2 ^ 512 ≤ 1 * (2 ^ 128) ^ 2 / 2 ^ 512 := by gcongr
  have d₂ : 2 * (n : ℝ) * z.η ≤ 2 * 2 ^ 128 * (1 / 2 ^ 260) :=
    (mul_le_mul_of_nonneg_left hη (by positivity)).trans (by gcongr)
  have d₃ : (N.salts : ℝ) * (p + N.salts) / 2 ^ 512 ≤ 2 ^ 128 * (2 ^ 128 + 2 ^ 128) / 2 ^ 512 := by gcongr
  have d₄ : 6 * ((1 + Y.first.keys + 3 * z.most * Fintype.card E.Sets : ℝ) *
      (((N.hashes + p + N.steps : ℕ) : ℝ) + N.steps + m)) ^ 2 / 2 ^ 512 ≤
      6 * ((1 + 2 + 3 * 3 * 2 ^ 31) * 2 ^ 129) ^ 2 / 2 ^ 512 := by gcongr
  have d₅ : (1 : ℝ) / 2 ^ 129 + 1 * (2 ^ 128) ^ 2 / 2 ^ 512 + 2 * 2 ^ 128 * (1 / 2 ^ 260) + 2 ^ 128 * (2 ^ 128 + 2 ^ 128) / 2 ^ 512 +
      6 * ((1 + 2 + 3 * 3 * 2 ^ 31) * 2 ^ 129) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 128 := by norm_num
  linarith only [b, hδ, d₁, d₂, d₃, d₄, d₅]

set_option exponentiation.threshold 512 in
theorem priceAtSize : PriceAtSize := by
  intro E _ Y X l s r z N p m hk hl ha most hη hδ cap hm fresh first sets
  have digest : Fintype.card E.Dg = 2 ^ 512 := s.elim (·.digest) (·.digest)
  have b : bound X { N with hashes := N.hashes + p + N.steps } z.k z.link < 1 / 2 ^ 120 := by
    rw [hk]
    rcases s with s | s
    · exact SeedEngine.Proof.wholeBound E X l s r _ z.link hl cap
    · refine lt_of_le_of_lt ?_ (SeedEngine.Proof.whole_paired s r cap)
      have : 0 ≤ E.perLink := by unfold Setting.perLink; positivity
      unfold bound
      gcongr
  exact price_lt E Y X z N p m digest b ha most hη hδ cap hm fresh first sets

end SeedEngine.Specified.Proof
