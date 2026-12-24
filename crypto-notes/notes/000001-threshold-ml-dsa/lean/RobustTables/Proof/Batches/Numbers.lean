import RobustTables.Statement.Batches.Translator

/-! # The terms for batches in numbers -/
noncomputable section
namespace RobustTables.Batch
open Common Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open MoulinCores (bits)
open scoped ENNReal
namespace Numbers
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : Rules F C C') (E : Extra (F.setting C C'))

theorem b (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := by
  rw [MoulinCores.bits, Real.rpow_neg two_pos.le, one_div, ← Real.rpow_natCast]; rfl
theorem toReal_terms (a c d t k S Z D : ℕ) (hk : k ≠ 0) (hS : S ≠ 0) (hZ : Z ≠ 0) (hD : D ≠ 0) :
    ((a / k + c / S + d ^ 2 / D + t * (1 / Z + 1 / D) : ℝ≥0∞)).toReal = a / k + c / S + d ^ 2 / D + t * (1 / Z + 1 / D) := by
  have hk : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hS : (S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hS
  have hZ : (Z : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hZ
  have hD : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hD
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_one]
omit X E in
theorem sum_rings {β : Type} [AddCommMonoid β] (f : (F.setting C C').Rg → β) : ∑ c, f c = f .two + f (.more false) + f (.more true) := by
  rw [← sum_subset (subset_univ {.two, .more false, .more true}) (by rintro (_ | m | _ | _) _ h <;> first | exact m.elim | simp at h),
    sum_insert (by simp), sum_pair (by simp), add_assoc]
/-- The error, term by term. -/
theorem error_eq (one : 1 ≤ E.least) (h m : ℕ) : error X E h m =
    3 * ((p.N + 3) * (h + 6 * m) + m) ^ 2 / Fintype.card F.Dg + (h + 6 * m) * (14 * (1 / residues F.R.K + 1 / residues F.words.check.Λ + 1 / residues F.small.check.Λ)) +
    (m / E.least + (h + p.N * m) / Fintype.card E.Salt + (h + p.N * m + 2 * m + (p.N + 1) * (h + m) + m) ^ 2 / Fintype.card F.Dg +
      (h + p.N * m) * (1 / Fintype.card E.Seed + 1 / Fintype.card F.Dg)) := by
  have p0 : parts 0 = 0 := by decide
  have s := sum_rings (F := F) (C := C) (C' := C') (β := ℝ)
  have t := toReal_terms m (h + p.N * m) (h + p.N * m + (m + m) + (p.N + 1) * (h + m) + m) (h + p.N * m) E.least _ _ _ (by omega)
    (Fintype.card_ne_zero (α := E.Salt)) (Fintype.card_ne_zero (α := E.Seed)) (Fintype.card_ne_zero (α := F.Dg))
  simp only [error, Extra.bound, Setting.bound, RobustTools.Committing.bound, RobustTools.Locking.bound, RobustTools.Committing.all, RobustTools.Committing.tries,
    Extra.Counts.engine, Counts.all, Counts.calls, Profile.perCall, Rules.profile, p0, s, Fintype.card_fin, t]
  push_cast
  ring

variable {X E}
set_option exponentiation.threshold 1100
/-- The error is under `46 · 2^-128`. -/
theorem error_lt (hN : p.N ≤ 25) (hD : 2 ^ 512 ≤ Fintype.card F.Dg) (hS : 2 ^ 256 ≤ Fintype.card E.Salt) (hZ : 2 ^ 256 ≤ Fintype.card E.Seed)
    (hk : 2 ^ 256 ≤ E.least) (hr : ∀ c, 2 ^ 256 ≤ residues ((F.setting C C').ring c).Λ) {h m : ℕ} (hh : h ≤ 2 ^ 128) (hm : m ≤ 2 ^ 120) :
    error X E h m < 46 / 2 ^ 128 := by
  have N : (p.N : ℝ) ≤ 25 := by exact_mod_cast hN
  have D : (2 : ℝ) ^ 512 ≤ Fintype.card F.Dg := by exact_mod_cast hD
  have S : (2 : ℝ) ^ 256 ≤ Fintype.card E.Salt := by exact_mod_cast hS
  have Z : (2 : ℝ) ^ 256 ≤ Fintype.card E.Seed := by exact_mod_cast hZ
  have k : (2 : ℝ) ^ 256 ≤ E.least := by exact_mod_cast hk
  have K : (2 : ℝ) ^ 256 ≤ residues F.R.K := by exact_mod_cast hr .two
  have L : (2 : ℝ) ^ 256 ≤ residues F.words.check.Λ := by exact_mod_cast hr (.more false)
  have L' : (2 : ℝ) ^ 256 ≤ residues F.small.check.Λ := by exact_mod_cast hr (.more true)
  have x : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have y : (m : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hm
  rw [error_eq X E (Nat.one_le_two_pow.trans hk)]
  calc _ ≤ (3 : ℝ) * ((25 + 3) * (2 ^ 128 + 6 * 2 ^ 120) + 2 ^ 120) ^ 2 / 2 ^ 512 + (2 ^ 128 + 6 * 2 ^ 120) * (14 * (1 / 2 ^ 256 + 1 / 2 ^ 256 + 1 / 2 ^ 256)) +
        (2 ^ 120 / 2 ^ 256 + (2 ^ 128 + 25 * 2 ^ 120) / 2 ^ 256 + (2 ^ 128 + 25 * 2 ^ 120 + 2 * 2 ^ 120 + (25 + 1) * (2 ^ 128 + 2 ^ 120) + 2 ^ 120) ^ 2 / 2 ^ 512 +
          (2 ^ 128 + 25 * 2 ^ 120) * (1 / 2 ^ 256 + 1 / 2 ^ 512)) := by gcongr
    _ < _ := by norm_num
end Numbers
open Numbers

set_option exponentiation.threshold 600 in
theorem batchNumbers : BatchNumbers := by
  intro p F C C' E X h' h'' m b' a hN hD hS hZ hk hr hh' hh'' hm ha hb
  have e := error_lt (X := X) hN hD.ge hS hZ hk hr hh'' hm
  have x : (h' : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh'
  have n : 3 * (h' + (p.N + 1) * a) + 34 * (2 * m + 3 * F.most * b') ≤ 2 ^ 130 := by
    have := Nat.mul_le_mul (show p.N + 1 ≤ 26 by omega) (ha.trans hm)
    rw [mul_assoc 3 F.most]; omega
  have y : ((3 * (h' + (p.N + 1) * a) + 34 * (2 * m + 3 * F.most * b') : ℕ) : ℝ) ≤ 2 ^ 130 := by exact_mod_cast n
  rw [b 256, b 122, b 126]
  exact ⟨by nlinarith, (mul_le_mul_of_nonneg_right y (by positivity)).trans_eq (by norm_num)⟩

end RobustTables.Batch
