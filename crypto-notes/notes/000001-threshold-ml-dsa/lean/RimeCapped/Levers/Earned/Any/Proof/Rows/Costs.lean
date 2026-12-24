import RimeCapped.Levers.Earned.Any.Proof.Rows.CheckCosts
import RimeCapped.Levers.Proof.Prices.Costs
import RimeCapped.Levers.Proof.Share.Main
/-! # The clipped mass and Λ/a at row 5 -/
namespace RimeCapped.Levers.Earned.AnySet.Rows
open Real Finset RimeCapped.Num
open Levers.Any
open RimeCapped.Rows (Setting real_le_up by_parts en_le e1_le)
open RimeCapped.Any.Rows (Covers collect collect_sound total_sound psiUp le_psiUp)
open Earned.Rows (eps_small narrow)
open Levers.Rows (offers_nonneg)
open Levers.Any.Rows (loss_le psi_le)

theorem level_le_squareUp (r : Ints) (t : Programs r) (z : ℕ) : (r.row t).level z ≤ √(squareUp r z) := by
  show (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) ≤ _
  unfold squareUp
  split_ifs
  · have a := sqrt_le_sqrtUp ((r.lv + z * r.dl) / 2 ^ 24)
    have b := sqrt_le_sqrtUp r.rounding
    push_cast at a ⊢
    rw [sqrt_sq (add_nonneg ((sqrt_nonneg _).trans a) ((sqrt_nonneg _).trans b))]
    exact add_le_add a b
  · push_cast; exact le_rfl
theorem level_eq_squareUp (r : Ints) (t : Programs r) {z : ℕ} (h : r.counts.length ≤ z) : (r.row t).level z = √(squareUp r z) := by
  show (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) = _
  rw [squareUp, if_neg h.not_gt, if_neg h.not_gt]; push_cast; rfl
theorem level_nonneg (r : Ints) (t : Programs r) (z : ℕ) : 0 ≤ (r.row t).level z := by
  show 0 ≤ (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ)
  split_ifs <;> positivity

attribute [local irreducible] up down expUp expDown collect RimeCapped.Any.Rows.total room in
theorem costsOk_sound {r : Ints} (h : costsOk r = true) (n f : ℝ) : ∃ (lo B : ℚ) (g : ℕ → ℚ × ℚ),
    (0 < lo ∧ (lo : ℝ) ≤ exp (r.lm / 2 ^ 16)) ∧ (0 < picked.a ∧ 0 < picked.R ∧ held r * (2 ^ 44 : ℕ) ≤ 2 ^ 100) ∧
    (rateAt r 40 = 0 ∧ r.counts.length ≤ 40 ∧ ∀ z < 41, 0 ≤ weightAt r z ∧ squareUp r z ≤ squareUp r 40) ∧ (0 ≤ shown.factor ∧ 0 ≤ B ∧
    held r * ((2 ^ 44 / r.D : ℕ) * picked.Γ0 + r.ng / r.nk * (1 + 1 / 2 ^ 72) * (2 ^ 44 : ℕ) * 4 * B) / picked.a + 1 / 2 ^ 100 ≤ shown.factor * lnTwoDown - side r) ∧
    (∀ z < 41, Covers (r.choice n f) (exp (r.lm / 2 ^ 16)) √(squareUp r z) (g z)) ∧
    ∀ h < min r.T (held r), ∑ z ∈ range 41, weightAt r z * psiUp lo (h + 1) (g z) ≤ B * ((h + 1 : ℕ) * picked.R) := by
  simp only [costsOk, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨l0, l1, lo⟩, ⟨a0, a1, R0, hq⟩, lv, rest⟩, h⟩ := h
  have big : (1 : ℚ) < 2 ^ 64 := by norm_num
  have F : Setting.Fits ⟨r.lm / 2 ^ 16, down (expDown (r.lm / 2 ^ 16)), up (expUp (r.lm / 2 ^ 16)), picked.a, picked.R, picked.Γ0⟩
      (r.choice n f) :=
    ⟨rfl, (Rat.cast_natCast _).symm, (Rat.cast_natCast _).symm, rfl, rfl, eps_small r.toInts n f,
      en_le (eps_small r.toInts n f) (narrow r.toInts n f),
      ⟨lo, ((Rat.cast_le (K := ℝ)).2 (down_le _)).trans (expDown_le (by linarith))⟩, real_le_up (exp_le_expUp (by linarith)),
      Nat.cast_nonneg _, show ((picked.a : ℕ) : ℚ) ≤ 2 ^ 60 by exact_mod_cast a1, Nat.cast_nonneg _⟩
  obtain ⟨g, hg, cover, -⟩ := collect_sound RimeCapped.Rows.tails F 41 _ h
  have eM : (((r.lm : ℚ) / 2 ^ 16 : ℚ) : ℝ) = r.lm / 2 ^ 16 := by push_cast; rfl
  have low := F.lo.2
  simp only [eM] at cover low
  refine ⟨_, _, g, ⟨zero_lt_one.trans lo, low⟩, ⟨a0, R0, hq⟩, lv, rest, cover, fun h hh => ?_⟩
  obtain ⟨S, hS, le⟩ := total_sound 41 0 (List.all_eq_true.1 hg h (List.mem_range.2 hh))
  rw [zero_add] at le
  exact le.trans (of_decide_eq_true hS)

theorem clip : Clip := fun r hr t n f => by
  obtain ⟨_, _, g, -, -, ⟨-, len, -⟩, -, cover, -⟩ := costsOk_sound (costsOk_rows r hr) n f
  rw [level_eq_squareUp r t len]
  exact (cover 40 (by norm_num)).2.2

set_option linter.constructorNameAsVariable false
attribute [local irreducible] Common.Ball
/-- Tests that pass each vector of 48 terms, admit nothing and pass no key. They are sound, so the costs rise with the shift. -/
def plainTests {r : Ints} (t : Programs r) : Programs r :=
  { t with passes := fun c => (c + fun i => if i = 0 then 1 else 0) ∈ Common.Ball, admits := fun _ _ => False, check := fun _ _ => False }
theorem plainTests_sound {r : Ints} (t : Programs r) : (plainTests t).Sound := by
  classical
  refine ⟨fun c h => by simpa [plainTests] using h.2, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have k := Share.fitShare _ List.mem_cons_self (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> simp) (by simp [filter_eq'])
  refine le_trans (by norm_num) (k.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)))
  obtain ⟨h1, h2, -⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨h1, h2, by simpa [plainTests] using h1⟩

theorem costs_of (hf : Fits) (ho : Offers) : Costs := fun r hr t C n f => by
  obtain ⟨lo, B, g, ⟨lo0, lo1⟩, ⟨a0, R0, hq⟩, ⟨top, len, lv⟩, ⟨f0, B0, last⟩, cover, sums⟩ := costsOk_sound (costsOk_rows r hr) n f
  let t₀ := plainTests t
  have F := (hf r hr t₀ (plainTests_sound t) C n f).row.1
  have R0' : (0 : ℝ) < picked.R := by exact_mod_cast R0
  refine (loss_le (G := r.sharing t C) (κ := r.choice n f) (B := B) (show (0 : ℝ) < (picked.a : ℕ) by exact_mod_cast a0)
    (show ((held r : ℕ) : ℝ) * ((2 ^ 44 : ℕ) : ℕ) ≤ 2 ^ 100 by exact_mod_cast hq) (ho r hr t) (by exact_mod_cast B0) (e1_le (eps_small r.toInts n f))
    fun h hh => ?_).trans ?_
  · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hh).1)
    have k := by_parts (fun z => Any.psi (r.sharing t C) (r.choice n f) (h + 1) ((r.row t).level z)) (r.choice n f).p (fun z => weightAt r z)
      (by simp only [weightAt, rateAt, Ints.choice]; push_cast; rfl) (fun z => by simp only [weightAt, rateAt, Ints.choice]; push_cast; rfl) 40
    have p40 : (r.choice n f).p 40 = 0 := by show ((rateAt r 40 : ℚ) : ℝ) = 0; rw [top, Rat.cast_zero]
    rw [p40, zero_mul, add_zero] at k
    have s := (Rat.cast_le (K := ℝ)).2 (sums h (mem_Icc.1 hh).2)
    rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at s
    refine (div_le_iff₀ (mul_pos (Nat.cast_pos.2 h.succ_pos) R0')).2 (k.trans_le (le_trans (sum_le_sum fun z hz => ?_) s))
    have hz := mem_range.1 hz
    rw [Rat.cast_mul]
    refine mul_le_mul_of_nonneg_left (psi_le F rfl (level_nonneg r t z) (level_le_squareUp r t z) ?_ lo0 lo1 (cover z hz) _)
      (by exact_mod_cast (lv z hz).1)
    exact (sqrt_le_sqrt (Rat.cast_le.2 (lv z hz).2)).trans_eq (level_eq_squareUp r t₀ len).symm
  · have c := (Rat.cast_le (K := ℝ)).2 last
    push_cast at c
    have := mul_le_mul_of_nonneg_left lnTwoDown_le (show (0 : ℝ) ≤ shown.factor by exact_mod_cast f0)
    rw [show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe (counts_pos r hr).1, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe (counts_pos r hr).2.1]
    exact le_trans c (by linarith)
end RimeCapped.Levers.Earned.AnySet.Rows
