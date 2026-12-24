import RimeCapped.Levers.Proof.Any.Rows.CheckCosts
import RimeCapped.Levers.Proof.Prices.Costs
import RimeCapped.Levers.Proof.Share.Main
/-! # The clipped mass and Λ/a at the nine rows -/
namespace RimeCapped.Levers.Any.Rows
open Real Finset RimeCapped.Num
open RimeCapped.Rows (Setting real_le_up by_parts en_le e1_le)
open RimeCapped.Any.Rows (Covers collect collect_sound total_sound psiUp le_psiUp)
open Levers.Rows (eps_small offers_nonneg narrow)

theorem level_le_squareUp (r : Ints) (t : Programs r) (z : ℕ) : (r.row t).level z ≤ √(squareUp r z) := by
  show (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) ≤ _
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
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ) = _
  rw [squareUp, if_neg h.not_gt, if_neg h.not_gt]; push_cast; rfl
theorem level_nonneg (r : Ints) (t : Programs r) (z : ℕ) : 0 ≤ (r.row t).level z := by
  show 0 ≤ (if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
    else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) : ℝ)
  split_ifs <;> positivity

attribute [local irreducible] up down expUp expDown collect RimeCapped.Any.Rows.total room in
theorem costsOk_sound {r : Ints} (h : costsOk r = true) (n f : ℝ) : ∃ (lo B : ℚ) (g : ℕ → ℚ × ℚ),
    (0 < lo ∧ (lo : ℝ) ≤ exp (r.lm / 2 ^ 16)) ∧ (0 < r.picked.a ∧ 0 < r.picked.R ∧ held r * r.Qa ≤ 2 ^ 100) ∧
    (rateAt r 40 = 0 ∧ r.counts.length ≤ 40 ∧ ∀ z < 41, 0 ≤ weightAt r z ∧ squareUp r z ≤ squareUp r 40) ∧ (0 ≤ r.shown.factor ∧ 0 ≤ B ∧
    held r * (r.Q * r.picked.Γ0 + r.ng / r.nk * (1 + 1 / 2 ^ 72) * r.Qa * 4 * B) / r.picked.a + 1 / 2 ^ 100 ≤ r.shown.factor * lnTwoDown - side r) ∧
    (∀ z < 41, Covers (r.choice n f) (exp (r.lm / 2 ^ 16)) √(squareUp r z) (g z)) ∧
    ∀ h < min r.T (held r), ∑ z ∈ range 41, weightAt r z * psiUp lo (h + 1) (g z) ≤ B * ((h + 1 : ℕ) * r.picked.R) := by
  simp only [costsOk, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨l0, l1, lo⟩, ⟨a0, a1, R0, hq⟩, lv, rest⟩, h⟩ := h
  have big : (1 : ℚ) < 2 ^ 64 := by norm_num
  have F : Setting.Fits ⟨r.lm / 2 ^ 16, down (expDown (r.lm / 2 ^ 16)), up (expUp (r.lm / 2 ^ 16)), r.picked.a, r.picked.R, r.picked.Γ0⟩
      (r.choice n f) :=
    ⟨rfl, (Rat.cast_natCast _).symm, (Rat.cast_natCast _).symm, rfl, rfl, eps_small r.toInts n f,
      en_le (eps_small r.toInts n f) (narrow r.toInts n f),
      ⟨lo, ((Rat.cast_le (K := ℝ)).2 (down_le _)).trans (expDown_le (by linarith))⟩, real_le_up (exp_le_expUp (by linarith)),
      Nat.cast_nonneg _, show ((r.picked.a : ℕ) : ℚ) ≤ 2 ^ 60 by exact_mod_cast a1, Nat.cast_nonneg _⟩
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

/-- The terms of Λ, from a bound B on the bracket for each number of honest signers. -/
theorem loss_le {G : Sharing} {κ : Choice} {B : ℝ} (ha : 0 < κ.a) (hq : (holders G : ℝ) * G.ρ.Qa ≤ 2 ^ 100) (ho : offers G.ρ ≤ 4) (h0 : 0 ≤ B)
    (e : κ.e1 - 1 ≤ 1 / 2 ^ 248) (h : ∀ h ∈ Icc 1 (most G), bracket G κ h ≤ B) :
    loss G κ / κ.a ≤ holders G * (G.ρ.Q * κ.Γ0 + G.ρ.g / G.ρ.k * (1 + 1 / 2 ^ 72) * G.ρ.Qa * 4 * B) / κ.a + 1 / 2 ^ 100 := by
  have q0 : (0 : ℝ) ≤ G.ρ.Qa := Nat.cast_nonneg _
  have g0 : (0 : ℝ) ≤ holders G := Nat.cast_nonneg _
  have o0 := offers_nonneg G.ρ
  have s : (⨆ h : Icc 1 (most G), bracket G κ h) ≤ B := Real.iSup_le (fun x => h x x.2) h0
  rw [loss, mul_add, add_div]
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) g0) ha.le) ?_
  · exact (mul_le_mul_of_nonneg_left s (by positivity)).trans (mul_le_mul_of_nonneg_right (by gcongr) h0)
  · rw [div_le_iff₀ ha]
    have := mul_le_mul hq le_rfl (show (0 : ℝ) ≤ 1 / 2 ^ 248 by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_left e (mul_nonneg g0 q0)
    calc _ = κ.a * (2 ^ 24 * (holders G * G.ρ.Qa * (κ.e1 - 1))) := by ring
      _ ≤ κ.a * (1 / 2 ^ 100) := mul_le_mul_of_nonneg_left (by linarith [show (2 : ℝ) ^ 24 * (2 ^ 100 * (1 / 2 ^ 248)) ≤ 1 / 2 ^ 100 by norm_num]) ha.le
      _ = _ := mul_comm _ _

/-- A pair that covers a longer shift bounds ψ_h. -/
theorem psi_le {G : Sharing} {ρ : Row} {κ : Choice} (F : Levers.Fit ρ κ) (hM : G.ρ.M = ρ.M) {ν ν' : ℝ} (h0 : 0 ≤ ν) (l : ν ≤ ν')
    (l' : ν' ≤ ρ.level ρ.Z) {lo : ℚ} (lo0 : 0 < lo) (lo1 : lo ≤ ρ.M) {x : ℚ × ℚ} (c : Covers κ ρ.M ν' x) (h : ℕ) :
    psi G κ h ν ≤ psiUp lo h x := by
  have R0 : 0 ≤ κ.R := zero_le_one.trans F.orders.2.2.1.le
  simp only [psi, hM]
  exact le_psiUp h (mul_nonneg R0 (le_max_right _ _)) lo0 lo1
    ((exp_le_exp.2 (mul_le_mul_of_nonneg_left (F.flagCost_mono h0 l) R0)).trans c.1)
    ((exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right (F.releaseCost_mono h0 l l') _)) R0)).trans c.2.1)

set_option linter.constructorNameAsVariable false
attribute [local irreducible] Common.Ball
/-- Tests that pass each vector under the peak, admit nothing and pass no key. They are sound, so the costs rise with the shift. -/
def plainTests (r : Ints) : Programs r := ⟨0, 0, fun c => (c + fun i => if i = 0 then 1 else 0) ∈ Common.Ball ∧ Peak 490 c, fun _ _ => False, fun _ _ => False⟩
theorem plainTests_sound (r : Ints) : (plainTests r).Sound := by
  classical
  refine ⟨fun c h => ⟨by simpa using h.2.1, h.2.2⟩, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  have k := Share.fitShare _ List.mem_cons_self (fun i => if i = 0 then 1 else 0) (fun i => by split_ifs <;> simp) (by simp [filter_eq'])
  refine le_trans (by norm_num) (k.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun c hc => ?_)) (Nat.cast_nonneg _)))
  obtain ⟨h1, h2, -, h3⟩ := mem_filter.1 hc
  exact mem_filter.2 ⟨h1, h2, by simpa using h1, fun v => (h3 v).trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v))⟩

theorem costs_of (hf : RowsFit) (ho : Offers) : Costs := fun r hr t C n f => by
  obtain ⟨lo, B, g, ⟨lo0, lo1⟩, ⟨a0, R0, hq⟩, ⟨top, len, lv⟩, ⟨f0, B0, last⟩, cover, sums⟩ := costsOk_sound (costsOk_rows r hr) n f
  let t₀ := plainTests r
  have F := (hf r hr t₀ (plainTests_sound r) C n f).row.1
  have R0' : (0 : ℝ) < r.picked.R := by exact_mod_cast R0
  refine (loss_le (G := r.sharing t C) (κ := r.choice n f) (B := B) (show (0 : ℝ) < (r.picked.a : ℕ) by exact_mod_cast a0)
    (show ((held r : ℕ) : ℝ) * (r.Qa : ℕ) ≤ 2 ^ 100 by exact_mod_cast hq) (ho r hr t) (by exact_mod_cast B0) (e1_le (eps_small r.toInts n f))
    fun h hh => ?_).trans ?_
  · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hh).1)
    have k := by_parts (fun z => psi (r.sharing t C) (r.choice n f) (h + 1) ((r.row t).level z)) (r.choice n f).p (fun z => weightAt r z)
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
    have := mul_le_mul_of_nonneg_left lnTwoDown_le (show (0 : ℝ) ≤ r.shown.factor by exact_mod_cast f0)
    rw [show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe (counts_pos r hr).1, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe (counts_pos r hr).2.1]
    exact le_trans c (by linarith)
end RimeCapped.Levers.Any.Rows
