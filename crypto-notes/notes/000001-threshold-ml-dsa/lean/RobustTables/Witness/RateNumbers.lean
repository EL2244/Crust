import RobustTables.Witness.RateRule
import MoulinTables.Witness.Rate
import MoulinTables.Proof.Spread

/-! # The claims on the rate, read on the rows

All bounds are read at `ε = 2^-256`, beside at most 8 cheaters with at most `2^20` calls of each kind for each word, for at most `2^30` steps. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- **Most keys are usable and pass their test.** The share is at least 0.65. -/
theorem usable_keys : .ofReal 0.65 ≤ (ideal Stock.key).toOuterMeasure {k | Usable k ∧ KeyTest k.2} := by
  have spread : ENNReal.ofReal 0.99 ≤ mean (unif Mat) fun A => ind (Spread A) := by
    have a := mean_ind_add_not (unif Mat) Spread
    have b := mostSpread
    rw [MostSpread, ← mean_ind] at b
    have := a.ge.trans (add_le_add_right b _)
    rw [← tsub_le_iff_right, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Honest.bits_pos _).le] at this
    have c := Honest.bits_le (x := 300) (n := 20) (by norm_num)
    exact (ENNReal.ofReal_le_ofReal (by norm_num at c ⊢; linarith)).trans this
  have pass := MoulinTables.Witness.keysPass
  rw [← mean_ind] at pass ⊢
  simp only [ideal, mean_bind', mean_pure']
  rw [mean_unif_prod]
  refine le_mean _ fun ρ _ => ?_
  calc _ ≤ ENNReal.ofReal 0.66 * .ofReal 0.99 := by rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ mean (unif Mat) fun A => .ofReal 0.66 * ind (Spread A) := by rw [mean_mul]; exact mul_le_mul_right spread _
    _ ≤ _ := mean_mono _ fun A _ => ?_
  by_cases s : Spread A
  · rw [ind_pos s, mul_one]
    exact pass.trans (mean_ind_mono _ fun y hy t => ⟨⟨s, Stock.key_short hy⟩, t⟩)
  · rw [ind_neg s, mul_zero]; exact zero_le
theorem usable_key : ∃ k : Key, Usable k ∧ KeyTest k.2 := by
  by_contra n
  have := usable_keys
  rw [show {k : Key | Usable k ∧ KeyTest k.2} = ∅ from Set.eq_empty_of_forall_notMem fun k hk => n ⟨k, hk⟩] at this
  norm_num at this

set_option exponentiation.threshold 600 in
/-- **The small terms in numbers.** At `2^61` calls of each kind they are under `2^-60` for each attempt. At `2^128` calls of `H`, `2^64` calls of the other oracles and `2^70` moves they are under
`2^-51`. -/
theorem drift_numbers (hF : Fintype.card X.F = q ^ 11) (hf : p.f ≤ 8) : X.drift (bits 256) (2 ^ 61) (2 ^ 61) (2 ^ 61) ≤ bits 60 ∧
    X.drift (bits 256) (2 ^ 128) (2 ^ 64) (2 ^ 70) ≤ bits 51 := by
  have a := Rows.bits_nat 60; have b := Rows.bits_nat 51; have c := Rows.bits_nat 256; have e := Rows.bits_nat 335
  push_cast at a b c e
  have s := Rows.slip_le hF hf (h' := 2 ^ 61) (m := 2 ^ 61) le_rfl le_rfl
  have t := Rows.slip_le hF hf (h' := 2 ^ 64) (m := 2 ^ 70) le_rfl le_rfl
  refine ⟨?_, ?_⟩
  · refine (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left s _) two_pos.le) _).trans ?_
    rw [a, c, e]; norm_num
  · refine (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left t _) two_pos.le) _).trans ?_
    rw [b, c, e]; norm_num
theorem Rows.cap_drift (hF : Fintype.card X.F = q ^ 11) (hf : p.f ≤ 8) {Q n : ℕ} (hn : n ≤ 2 ^ 30) :
    (min Q (35 * n) : ℕ) * X.drift (bits 256) (2 ^ 61) (2 ^ 61) (2 ^ 61) ≤ 0.001 := by
  have a := Rows.bits_nat 60
  push_cast at a
  have Q' : ((min Q (35 * n) : ℕ) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast (min_le_right ..).trans (by omega)
  refine (mul_le_mul_of_nonneg_left (drift_numbers hF hf).1 (Nat.cast_nonneg _)).trans ?_
  rw [a]; nlinarith

/-- **All premises of the claims on the rate hold together,** for the rule and for its capped form, with one key. -/
theorem rate_met (h : Met p d X) (hf : p.f ≤ 8) (C : Finset p.Party) (hC : #C ≤ p.f) (Z : X.Cheats) (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) (Q k σ s : ℕ)
    (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) : (∃ C', X.Fine C C' (bits 256)) ∧ (∃ key : Key, Usable key ∧ KeyTest key.2) ∧
    ((together C Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) ∧ X.Sized (rule X k msg) 35 (3 * k)) ∧
    let next := cappedRule X k σ s msg
    (together C Z Q next n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) ∧ X.Sized next 35 (3 * k) ∧ X.Starts next σ ∧ ∀ B l plan, next B = .list l plan → B.count Ending.passed < s :=
  have c := capped_meets h.laid k σ s msg
  ⟨h.sets C hC, usable_key, ⟨(progress_met h hf C hC Z hZ Q k msg hn).2.1, rule_sized h.laid k msg⟩,
    counts_in_numbers C Z Q _ n (by rw [h.ok.holders.1]; omega) hn hZ c.2.2.2, c.1, c.2.1, c.2.2.1⟩

variable (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
  {Q : ℕ} (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) (ν : Shares → PMF Pair) {key : Key}
include h hf fine hZ hn
/-- **Tested positions, on the rows.** Under the rule with lists of three positions and under each cap, cheaters take at most 140 passes from the mean, beside lists with no
pick. -/
theorem tested_numbers_of (hT : TestedPass) (hk : Usable key) : let μ := ran C Z C' Q ν key (rule X 1 msg) n
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.tested) ≤ meanCount μ (·.count Ending.passed) + .ofReal 0.44 * meanCount μ (·.count Ending.skipped) + 140 := by
  intro μ
  obtain ⟨-, -, ⟨calls, sized⟩, -⟩ := rate_met h hf C ((card_le_card fine.sub).trans fine.card.le) Z hZ Q 1 0 0 msg hn
  have left : meanCount μ (·.attempts.length) ≤ 37 := mean_le _ fun B hB => by
    exact_mod_cast (stock_small h.laid h.ok (fun _ => .inl rfl) C C' Z Q ν key n B hB).1
  have events : (p.f : ℝ≥0∞) * max 35 (3 * 1 : ℕ) ≤ 280 := by
    have : p.f * max 35 (3 * 1) ≤ 280 := Nat.mul_le_mul_right 35 hf
    exact_mod_cast this
  have small : ENNReal.ofReal 0.44 * (280 + 37) + .ofReal 0.001 ≤ 140 := by
    rw [show (280 + 37 : ℝ≥0∞) = .ofReal 317 by norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (140 : ℝ≥0∞) = .ofReal 140 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (hT p X C C' Z Q _ ν key _ n _ _ _ 35 (3 * 1) fine calls hk sized).trans ?_
  calc _ ≤ meanCount μ (·.count Ending.passed) + ENNReal.ofReal 0.44 * (280 + 37 + meanCount μ (·.count Ending.skipped)) + .ofReal 0.001 := by
        gcongr
        exact cap_drift h.laid.field hf hn
    _ = meanCount μ (·.count Ending.passed) + .ofReal 0.44 * meanCount μ (·.count Ending.skipped) + (ENNReal.ofReal 0.44 * (280 + 37) + .ofReal 0.001) := by ring
    _ ≤ _ := add_le_add_right small _
/-- **Listed attempts, on the rows.** Under the capped rule with lists of 3 to 15 positions, `s` passes spend at most `(s + 0.44 σ + 139)/0.56` listed attempts in the mean, and `1/0.56` more
for each skipped attempt. With lists of six or more this rule can meet the bound by halting. -/
theorem listed_numbers_of (hL : ListedAttempts) (hk : Usable key) {k : ℕ} (k5 : k ≤ 5) (σ s : ℕ) : let μ := ran C Z C' Q ν key (cappedRule X k σ s msg) n
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ .ofReal (s + 0.44 * σ + 139) + meanCount μ (·.count Ending.skipped) := by
  intro μ
  obtain ⟨-, -, -, calls, sized, starts, stops⟩ := rate_met h hf C ((card_le_card fine.sub).trans fine.card.le) Z hZ Q k σ s msg hn
  refine (hL p X C C' Z Q _ ν key _ n _ _ _ 35 (3 * k) σ s fine calls hk sized starts stops).trans (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
  have a := cap_drift h.laid.field hf (Q := Q) hn
  have f : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have k' : (k : ℝ) ≤ 5 := by exact_mod_cast k5
  have b : max (0.44 * (35 : ℕ) : ℝ) (3 * k : ℕ) ≤ 15.4 := max_le (by norm_num) (by push_cast; linarith)
  have c := mul_le_mul f b (le_max_of_le_left (by norm_num)) (by norm_num)
  generalize ((min Q (35 * n) : ℕ) : ℝ) = L at a ⊢
  push_cast at c ⊢
  linarith
/-- **Lists with no pick, on the rows.** With lists of three positions their share is under 0.295 by the proved share of admitted challenges, and under `3 (1 - x)^16` for each lower bound `x`
on this share. -/
theorem blank_numbers_of (hB : FewBlank) (hk : Spread key.1.2) {x : ℝ} (hx : x ≤ challengeShare) : let μ := ran C Z C' Q ν key (rule X 1 msg) n
    meanCount μ (·.count Ending.blank) ≤ .ofReal (3 * (1 - max x 0.135) ^ 16) * meanCount μ (·.lists.length) + .ofReal 0.001 ∧ 3 * (1 - max x 0.135) ^ 16 ≤ (0.295 : ℝ) := by
  intro μ
  obtain ⟨-, -, ⟨calls, sized⟩, -⟩ := rate_met h hf C ((card_le_card fine.sub).trans fine.card.le) Z hZ Q 1 0 0 msg hn
  have one : challengeShare ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [← mean_ind, ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _)
  have low : max x 0.135 ≤ challengeShare := max_le hx MoulinTables.Witness.shares_ge.2
  refine ⟨(hB p X C C' Z Q _ ν key _ n _ _ _ 35 (3 * 1) fine calls hk sized).trans ?_, ?_⟩
  · gcongr
    · norm_num
    · exact cap_drift h.laid.field hf hn
  · have : (1 - max x 0.135) ^ 16 ≤ (1 - 0.135 : ℝ) ^ 16 := pow_le_pow_left₀ (by linarith) (by linarith [le_max_right x 0.135]) _
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)

end RobustTables.Witness
