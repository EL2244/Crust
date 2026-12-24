import ExactSeeds.Filter.Proof.Counts
import ExactSeeds.Proof.OneTotal
/-! # The rates in closed form -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof
open scoped BigOperators ENNReal
variable {r : ℕ}

theorem zero_short (n : ℕ) (i : Fin (n * 256)) : |(0 : Vec n ℤ) i| ≤ 196 := by simp
theorem pass_out (hr : r ≤ 196) {w : Vec 6 Fq} (h : AllPass (leakW w 0)) (k) : ¬ HoleW r (w k) ∧ kindW (w k) ≠ .lone := by
  have := (passW_iff (w k) (e := 0) (by simp)).1 (h k)
  rw [outW_iff hr]; omega
theorem pass_outY (hr : r ≤ 196) {n : ℕ} {y : Vec n ℤ} (hy : y ∈ (nonce n).support) (h : AllPass (leakY y 0)) (i) : ¬ HoleY r (y i) := by
  have b := nonce_range hy i
  have := (passY_iff b.1 b.2 (e := 0) (by simp)).1 (h i)
  rw [outside r _ b.1 b.2 (by omega)]; omega
theorem kept_pass (hr : r ≤ 196) (σ : Sorting 6) (w : Vec 6 Fq) :
    Kept σ r w ∧ AllPass (leakW w 0) ↔ AllPass (leakW w 0) ∧ ¬ σ.Over (near (leakW w 0)) :=
  ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨fun k => (pass_out hr h.1 k).1, fun k => (pass_out hr h.1 k).2, h.2⟩, h.1⟩⟩
theorem clearY_pass {σ : Slots} {l : Leak 5} (h : σ.ClearY l) : AllPass l := ((One.clearY_iff σ l).1 h).1
theorem pr_clearY (σ : Slots) {d : Vec 5 ℤ} (hd : ∀ i, |d i| ≤ 196) : pr (nonce 5) (fun y => σ.ClearY (leakY y d)) =
    (1048183 / 1048576) ^ 1280 * (1 - σ.kept.rate (631 / 1048183)) * (1 - σ.fresh.rate (631 / 1048183)) := by
  refine (pr_parts (fun k => σ.kept.Clear (leakY k (keptOf d))) fun f => σ.fresh.Clear (leakY f (freshOf d))).trans ?_
  rw [part_clear _ (d := keptOf d) fun _ => hd _, part_clear _ (d := freshOf d) fun _ => hd _, ← One.rho_split]
  generalize ((1048183 : ℝ) / 1048576) ^ (3 * 256) = u
  generalize ((1048183 : ℝ) / 1048576) ^ (2 * 256) = v
  ring
theorem sixteen (z : ℝ) : 16 ^ 1536 * (z / q) ^ 1536 = (16 * z / q) ^ 1536 := by rw [← mul_pow, mul_div_assoc]

variable (σ : Slots) (ρ : Row)
/-- The chance that the low part lets a draw stay. -/
def kW : ℝ := pr (unif (Vec 6 Fq)) fun w => ρ.both → Kept σ.low ρ.r w
/-- The chance that the nonce lets it stay. -/
def kY : ℝ := (1 - 2 * ρ.r / 1048576) ^ 1280
variable {ρ}
theorem odds_stays (P : Vec 6 Fq → Prop) (Q : Vec 5 ℤ → Prop) : odds (fun d => Stays σ ρ d ∧ P d.2 ∧ Q d.1) =
    pr (unif _) (fun w => (ρ.both → Kept σ.low ρ.r w) ∧ P w) * pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ Q y := by
  rw [← odds_both]
  exact congrArg odds (funext fun d => propext (by unfold Stays; tauto))
theorem stays_eq (hr : ρ.r ≤ 196) : stays σ ρ = kW σ ρ * kY ρ := by
  have := odds_stays σ (ρ := ρ) (fun _ => True) fun _ => True
  simp only [and_true] at this
  rw [part_out hr, pow_five] at this
  exact this
theorem kW_both (hr : ρ.r ≤ 196) (hb : ρ.both = true) :
    kW σ ρ = (16 * (523776 - 2 * ρ.r) / q) ^ 1536 * (1 - σ.low.rate ((1024 - 2 * ρ.r) / (523776 - 2 * ρ.r))) := by
  rw [kW, pr_congr _ (E' := Kept σ.low ρ.r) fun _ _ => imp_iff_right hb, pr_cells _ fun a => cell_kept σ.low a hr, ← mul_assoc, sixteen]
theorem kW_alone (hb : ¬ ρ.both = true) : kW σ ρ = 1 :=
  pr_of_eq _ zero_le_one (by simp only [hb, false_imp_iff, ind_true, mean_const, ENNReal.ofReal_one, Bool.false_eq_true])
theorem odds_low (hr : ρ.r ≤ 196) (hb : ρ.both = true) : odds (fun d => Stays σ ρ d ∧ AllPass (leakW d.2 0)) =
    (16 * 523383 / q) ^ 1536 * (1 - σ.low.rate (631 / 523383)) * kY ρ := by
  have := odds_stays σ (ρ := ρ) (fun w => AllPass (leakW w 0)) fun _ => True
  simp only [and_true] at this
  rw [this, part_out hr, pow_five, pr_congr _ (E' := fun w => AllPass (leakW w 0) ∧ ¬ σ.low.Over (near (leakW w 0))) fun w _ => by
    rw [imp_iff_right hb, kept_pass hr], pr_cells _ fun a => cell_clear σ.low a (zero_short 6), ← mul_assoc, sixteen, kY]
theorem out_clear (hr : ρ.r ≤ 196) : pr (nonce 5) (fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ σ.ClearY (leakY y 0)) =
    pr (nonce 5) fun y => σ.ClearY (leakY y 0) := pr_congr _ fun _ hy => and_iff_right_of_imp fun h => pass_outY hr hy (clearY_pass h)
theorem odds_nonce (hr : ρ.r ≤ 196) : odds (fun d => Stays σ ρ d ∧ σ.ClearY (leakY d.1 0)) =
    kW σ ρ * ((1048183 / 1048576) ^ 1280 * (1 - σ.kept.rate (631 / 1048183)) * (1 - σ.fresh.rate (631 / 1048183))) := by
  have := odds_stays σ (ρ := ρ) (fun _ => True) fun y => σ.ClearY (leakY y 0)
  simp only [and_true, true_and] at this
  rw [this, out_clear σ hr, pr_clearY σ (zero_short 5), kW]
theorem div_stays (E : Vec 5 ℤ × Vec 6 Fq → Prop) : odds (fun d => Stays σ ρ d ∧ E d) / stays σ ρ * stays σ ρ = odds fun d => Stays σ ρ d ∧ E d := by
  by_cases h : stays σ ρ = 0
  · rw [h, mul_zero]
    exact (pr_nonneg _ _).antisymm ((pr_mono middleDraw fun _ _ => And.left).trans h.le)
  · exact div_mul_cancel₀ _ h
theorem odds_pass {e : Vec 6 ℤ} {d : Vec 5 ℤ} (he : ∀ k, |e k| ≤ 196) (hd : ∀ i, |d i| ≤ 196) :
    odds (fun z => AllPass (leakW z.2 e) ∧ AllPass (leakY z.1 d)) = a0 := by
  rw [odds_both (fun w => AllPass (leakW w e)) fun y => AllPass (leakY y d), part_pass hd, pow_five, pr_cells _ fun a => cell_pass a he, sixteen, a0]
theorem a0_lt : a0 < 0.195356 := by
  have : (8374128 ^ 1536 * 1048183 ^ 1280 * 1000000 : ℕ) < 195356 * (8380417 ^ 1536 * 1048576 ^ 1280) := by decide +kernel
  have h : ((8374128 : ℝ) ^ 1536 * 1048183 ^ 1280 * 1000000) < 195356 * (8380417 ^ 1536 * 1048576 ^ 1280) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).2 this
  rw [a0, show (16 * 523383 / q : ℝ) = 8374128 / 8380417 by norm_num [q], div_pow, div_pow, div_mul_div_comm, div_lt_iff₀ (by positivity)]
  clear this
  generalize (8374128 : ℝ) ^ 1536 * 1048183 ^ 1280 = u at h ⊢
  generalize (8380417 : ℝ) ^ 1536 * 1048576 ^ 1280 = v at h ⊢
  linarith
theorem a0_pos : 0 < a0 := by unfold a0; positivity

theorem rates : Rates := fun σ ρ hr => by
  have k : kW σ ρ = if ρ.both then (16 * (523776 - 2 * ρ.r) / q) ^ 1536 * (1 - σ.low.rate ((1024 - 2 * ρ.r) / (523776 - 2 * ρ.r))) else 1 := by
    split_ifs with hb; exacts [kW_both σ hr hb, kW_alone σ hb]
  intro r kw ky
  refine ⟨odds_pass (zero_short 6) (zero_short 5), a0_lt, (stays_eq σ hr).trans (congrArg (· * ky) k), fun hb => ?_, ?_⟩
  · rw [aW, if_pos hb, div_stays]; exact odds_low σ hr hb
  · rw [aY, div_stays, odds_nonce σ hr, k]
end ExactSeeds.Filter.Proof
