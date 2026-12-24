import Ml87.ShortLived.Proof.Rows
import Common.Hops.Statement.Rules
-- A copy of `ShortLived.Proof.AtRows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The one-signer bound at the rows, with numbers -/
set_option exponentiation.threshold 1100
noncomputable section
namespace ShortLived.Rows
open Common Real

theorem stmsis_nonneg (B) : 0 ≤ World.rom.stmsis87 B := ENNReal.toReal_nonneg
theorem keyFactor_nonneg (S : Signer) (W : Widths) : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
/-- The two lattice terms, with their factors at most 1.004. -/
theorem lattice_le {S : Signer} {W : Widths} (h : keyFactor S W (1 / 2 ^ 77) ≤ 1.004 ∧ endFactor S W (1 / 2 ^ 77) ≤ 1.004)
    (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    keyFactor S W (1 / 2 ^ 77) * x + endFactor S W (1 / 2 ^ 77) * y ≤ 1.004 * (max 0 x + y) := by
  have a := mul_le_mul_of_nonneg_left (le_max_right 0 x) (keyFactor_nonneg S W)
  have b := mul_le_mul_of_nonneg_right h.1 (le_max_left 0 x)
  have c := mul_le_mul_of_nonneg_right h.2 hy
  linarith
theorem cap_le : ∀ w ∈ rows, w.cap ≤ 3963 := by decide +kernel

theorem atRows (hB : Bound) : AtRows := by
  intro w hw cap hc 𝒜 q m hq hm calls out
  obtain ⟨fit, -, -, fac⟩ := rowsFit w hw cap
  have h := hB _ _ _ _ fit 𝒜 q m calls out
  have l := lattice_le (fac hc) (World.rom.mlwe87 (toKey w.widths 𝒜)) (stmsis_nonneg (toSis w.widths 𝒜))
  have c1 : ((w.signer cap).cap : ℝ) ≤ 3963 := by exact_mod_cast hc.trans (cap_le w hw)
  have c2 : (q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hq
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hm
  have : ((w.signer cap).cap : ℝ) * (q + 4 * (w.signer cap).cap + 8 * m + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 720 := by
    calc _ ≤ (3963 : ℝ) * (2 ^ 256 + 4 * 3963 + 8 * 2 ^ 256 + 4) * (16 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num
  linarith

/-- The gain of a quantum adversary on reprogrammed points, at these sizes. -/
theorem set_le {q d h k n m : ℕ} {μ s : ℝ} (hs : (k * q + (n + k * h) : ℝ) ≤ s) (h0 : 0 ≤ μ) {e : ℝ} (he : 0 ≤ e)
    (hμ : s * μ ≤ e ^ 2) (h1 : e ≤ 1 / 2) : (Rules.quantum q d h).set k n m μ ≤ 2 * e := by
  refine (min_le_right _ _).trans ?_
  have a : (k * q + (n + k * h) : ℝ) * μ ≤ e ^ 2 := (mul_le_mul_of_nonneg_right hs h0).trans hμ
  have b : √((k * q + (n + k * h) : ℝ) * μ) ≤ e := sqrt_le_iff.2 ⟨he, a⟩
  nlinarith

theorem atRowsQuantum (hB : BoundRules) (hM : Hop.RulesMeet) : AtRowsQuantum := by
  intro w hw cap hc 𝒜 q d h m hq hh hm caps out
  obtain ⟨fit, -, -, fac⟩ := rowsFit w hw cap
  have b := hB _ _ _ _ fit 𝒜.shadow m _ out ((hM _ _ _ _ _).2 𝒜 q d h caps)
  have l := lattice_le (fac hc) (World.rom.mlwe87 (toKey (S := w.signer cap) w.widths 𝒜.shadow))
    (stmsis_nonneg (toSis (S := w.signer cap) w.widths 𝒜.shadow))
  have c1 : ((w.signer cap).cap : ℝ) ≤ 3963 := by exact_mod_cast hc.trans (cap_le w hw)
  have c2 : (q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hq
  have c3 : (m : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hm
  have c4 : (h : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hh
  have := set_le (q := q) (d := d) (h := h) (k := 1) (n := 4 * (w.signer cap).cap + 8 * m + 4) (m := (w.signer cap).cap)
    (μ := (w.signer cap).cap * (16 / 2 ^ 1000)) (s := 2 ^ 260) (e := 1 / 2 ^ 361)
    (by push_cast; linarith [show (4 * 3963 + 4 : ℝ) ≤ 2 ^ 256 by norm_num]) (by positivity) (by positivity)
    (by
      calc _ ≤ (2 : ℝ) ^ 260 * (3963 * (16 / 2 ^ 1000)) := by gcongr
        _ ≤ _ := by norm_num)
    (by norm_num)
  have e : (2 * (1 / 2 ^ 361) : ℝ) = 1 / 2 ^ 360 := by norm_num
  linarith
end ShortLived.Rows
