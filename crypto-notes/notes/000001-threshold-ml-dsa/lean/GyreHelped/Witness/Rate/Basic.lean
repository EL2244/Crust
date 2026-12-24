import GyreHelped.Witness.Rate.Defs
import GyreHelped.Proof.Round
/-! # The rate of an attempt as a mean, and means over keys -/
noncomputable section
namespace GyreHelped.Witness.Rate
open Classical Common
open Finset hiding image
open Gyre.Online (pr_eq_law law_map)
open scoped BigOperators ENNReal

variable {H : Bytes → Out} {A : Mat} {s : Pair} {d : Vec 6 Fq} {mu : Bytes}

/-- The rate of an attempt is the mean over its masks, its wide nonce and its dither. -/
theorem passRate_eq (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : passRate H A s d mu =
    (mean maskKey fun e => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
      ind ((tryOut H A s d mu e xi u).2.isSome = true)).toReal := by
  rw [passRate, pr_eq_law, law_map, law_attempt, ← mean_ind_true, mean_map]
  simp only [mean_bind, mean_pure]
theorem ofReal_passRate (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    ENNReal.ofReal (passRate H A s d mu) =
      mean maskKey fun e => mean (unif (Vec 5 Fq)) fun xi => mean (unif (Vec 6 (ZMod 16))) fun u =>
        ind ((tryOut H A s d mu e xi u).2.isSome = true) := by
  rw [passRate_eq, ENNReal.ofReal_toReal
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)]
theorem passRate_mem (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) :
    0 ≤ passRate H A s d mu ∧ passRate H A s d mu ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_le_one.1 (by
    rw [ofReal_passRate]; exact mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)⟩

/-- The rate after the worst `D` is at most the rate after any `D`. -/
theorem worst_le (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (d : Vec 6 Fq) :
    ⨅ d, passRate H A s d mu ≤ passRate H A s d mu :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact (passRate_mem H A s d mu).1⟩ d
theorem le_worst {x : ℝ} (h : ∀ d, x ≤ passRate H A s d mu) : x ≤ ⨅ d, passRate H A s d mu := le_ciInf h
theorem worst_mem (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) :
    0 ≤ ⨅ d, passRate H A s d mu ∧ ⨅ d, passRate H A s d mu ≤ 1 :=
  ⟨le_worst fun d => (passRate_mem H A s d mu).1, (worst_le H A s mu 0).trans (passRate_mem H A s 0 mu).2⟩

/-! ## Means over keys -/

theorem expect_toReal' {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ≥0∞) (hg : ∀ a, g a ≠ ⊤) :
    𝔼 a, (g a).toReal = (mean (unif α) g).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => hg a, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card]

variable {f g : Rho → Pair → ℝ}
theorem key_ne_top {c : ℝ} (hf : ∀ rho, ∀ s ∈ Stock.key.support, f rho s ≤ c) (rho : Rho) :
    (mean Stock.key fun s => ENNReal.ofReal (f rho s)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_le _ fun s hs => ENNReal.ofReal_le_ofReal (hf rho s hs))
/-- A mean over keys as one mean in `ℝ≥0∞`. -/
theorem overKeys_eq {c : ℝ} (hf : ∀ rho, ∀ s ∈ Stock.key.support, f rho s ≤ c) :
    overKeys f = (mean (unif Rho) fun rho => mean Stock.key fun s => .ofReal (f rho s)).toReal :=
  expect_toReal' _ (key_ne_top hf)
theorem ofReal_overKeys {c : ℝ} (hf : ∀ rho, ∀ s ∈ Stock.key.support, f rho s ≤ c) :
    ENNReal.ofReal (overKeys f) = mean (unif Rho) fun rho => mean Stock.key fun s => .ofReal (f rho s) := by
  rw [overKeys_eq hf, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mean_le _ fun rho _ => mean_le _ fun s hs => ENNReal.ofReal_le_ofReal (hf rho s hs)))]
theorem overKeys_nonneg (f : Rho → Pair → ℝ) : 0 ≤ overKeys f := expect_nonneg fun _ _ => ENNReal.toReal_nonneg
theorem overKeys_mono {c : ℝ} (hg : ∀ rho, ∀ s ∈ Stock.key.support, g rho s ≤ c)
    (h : ∀ rho, ∀ s ∈ Stock.key.support, f rho s ≤ g rho s) : overKeys f ≤ overKeys g :=
  expect_le_expect fun rho _ => ENNReal.toReal_mono (key_ne_top hg rho)
    (mean_mono _ fun s hs => ENNReal.ofReal_le_ofReal (h rho s hs))
theorem overKeys_const {c : ℝ} (hc : 0 ≤ c) : overKeys (fun _ _ => c) = c := by
  simp only [overKeys, mean_const, ENNReal.toReal_ofReal hc]
  exact expect_const univ_nonempty c
theorem overKeys_le {c : ℝ} (hc : 0 ≤ c) (hf : ∀ rho, ∀ s ∈ Stock.key.support, f rho s ≤ c) : overKeys f ≤ c :=
  (overKeys_mono (g := fun _ _ => c) (fun _ _ _ => le_rfl) hf).trans (overKeys_const hc).le
theorem overKeys_mul {c : ℝ} (hc : 0 ≤ c) (f : Rho → Pair → ℝ) :
    overKeys (fun rho s => c * f rho s) = c * overKeys f := by
  simp only [overKeys, ENNReal.ofReal_mul hc, mean_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, mul_expect]
theorem overKeys_add {c : ℝ} (hf : ∀ rho, ∀ s ∈ Stock.key.support, 0 ≤ f rho s ∧ f rho s ≤ c)
    (hg : ∀ rho, ∀ s ∈ Stock.key.support, 0 ≤ g rho s ∧ g rho s ≤ c) :
    overKeys (fun rho s => f rho s + g rho s) = overKeys f + overKeys g := by
  unfold overKeys
  rw [← expect_add_distrib]
  refine expect_congr rfl fun rho _ => ?_
  rw [← ENNReal.toReal_add (key_ne_top (fun r s hs => (hf r s hs).2) rho) (key_ne_top (fun r s hs => (hg r s hs).2) rho),
    ← mean_add]
  exact congrArg _ (mean_congr _ fun s hs => ENNReal.ofReal_add (hf rho s hs).1 (hg rho s hs).1)
/-- A value that reads the seed alone. -/
theorem overKeys_seed {m : Rho → ℝ} (hm : ∀ rho, 0 ≤ m rho) : overKeys (fun rho _ => m rho) = 𝔼 rho, m rho := by
  simp only [overKeys, mean_const, ENNReal.toReal_ofReal (hm _)]

theorem load_mem (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : 0 ≤ load H t mu ∧ load H t mu ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (expect_nonneg fun _ _ => Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _))
    (by norm_num)), min_le_left _ _⟩
theorem worstRate_mem (H : Bytes → Out) (E : Rho → Mat) (msg : Bytes) : 0 ≤ worstRate H E msg ∧ worstRate H E msg ≤ 1 :=
  ⟨overKeys_nonneg _, overKeys_le zero_le_one fun _ _ _ => (worst_mem ..).2⟩
theorem meanLoad_mem (H : Bytes → Out) (E : Rho → Mat) (msg : Bytes) : 0 ≤ meanLoad H E msg ∧ meanLoad H E msg ≤ 1 :=
  ⟨overKeys_nonneg _, overKeys_le zero_le_one fun _ _ _ => (load_mem ..).2⟩
end GyreHelped.Witness.Rate
