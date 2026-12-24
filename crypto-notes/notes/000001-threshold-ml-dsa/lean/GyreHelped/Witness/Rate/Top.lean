import GyreHelped.Witness.Rate.Link
import GyreHelped.Witness.Rate.OneSided
import Common.Regularity.Main
import GyreHelped.Witness.LayerGame
import Nunatak.Proof.Rate.StockKey
/-! # An attempt passes often

For fixed masks and dither, a uniform wide nonce passes at least `κ` times as often as a nonce of the stock range fits the windows
(`count_passes`). A nonce fits as often as with a uniform `A y`, less `fine A` (`gap_fine`), and `κ ≤ 7/2`. With a uniform
`A y` the share of draws with at most 55 hints falls at most linearly with the sum of the squares of `c t₀`. Over a uniform table in
place of ExpandA, `t` is uniform for all but `256/9^5` of the keys, and the challenge reads `t₁` alone. -/
noncomputable section
namespace GyreHelped.Witness.Rate
open Classical Common Common.Regularity
open Finset hiding image
open Gyre.Online (cOf ctOf muOf Short kappaRange)
open Nunatak.Protocol (toReal_mean_ind mean_fewHints entry_table expect_table pr_seeded pr_mem)
open Nunatak.Protocol.RateProof (Windows fewHints ideal_energy cast_natAbs_sq energy_le key_mean_le)
open scoped BigOperators ENNReal

theorem fine_nonneg (A : Mat) : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
theorem term_mem (A : Mat) : 0 ≤ min 1 (7 / 4 * fine A) ∧ min 1 (7 / 4 * fine A) ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by norm_num) (fine_nonneg _)), min_le_left _ _⟩
theorem matrixTerm_nonneg (E : Rho → Mat) : 0 ≤ matrixTerm E := expect_nonneg fun _ _ => (term_mem _).1
theorem matrixTerm_table : 𝔼 E, matrixTerm E ≤ 1 / 2 ^ 188 := by
  refine expect_table (ι := Rho) (fun A => 7 / 4 * fine A) _ ?_
  rw [← mul_expect]
  have h := Common.Regularity.Main.meanFine.2
  have e : (1 : ℝ) / 2 ^ 395 ≤ 1 / 2 ^ 189 := by gcongr <;> norm_num
  generalize (1 : ℝ) / 2 ^ 395 = x at h e
  generalize 𝔼 A, fine A = y at h ⊢
  norm_num at e ⊢
  linarith

/-- The mean sum of the squares of `c t₀` over uniform high bits. -/
def energy (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ :=
  𝔼 w1 : Vec 6 (ZMod 16), ((∑ k, scale (cOf H mu w1) (low t) k ^ 2 : ℤ) : ℝ)

theorem weighed_eq (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (e : Pair) :
    (windows H A s mu e).weighed = 0.859602 - 1.15141e-12 * energy H (image A s) mu := by
  have h := mean_fewHints (fun _ : Vec 6 (ZMod 16) => True)
    fun w1 => ((∑ k, scale (cOf H mu w1) (low (image A s)) k ^ 2 : ℤ) : ℝ)
  simp only [if_true, Fintype.expect_const, mul_one] at h
  rw [energy, ← h]
  unfold Windows.weighed
  refine expect_congr rfl fun a _ => ?_
  rw [← cast_natAbs_sq]
  simp only [windows]
  exact if_pos trivial

/-- The rate for fixed masks and dither. -/
theorem rate_fixed {H : Bytes → Out} {A : Mat} {s e : Pair} (hs : Short s) (he : InRange e) (d : Vec 6 Fq) (mu : Bytes)
    (u : Vec 6 (ZMod 16)) : 147 / 1000 * (0.859602 - 1.15141e-12 * energy H (image A s) mu) - 7 / 2 * fine A ≤
      𝔼 xi, if (tryOut H A s d mu e xi u).2.isSome = true then (1 : ℝ) else 0 := by
  have h1 := ideal_energy (windows_placed (H := H) (A := A) (mu := mu) hs he) (windows_ends hs)
  have h2 := gap_fine A _ (windows_placed (H := H) (A := A) (mu := mu) hs he)
  have h3 := count_passes (H := H) (A := A) (mu := mu) (d := d) (e := e) hs u
  rw [weighed_eq] at h1
  have k := kappaRange
  have p := fine_nonneg A
  have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans k.1)
  have h5 := mul_le_mul_of_nonneg_right k.2 p
  rw [mul_sub] at h4
  linarith

theorem load_real {x ε S : ℝ} (ε0 : 0 ≤ ε) (s0 : 0 ≤ S) (h : 147 / 1000 * (0.859602 - 1.15141e-12 * x) - 7 / 2 * ε ≤ S) :
    (1 - min 1 (x / 740000000000)) / 8 - 7 / 2 * ε ≤ S := by
  rcases le_total 1 (x / 740000000000) with l | l
  · rw [min_eq_left l]; linarith
  · rw [min_eq_right l]; linarith

/-- **An attempt passes often.** -/
theorem often : Often := by
  intro H A s d mu h1 h2
  refine load_real (fine_nonneg A) (passRate_mem H A s d mu).1 ?_
  refine (ENNReal.ofReal_le_ofReal_iff (passRate_mem H A s d mu).1).1 ?_
  rw [ofReal_passRate]
  refine le_mean _ fun e he => ?_
  rw [mean_comm]
  refine le_mean _ fun u _ => ?_
  have h := rate_fixed (H := H) (A := A) ⟨h1, h2⟩ (inRange_of_mem he) d mu u
  rw [← toReal_mean_ind] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (mean_ind_ne_top _ _)).2 h

theorem floor_real {l ε S : ℝ} (l0 : 0 ≤ l) (s0 : 0 ≤ S) (h : (1 - l) / 8 - 7 / 2 * ε ≤ S) :
    1 / 8 ≤ S + (1 / 8 * l + 2 * min 1 (7 / 4 * ε)) := by
  rcases le_total 1 (7 / 4 * ε) with g | g
  · rw [min_eq_left g]; linarith
  · rw [min_eq_right g]; linarith

/-- **Under a fresh key.** -/
theorem floor : Floor := by
  intro H E msg
  have hl (rho s) := load_mem H (image (E rho) s) (muAt H E msg rho s)
  have hw (rho s) := worst_mem H (E rho) s (muAt H E msg rho s)
  have hm (rho) := term_mem (E rho)
  have h := overKeys_mono (f := fun _ _ => 1 / 8) (c := 4)
    (g := fun rho s => (⨅ d, passRate H (E rho) s d (muAt H E msg rho s)) +
      (1 / 8 * load H (image (E rho) s) (muAt H E msg rho s) + 2 * min 1 (7 / 4 * fine (E rho))))
    (fun rho s _ => by linarith [(hl rho s).2, (hw rho s).2, (hm rho).2]) fun rho s hs =>
      floor_real (hl rho s).1 (hw rho s).1 (le_worst fun d => often H _ s d _ (Stock.key_short hs).1 (Stock.key_short hs).2)
  rw [overKeys_const (by norm_num),
    overKeys_add (c := 3) (fun rho s _ => ⟨(hw rho s).1, by linarith [(hw rho s).2]⟩)
      fun rho s _ => ⟨by linarith [(hl rho s).1, (hm rho).1], by linarith [(hl rho s).2, (hm rho).2]⟩,
    overKeys_add (c := 2) (fun rho s _ => ⟨by linarith [(hl rho s).1], by linarith [(hl rho s).2]⟩)
      fun rho _ _ => ⟨by linarith [(hm rho).1], by linarith [(hm rho).2]⟩,
    overKeys_mul (by norm_num), overKeys_mul (by norm_num), overKeys_seed fun rho => (hm rho).1] at h
  unfold meanLoad matrixTerm worstRate
  linarith

/-- Over a uniform `t`, and a `μ` that reads `t₁` alone, the load has a mean under `0.5695`. -/
theorem load_uniform (H : Bytes → Out) (mu : Vec 6 (Fin 1024) → Bytes) : 𝔼 t : Vec 6 Fq, load H t (mu (high t)) ≤ 0.5695 := by
  refine (expect_le_expect fun t _ => min_le_right _ _).trans ?_
  rw [← expect_div]
  have h : 𝔼 t : Vec 6 Fq, energy H t (mu (high t)) ≤ 421400000000 := by
    unfold energy
    rw [expect_comm]
    refine expect_le univ_nonempty fun w1 _ => energy_le (fun t1 => cOf H (mu t1) w1) fun t1 => ?_
    refine le_trans (sum_le_sum fun k _ => ?_) (sampleInBall_sum (H (ctOf H (mu t1) w1)))
    rcases sampleInBall_trit (H (ctOf H (mu t1) w1)) k with e | e | e <;> rw [cOf, e] <;> norm_num
  change (𝔼 t : Vec 6 Fq, energy H t (mu (high t))) / 740000000000 ≤ _
  generalize 𝔼 t : Vec 6 Fq, energy H t (mu (high t)) = x at h ⊢
  linarith

/-- The mean load over the key, at a seed and a matrix. -/
def keyLoad (H : Bytes → Out) (msg : Bytes) (rho : Rho) (A : Mat) : ℝ :=
  (mean Stock.key fun s => .ofReal (load H (image A s) (muOf H ⟨rho, 0, high (image A s)⟩ msg))).toReal

theorem meanLoad_table (H : Bytes → Out) (msg : Bytes) : 𝔼 E, meanLoad H E msg ≤ 0.575 := by
  have h : 𝔼 E : Rho → Mat, 𝔼 rho, keyLoad H msg rho (E rho) ≤ 0.5695 + 256 / 9 ^ 5 :=
    entry_table (keyLoad H msg) _ fun rho =>
      (key_mean_le (fun t => load H t (muOf H ⟨rho, 0, high t⟩ msg)) (fun _ => (load_mem ..).1)
        fun _ => (load_mem ..).2).trans (add_le_add (load_uniform H fun t1 => muOf H ⟨rho, 0, t1⟩ msg) le_rfl)
  have e (E : Rho → Mat) : meanLoad H E msg = 𝔼 rho, keyLoad H msg rho (E rho) := rfl
  simp only [e]
  exact h.trans (by norm_num)

/-- **A uniform table for ExpandA.** -/
theorem table : Table := by
  intro H msg
  refine ⟨meanLoad_table H msg, ?_⟩
  have h : 𝔼 E, ((1 - meanLoad H E msg) / 8 - 2 * matrixTerm E) ≤ 𝔼 E, worstRate H E msg :=
    expect_le_expect fun E _ => floor H E msg
  rw [expect_sub_distrib, ← expect_div, expect_sub_distrib, Fintype.expect_const, ← mul_expect] at h
  have l := meanLoad_table H msg
  have t := matrixTerm_table
  generalize 𝔼 E, meanLoad H E msg = x at h l
  generalize 𝔼 E, matrixTerm E = y at h t
  generalize 𝔼 E, worstRate H E msg = z at h ⊢
  have e : (1 : ℝ) / 2 ^ 188 ≤ 1 / 100000 := by norm_num
  linarith

/-- **The premise can be met.** -/
theorem met : Met := by
  intro H msg
  have h : 𝔼 E, (meanLoad H E msg + 2 ^ 100 * matrixTerm E) ≤ 3 / 5 := by
    rw [expect_add_distrib, ← mul_expect]
    have l := meanLoad_table H msg
    have t := matrixTerm_table
    generalize 𝔼 E, meanLoad H E msg = x at l ⊢
    generalize 𝔼 E, matrixTerm E = y at t ⊢
    have e : (2 : ℝ) ^ 100 * (1 / 2 ^ 188) ≤ 1 / 100 := by norm_num
    have := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 2 ^ 100 by positivity)
    linarith
  obtain ⟨E, -, hE⟩ := exists_le_of_expect_le univ_nonempty h
  have m0 := matrixTerm_nonneg E
  have l0 := (meanLoad_mem H E msg).1
  refine ⟨E, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 ^ 100 by positivity) m0], ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Under the premise, one attempt under a fresh key passes with chance at least `1/21`, after any `D`. -/
theorem regular_rate {H : Bytes → Out} {E : Rho → Mat} {msg : Bytes} (h : Regular H E msg) : 1 / 21 ≤ worstRate H E msg := by
  have f := floor H E msg
  have e : (1 : ℝ) / 2 ^ 100 ≤ 1 / 1000 := by norm_num
  linarith [h.1, h.2]

/-- The rate after the worst `D` is at most the rate of one attempt under a fresh key after any fixed `D`, the rate to which the
signing layer's witness ties its run (`LayerGame.signs_rate`). -/
theorem worst_le_single (H : Bytes → Out) (E : Rho → Mat) (msg : Bytes) (d : Vec 6 Fq) :
    worstRate H E msg ≤ (Layer.W H E).Pr (LayerGame.single H E d msg fun _ o => pure (o.isSome = true)) := by
  refine le_trans (overKeys_mono (c := 1) (g := fun rho s => passRate H (E rho) s d (muAt H E msg rho s))
    (fun _ _ _ => (passRate_mem ..).2) fun rho s _ => worst_le ..) (le_of_eq ?_)
  exact (pr_seeded H E fun a s => do
    let r ← attempt (Layer.W H E).hash a.2 s d (← digest (Layer.W H E).hash (PK.of a (image a.2 s)) msg)
    pure (r.2.isSome = true)).symm
end GyreHelped.Witness.Rate
