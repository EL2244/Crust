import Nunatak.Proof.Rate.Game
import Nunatak.Proof.Rate.Energy
import Nunatak.Proof.Rate.LowMoment
import Nunatak.Proof.Rate.KeyUniform
/-! # A number at a stock key

For one seed and key, a run signs with chance at least an eighth of the share of whole challenges, less `0.147` times a load that
grows with the squares of `c t₀`, less the term for the matrix. Over a uniform table `t` is uniform for most keys, the challenge
reads `t₁` alone, and the load has a mean under `0.4896`. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common Common.Regularity RateProof
open Finset hiding image
open Gyre.Online (law_map law_sample pr_eq_law)
open scoped BigOperators ENNReal

/-- The share of whole challenges on `μ`. -/
def wholeAt (H : Bytes → Out) (mu : Bytes) : ℝ := 𝔼 w1 : Vec 6 (ZMod 16), if Whole (cOf H mu w1) then 1 else 0
/-- The mean sum of the squares of `c t₀` over the whole challenges on `μ`. -/
def energyAt (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : ℝ :=
  𝔼 w1 : Vec 6 (ZMod 16), if Whole (cOf H mu w1) then ((∑ k, scale (cOf H mu w1) (low t) k ^ 2 : ℤ) : ℝ) else 0
/-- The load: the energy on a scale where `1` leaves no bound. -/
def loadAt (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : ℝ := min 1 (1.15141e-12 * energyAt H mu t)

theorem wholeAt_mem (H : Bytes → Out) (mu : Bytes) : 0 ≤ wholeAt H mu ∧ wholeAt H mu ≤ 1 :=
  ⟨expect_nonneg fun _ _ => by split_ifs <;> norm_num, expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num⟩
theorem energyAt_nonneg (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : 0 ≤ energyAt H mu t :=
  expect_nonneg fun _ _ => by
    split_ifs
    · exact Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    · exact le_rfl
theorem loadAt_mem (H : Bytes → Out) (mu : Bytes) (t : Vec 6 Fq) : 0 ≤ loadAt H mu t ∧ loadAt H mu t ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by norm_num) (energyAt_nonneg H mu t)), min_le_left _ _⟩

theorem mean_fewHints {α : Type} [Fintype α] (w : α → Prop) (e : α → ℝ) : (𝔼 a, if w a then fewHints (e a) else 0) =
    0.859602 * (𝔼 a, if w a then (1 : ℝ) else 0) - 1.15141e-12 * 𝔼 a, if w a then e a else 0 := by
  rw [mul_expect, mul_expect, ← expect_sub_distrib]
  refine expect_congr rfl fun a _ => ?_
  split_ifs
  · unfold fewHints; ring
  · ring

theorem rate_real {w e ε S : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (ε0 : 0 ≤ ε) (s0 : 0 ≤ S)
    (h : 147 / 1000 * (0.859602 * w - e) - 7 / 2 * (ε / 2) ≤ S) : w / 8 - (0.147 * min 1 e + 7 / 4 * ε) ≤ S := by
  rcases le_total 1 e with l | l
  · rw [min_eq_left l]; linarith
  · rw [min_eq_right l]; linarith

/-- The rate of one run for one seed and key. -/
theorem run_load {M : EtaMac} (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (st : State M) (v : Holdings M) (msg : Bytes) (hR : R.Named)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    wholeAt H (fixedMu H (.of a (image a.2 s)) msg) / 8 -
      (0.147 * loadAt H (fixedMu H (.of a (image a.2 s)) msg) (image a.2 s) + 7 / 4 * coarse a.2) ≤
      signsFrom R H E p a s piece st v msg := by
  refine rate_real (wholeAt_mem _ _).1 (wholeAt_mem _ _).2 (coarse_nonneg _) ENNReal.toReal_nonneg ?_
  rw [signsFrom_eq R H E p a s piece st v msg h1 h2 hsum, mean_comm]
  refine (ENNReal.ofReal_le_iff_le_toReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _)).1
    (le_mean _ fun y _ => ?_)
  have h := good_rate_energy (H := H) (A := a.2) ⟨h1, h2⟩ (fixedMu H (.of a (image a.2 s)) msg) (hidden p v) v.X
    (update v.P (hidden p v) y)
  rw [mean_fewHints, ← toReal_mean_ind (α := NoncePiece)] at h
  refine le_trans ((ENNReal.ofReal_le_iff_le_toReal (mean_ind_ne_top _ _)).2 h) (mean_ind_mono _ fun x _ hx => ?_)
  exact ⟨passesBoth_of_roomy hR H a s piece v.roles _ _ _ msg hsum _ rfl hx.2.1 hx.2.2, hx.1⟩

theorem split_real {k w S l ε : ℝ} (k0 : 0 ≤ k) (l0 : 0 ≤ l) (h : k * w ≤ S + k * 8 * min 1 (0.147 * l + ε)) :
    k * w ≤ S + k * 1.176 * l + k * 8 * min 1 ε := by
  have m : min 1 (0.147 * l + ε) ≤ 0.147 * l + min 1 ε := by
    rcases le_total 1 ε with g | g
    · rw [min_eq_left g]; linarith [min_le_left 1 (0.147 * l + ε)]
    · rw [min_eq_right g]; exact min_le_right _ _
  linarith [mul_le_mul_of_nonneg_left m k0]

/-- A bound on a support passes to the means. -/
theorem mean_linear {β : Type} (d : PMF β) (L S m : β → ℝ) (k c e : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hS : ∀ b, 0 ≤ S b ∧ S b ≤ 1) (hm : ∀ b, 0 ≤ m b ∧ m b ≤ 1) (h : ∀ b ∈ d.support, k * L b ≤ S b + c * m b + e) :
    k * (mean d fun b => .ofReal (L b)).toReal ≤
      (mean d fun b => .ofReal (S b)).toReal + c * (mean d fun b => .ofReal (m b)).toReal + e := by
  have t1 := mean_ne_top d fun b => ENNReal.ofReal_le_one.2 (hS b).2
  have t2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (mean_ne_top d fun b => ENNReal.ofReal_le_one.2 (hm b).2)
  have t3 := ENNReal.add_ne_top.2 ⟨t1, t2⟩
  rw [← ENNReal.toReal_ofReal_mul _ _ hk, ← ENNReal.toReal_ofReal_mul _ _ hc, ← ENNReal.toReal_add t1 t2,
    ← ENNReal.toReal_ofReal he, ← ENNReal.toReal_add t3 ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t3, ENNReal.ofReal_ne_top⟩) ?_
  rw [← mean_mul, ← mean_mul, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun b hb => ?_
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (hS b).1 (mul_nonneg hc (hm b).1),
    ← ENNReal.ofReal_add (add_nonneg (hS b).1 (mul_nonneg hc (hm b).1)) he]
  exact ENNReal.ofReal_le_ofReal (h b hb)

/-- A chance after key generation, as a mean over the seed. -/
theorem pr_seeded (H : Bytes → Out) (E : Rho → Mat) (u : Rho × Mat → Pair → (World.plain H E).Prog Prop) :
    (World.plain H E).Pr (do let a ← (World.plain H E).matrix; let s ← sample Stock.key; u a s) =
      𝔼 rho, (mean Stock.key fun s => .ofReal ((World.plain H E).Pr (u (rho, E rho) s))).toReal :=
  (pr_keyed H E u).trans (expect_toReal _ fun _ => mean_ne_top _ fun _ => ENNReal.ofReal_le_one.2 (pr_mem H E _).2).symm

theorem pr_whole (H : Bytes → Out) (E : Rho → Mat) (mu : Bytes) : (World.plain H E).Pr (do
    let w1 ← sample (unif (Vec 6 (ZMod 16)))
    pure (Whole (cOf H mu w1))) = wholeAt H mu := by
  rw [pr_fixed, wholeAt, ← toReal_mean_ind]
  simp only [fixedLaw_bind, fixedLaw_sample, fixedLaw_pure, mean_bind, mean_pure]

/-- `μ` from the seed and `t₁`. -/
def seedMu (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (rho : Rho) (t1 : Vec 6 (Fin 1024)) : Bytes :=
  fixedMu H ⟨rho, 0, t1⟩ (msg rho t1)
/-- The mean load over the key, at a seed and a matrix. -/
def keyLoad (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (rho : Rho) (A : Mat) : ℝ :=
  (mean Stock.key fun s => .ofReal (loadAt H (seedMu H msg rho (high (image A s))) (image A s))).toReal

/-- The bound for one table. -/
theorem game_load {M : EtaMac} (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (named : Key → Party → ModPair)
    (v : Key → ℕ → Holdings M) (msg : Rho → Vec 6 (Fin 1024) → Bytes) (N : ℕ) (hR : R.Named) :
    (1 - (7 / 8) ^ N) * wholeShare H E (fun k => msg k.1.1 (high k.2)) ≤
      signsInGame R H E p named v (fun k => msg k.1.1 (high k.2)) N +
        (1 - (7 / 8) ^ N) * (1.176 * (𝔼 rho, keyLoad H msg rho (E rho)) + 8 * matrixTerm E) := by
  unfold wholeShare signsInGame matrixTerm
  dsimp only
  rw [pr_seeded H E fun a s => do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Whole (cOf H (fixedMu H (.of a (image a.2 s)) (msg a.1 (high (image a.2 s)))) w1)),
    pr_seeded H E fun a s => signed R (.plain H E) p a s
      (update (named (a, image a.2 s)) p ((modq s.1, modq s.2) - ∑ p' ∈ univ.erase p, named (a, image a.2 s) p'))
      (honestRuns (.plain H E) (msg a.1 (high (image a.2 s))) N 0 0 0 (v (a, image a.2 s))) ⟨[], [], [], []⟩
      (msg a.1 (high (image a.2 s))), mul_expect _ _ (1.176 : ℝ), mul_expect _ _ (8 : ℝ), ← expect_add_distrib]
  refine expect_linear _ _ _ _ _ fun rho => ?_
  have k0 := seven_le N
  rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc]
  refine mean_linear Stock.key _ _ _ _ _ _ k0 (mul_nonneg k0 (by norm_num))
    (mul_nonneg (mul_nonneg k0 (by norm_num)) (term_mem _).1) (fun _ => pr_mem H E _) (fun _ => loadAt_mem _ _ _)
    fun s hs => ?_
  have hs' := Stock.key_short hs
  rw [pr_whole]
  exact split_real k0 (loadAt_mem _ _ _).1 (runs_real N (wholeAt_mem _ _).2
    (add_nonneg (mul_nonneg (by norm_num) (loadAt_mem _ _ _).1) (mul_nonneg (by norm_num) (coarse_nonneg _))) (pr_mem H E _).1
    (repeats R H E M p (rho, E rho) s _ ⟨[], [], [], []⟩ _ _ N _ hs'.1 hs'.2 (sum_update_piece _ _ _) fun i =>
      run_load R H E p (rho, E rho) s _ ⟨[], [], [], []⟩ _ _ hR hs'.1 hs'.2 (sum_update_piece _ _ _)))

theorem load_uniform (H : Bytes → Out) (mu : Vec 6 (Fin 1024) → Bytes) :
    𝔼 t : Vec 6 Fq, loadAt H (mu (high t)) t ≤ 0.485205 := by
  refine (expect_le_expect fun t _ => min_le_right _ _).trans ?_
  rw [← mul_expect]
  have h : 𝔼 t : Vec 6 Fq, energyAt H (mu (high t)) t ≤ 421400000000 := by
    unfold energyAt
    rw [expect_comm]
    refine expect_le univ_nonempty fun w1 _ => energy_mean (fun t1 => cOf H (mu t1) w1) fun t1 k => ?_
    rcases sampleInBall_trit (H (ctOf H (mu t1) w1)) k with e | e | e <;> rw [cOf, e] <;> norm_num
  generalize 𝔼 t : Vec 6 Fq, energyAt H (mu (high t)) t = x at h ⊢
  linarith

theorem entry_table {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Nonempty α] (f : ι → α → ℝ) (b : ℝ)
    (h : ∀ i, 𝔼 A, f i A ≤ b) : 𝔼 E : ι → α, 𝔼 i, f i (E i) ≤ b := by
  rw [Finset.expect_comm]
  exact Finset.expect_le univ_nonempty fun i _ => (expect_entry i (f i)).trans_le (h i)

theorem keyLoad_table (H : Bytes → Out) (msg : Rho → Vec 6 (Fin 1024) → Bytes) :
    𝔼 E : Rho → Mat, 𝔼 rho, keyLoad H msg rho (E rho) ≤ 0.485205 + 256 / 9 ^ 5 :=
  entry_table (keyLoad H msg) _ fun rho =>
    (key_mean_le (fun t => loadAt H (seedMu H msg rho (high t)) t) (fun _ => (loadAt_mem _ _ _).1)
      fun _ => (loadAt_mem _ _ _).2).trans (add_le_add (load_uniform H (seedMu H msg rho)) le_rfl)

/-- **A number at a stock key.** -/
theorem stockKeyRate : StockKeyRate := by
  intro R H M p named v msg N hR
  have h := expect_linear _ _ _ _ _ fun E => game_load R H E p named v msg N hR
  rw [expect_add_distrib, ← mul_expect, ← mul_expect] at h
  have t := matrixTerm_table
  have l := keyLoad_table H msg
  have k0 := seven_le N
  dsimp only
  generalize 𝔼 E, matrixTerm E = ε at h t
  generalize 𝔼 E : Rho → Mat, 𝔼 rho, keyLoad H msg rho (E rho) = x at h l
  generalize 𝔼 E, wholeShare H E (fun k => msg k.1.1 (high k.2)) = w at h ⊢
  generalize 𝔼 E, signsInGame R H E p named v (fun k => msg k.1.1 (high k.2)) N = S at h ⊢
  have e : (1 : ℝ) / 2 ^ 188 ≤ 1 / 100000 := by norm_num
  have b : 1.176 * x + 8 * ε ≤ 0.576 := by linarith
  linarith [mul_le_mul_of_nonneg_left b k0]
end Nunatak.Protocol
