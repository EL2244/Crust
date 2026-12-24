import Nunatak.Proof.Rate.Top
import Nunatak.Proof.Honest.Repeats
/-! # From key generation on

For one seed and key with the good share `g` and the term `ε` for the matrix, each run signs with chance at least `g/8 - ε`. The
function `(1 - x/8)^N` is convex, so `N` runs sign with chance at least `(1 - (7/8)^N) (g - 8 ε)`. This bound is linear in `g` and
`ε`, and passes to the means over the seed, the key and the table. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Function Common Common.Regularity RateProof
open Finset hiding image
open LowerBounds.Exact (law)
open Gyre.Online (law_bind law_pure law_sample law_map pr_eq_law)
open scoped BigOperators ENNReal

section Game
variable (H : Bytes → Out) (E : Rho → Mat)
theorem fixedLaw_sample {α : Type} (d : PMF α) : fixedLaw H E (sample d) = d := law_sample d
theorem fixedLaw_matrix : fixedLaw H E (World.plain H E).matrix = (unif Rho).map fun rho => (rho, E rho) :=
  (law_map _ _).trans (congrArg _ (law_sample _))
theorem pr_fixed (u : (World.plain H E).Prog Prop) : (World.plain H E).Pr u = (mean (fixedLaw H E u) ind).toReal := by
  rw [mean_ind_true]; rfl
theorem ofReal_pr (u : (World.plain H E).Prog Prop) :
    ENNReal.ofReal ((World.plain H E).Pr u) = mean (fixedLaw H E u) ind := by
  rw [pr_fixed, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]

/-- A chance after key generation is a mean over the seed and the key. -/
theorem pr_keyed (u : Rho × Mat → Pair → (World.plain H E).Prog Prop) :
    (World.plain H E).Pr (do let a ← (World.plain H E).matrix; let s ← sample Stock.key; u a s) =
      (mean (unif Rho) fun rho => mean Stock.key fun s => .ofReal ((World.plain H E).Pr (u (rho, E rho) s))).toReal := by
  rw [pr_fixed]
  simp only [fixedLaw_bind, fixedLaw_matrix, fixedLaw_sample, mean_bind, mean_map, ofReal_pr]
end Game

theorem goodShare_le_one (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : goodShare H t mu ≤ 1 := by
  rw [goodShare_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact mean_ind_le_one _ _)

/-- A bound for each seed and key gives a bound on the means. -/
theorem mean_two {α β : Type} [Fintype α] [Nonempty α] (d : PMF β) (L S : α → β → ℝ) (m : α → ℝ) (k c : ℝ) (hk : 0 ≤ k)
    (hc : 0 ≤ c) (hS : ∀ a b, 0 ≤ S a b ∧ S a b ≤ 1) (hm : ∀ a, 0 ≤ m a ∧ m a ≤ 1)
    (h : ∀ a, ∀ b ∈ d.support, k * L a b ≤ S a b + c * m a) :
    k * (mean (unif α) fun a => mean d fun b => .ofReal (L a b)).toReal ≤
      (mean (unif α) fun a => mean d fun b => .ofReal (S a b)).toReal + c * 𝔼 a, m a := by
  have em : 𝔼 a, m a = (mean (unif α) fun a => .ofReal (m a)).toReal := by
    rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ENNReal.ofReal_ne_top, ENNReal.toReal_natCast,
      Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (sum_congr rfl fun a _ => (ENNReal.toReal_ofReal (hm a).1).symm)
  have s1 (a : α) : (mean d fun b => ENNReal.ofReal (S a b)) ≤ 1 :=
    mean_le_one _ fun b => ENNReal.ofReal_le_one.2 (hS a b).2
  have m1 (a : α) : ENNReal.ofReal (m a) ≤ 1 := ENNReal.ofReal_le_one.2 (hm a).2
  have t1 := mean_ne_top (unif α) s1
  have t2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (mean_ne_top (unif α) m1)
  rw [em, ← ENNReal.toReal_ofReal_mul _ _ hk, ← ENNReal.toReal_ofReal_mul _ _ hc, ← ENNReal.toReal_add t1 t2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) ?_
  rw [← mean_mul, ← mean_mul, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_mul, ← mean_add_const]
  refine mean_mono _ fun b hb => ?_
  rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (hS a b).1 (mul_nonneg hc (hm a).1)]
  exact ENNReal.ofReal_le_ofReal (h a b hb)

/-- A chord of a convex function. -/
theorem chord (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (N : ℕ) : (1 - (7 / 8) ^ N) * x ≤ 1 - (1 - x / 8) ^ N := by
  have h := (convexOn_pow (𝕜 := ℝ) N).2 (x := 1) (y := 7 / 8) (by norm_num) (by norm_num) (sub_nonneg.2 h1) h0
    (sub_add_cancel _ _)
  simp only [smul_eq_mul, one_pow] at h
  rw [show (1 - x) * 1 + x * (7 / 8) = 1 - x / 8 by ring] at h
  linarith

theorem seven_le (N : ℕ) : (0 : ℝ) ≤ 1 - (7 / 8) ^ N := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
theorem term_mem (A : Mat) : 0 ≤ min 1 (7 / 4 * coarse A) ∧ min 1 (7 / 4 * coarse A) ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by norm_num) (coarse_nonneg _)), min_le_left _ _⟩
theorem matrixTerm_nonneg (E : Rho → Mat) : 0 ≤ matrixTerm E := expect_nonneg fun _ _ => (term_mem _).1
theorem pr_mem (H : Bytes → Out) (E : Rho → Mat) (u : (World.plain H E).Prog Prop) :
    0 ≤ (World.plain H E).Pr u ∧ (World.plain H E).Pr u ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.ofReal_le_one.1 (by rw [ofReal_pr]; exact mean_le_one _ ind_le_one)⟩

theorem runs_real {g ε S : ℝ} (N : ℕ) (g1 : g ≤ 1) (e0 : 0 ≤ ε) (s0 : 0 ≤ S) (many : 1 - (1 - (g / 8 - ε)) ^ N ≤ S) :
    (1 - (7 / 8) ^ N) * g ≤ S + (1 - (7 / 8) ^ N) * 8 * min 1 ε := by
  have k0 := seven_le N
  rcases le_total g (8 * min 1 ε) with l | l
  · linarith [mul_le_mul_of_nonneg_left l k0]
  have e : min 1 ε = ε := min_eq_right (by
    by_contra h
    rw [min_eq_left (not_le.1 h).le] at l
    linarith)
  rw [e] at l ⊢
  have h := chord (g - 8 * ε) (by linarith) (by linarith) N
  rw [show (g - 8 * ε) / 8 = g / 8 - ε by ring] at h
  linarith

/-- The bound for one seed and key. -/
theorem runs_ge {M : EtaMac} (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (v : ℕ → Holdings M) (msg : Bytes) (N : ℕ) (hR : R.Named)
    (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hsum : ∑ p, piece p = (modq s.1, modq s.2)) :
    (1 - (7 / 8) ^ N) * goodShare H (image a.2 s) (fixedMu H (.of a (image a.2 s)) msg) ≤
      (World.plain H E).Pr (signed R (.plain H E) p a s piece (honestRuns (.plain H E) msg N 0 0 0 v) ⟨[], [], [], []⟩ msg) +
        (1 - (7 / 8) ^ N) * 8 * min 1 (7 / 4 * coarse a.2) := by
  exact runs_real N (goodShare_le_one _ _ _) (mul_nonneg (by norm_num) (coarse_nonneg _)) (pr_mem H E _).1
    (repeats R H E M p a s piece ⟨[], [], [], []⟩ v msg N _ h1 h2 hsum fun i =>
      honestRate R H E M p a s piece ⟨[], [], [], []⟩ (v i) msg hR h1 h2 hsum)

/-- The bound for the whole game, in the form of a product. -/
theorem game_ge {M : EtaMac} (R : EarlyRule) (H : Bytes → Out) (E : Rho → Mat) (p : Party) (named : Key → Party → ModPair)
    (v : Key → ℕ → Holdings M) (msg : Key → Bytes) (N : ℕ) (hR : R.Named) :
    (1 - (7 / 8) ^ N) * meanShare H E msg ≤ signsInGame R H E p named v msg N + (1 - (7 / 8) ^ N) * 8 * matrixTerm E := by
  unfold meanShare signsInGame matrixTerm
  dsimp only
  rw [pr_keyed H E fun a s => do
      let w1 ← sample (unif (Vec 6 (ZMod 16)))
      pure (Whole (cOf H (fixedMu H (.of a (image a.2 s)) (msg (a, image a.2 s))) w1) ∧
        CalmChallenge (image a.2 s) (cOf H (fixedMu H (.of a (image a.2 s)) (msg (a, image a.2 s))) w1)),
    pr_keyed H E fun a s => signed R (.plain H E) p a s
      (update (named (a, image a.2 s)) p ((modq s.1, modq s.2) - ∑ p' ∈ univ.erase p, named (a, image a.2 s) p'))
      (honestRuns (.plain H E) (msg (a, image a.2 s)) N 0 0 0 (v (a, image a.2 s))) ⟨[], [], [], []⟩ (msg (a, image a.2 s))]
  refine mean_two Stock.key _ _ (fun rho => min 1 (7 / 4 * coarse (E rho))) _ _ (seven_le N)
    (mul_nonneg (seven_le N) (by norm_num)) (fun _ _ => pr_mem H E _) (fun rho => term_mem _) fun rho s hs => ?_
  have hs' := Stock.key_short hs
  exact runs_ge R H E p (rho, E rho) s _ _ _ N hR hs'.1 hs'.2 (sum_update_piece _ _ _)

/-- **The whole game.** -/
theorem gameRate : GameRate := by
  intro R H E M p named v msg hR
  have h := game_ge R H E p named v msg 1 hR
  rw [pow_one] at h
  linarith

/-- **Repeated runs of the whole game.** -/
theorem gameRepeats : GameRepeats := by
  intro R H E M p named v msg N hR
  have h := game_ge R H E p named v msg N hR
  have p0 : (0 : ℝ) ≤ (7 / 8) ^ N := by positivity
  have m0 := mul_nonneg p0 (matrixTerm_nonneg E)
  dsimp only
  linarith

/-- One entry of a uniform table is uniform. -/
theorem expect_entry {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (i : ι) (f : α → ℝ) :
    (𝔼 E : ι → α, f (E i)) = 𝔼 A, f A := by
  refine (Finset.expect_equiv (s := univ) (t := univ) (g := fun z => f z.1) (Equiv.funSplitAt i α)
    (by simp) (fun _ _ => rfl)).trans ?_
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun A _ => Finset.expect_const univ_nonempty (f A)
theorem expect_table {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Nonempty α] (f : α → ℝ) (b : ℝ)
    (h : 𝔼 A, f A ≤ b) : 𝔼 E : ι → α, 𝔼 i, min 1 (f (E i)) ≤ b := by
  rw [Finset.expect_comm]
  refine Finset.expect_le univ_nonempty fun i _ => le_trans ?_ h
  rw [← expect_entry i f]
  exact Finset.expect_le_expect fun E _ => min_le_right _ _
theorem matrixTerm_table : 𝔼 E, matrixTerm E ≤ 1 / 2 ^ 188 :=
  expect_table (ι := Rho) (fun A => 7 / 4 * coarse A) _ coarseSmall.2

/-- A bound that is linear in three functions passes to their means. -/
theorem expect_linear {α : Type} [Fintype α] (f g h : α → ℝ) (k c : ℝ) (hl : ∀ a, k * f a ≤ g a + c * h a) :
    k * 𝔼 a, f a ≤ (𝔼 a, g a) + c * 𝔼 a, h a := by
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun a _ => hl a

/-- **A uniform table for ExpandA.** -/
theorem tableRate : TableRate := by
  intro R H M p named v msg hR
  have h (N : ℕ) := expect_linear (fun E => meanShare H E msg) (fun E => signsInGame R H E p named v msg N) matrixTerm _ _
    fun E => game_ge R H E p named v msg N hR
  have t := matrixTerm_table
  have t0 : 0 ≤ 𝔼 E, matrixTerm E := expect_nonneg fun E _ => matrixTerm_nonneg E
  dsimp only
  generalize 𝔼 E, matrixTerm E = ε at h t t0 ⊢
  generalize 𝔼 E, meanShare H E msg = m at h ⊢
  have e : (1 : ℝ) / 2 ^ 185 = 8 * (1 / 2 ^ 188) := by norm_num
  refine ⟨t, ?_, fun N => ?_⟩
  · have h1 := h 1
    rw [pow_one] at h1
    linarith
  · have hN := h N
    have p0 : (0 : ℝ) ≤ (7 / 8) ^ N := by positivity
    have m0 := mul_nonneg p0 t0
    linarith
end Nunatak.Protocol
