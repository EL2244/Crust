import RimeCapped.Statement.Any.Bound
import RimeCapped.Proof.Embed.Rounded
import RimeCapped.Proof.Early.Cells
/-! # Any T of N: the hidden piece given the estimates and the copy

The estimates of groups of holders show the hidden piece under independent Gaussian noises. Given them and the copy, it is exactly a grid Gaussian. -/
noncomputable section
namespace RimeCapped.Any.Embed
open Classical MeasureTheory Real Finset Function Common Common.Gauss RimeCapped.Embed
open JointTest (around)
open scoped ENNReal

/-- One part of the piece, under a prior of variance γ σ² and noises of the variances v σ². -/
theorem bayes_noises {k : ℕ} {ι : Type} (S : Finset ι) {v : ι → ℝ} (hv : ∀ X ∈ S, 0 < v X) {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ)
    (d : ι → Fin k → ℤ) : let τ := √((1 / γ + ∑ X ∈ S, 1 / v X) / σ ^ 2)⁻¹
    ∃ z : ℝ≥0∞, ∀ a : Fin k → ℤ, (∏ i, gauss (1024 * √γ * σ) 0 (a i)) * ∏ X ∈ S, ∏ i, gauss (1024 * √(v X) * σ) 0 (d X i - a i) =
      z * ∏ i, gauss (1024 * τ) (1024 * (τ ^ 2 * ((∑ X ∈ S, 1 / v X * (d X i / 1024)) / σ ^ 2))) (a i) := by
  intro τ
  have hs : 0 < 1 / γ + ∑ X ∈ S, 1 / v X := add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg fun X h => (one_div_pos.2 (hv X h)).le)
  have hτ : τ ^ 2 = ((1 / γ + ∑ X ∈ S, 1 / v X) / σ ^ 2)⁻¹ := sq_sqrt (by positivity)
  have τ0 : 0 < τ := sqrt_pos.2 (by positivity)
  have sq {x : ℝ} (h : 0 < x) : (1024 * √x * σ) ^ 2 = 1024 ^ 2 * x * σ ^ 2 := by rw [mul_pow, mul_pow, sq_sqrt h.le]
  have noise (X) (i) : ∃ z : ℝ≥0∞, X ∈ S → ∀ x : ℤ, gauss (1024 * √(v X) * σ) 0 (d X i - x) =
      z * bell (1 / v X / (1024 ^ 2 * σ ^ 2)) (1 / v X * (d X i / 1024) / (1024 * σ ^ 2)) x := by
    by_cases h : X ∈ S; swap; · exact ⟨0, fun h' => absurd h' h⟩
    have := hv X h
    have n : 1024 * √(v X) * σ ≠ 0 := by positivity
    obtain ⟨z, -, -, e⟩ := gauss_eq_bell n (d X i)
    refine ⟨z, fun _ x => Eq.trans ?_ ((e x).trans ?_)⟩
    · rw [gauss_apply n, gauss_apply n, ← zero_add (d X i : ℝ), theta_add_int, rho, rho]; push_cast; congr 3; ring
    · rw [sq this]; congr 2 <;> field_simp
  choose z hz using noise
  choose z' hz' using fun i => gauss_mul_bell (s := 1024 * √γ * σ) (s' := 1024 * τ) (u := 0)
    (u' := 1024 * (τ ^ 2 * ((∑ X ∈ S, 1 / v X * (d X i / 1024)) / σ ^ 2))) (P := ∑ X ∈ S, 1 / v X / (1024 ^ 2 * σ ^ 2))
    (b := ∑ X ∈ S, 1 / v X * (d X i / 1024) / (1024 * σ ^ 2)) (by positivity) (by positivity)
    (by rw [mul_pow, hτ, sq hγ, ← sum_div]; field_simp) (by rw [← sum_div]; field_simp; ring)
  refine ⟨∏ i, (∏ X ∈ S, z X i) * z' i, fun a => ?_⟩
  rw [prod_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_congr rfl fun X h => hz X i h (a i), prod_mul_distrib, bell_prod, mul_left_comm, hz', mul_assoc]

theorem mean_redraw {ι β : Type} [Fintype ι] [i : DecidableEq ι] (P : ι → PMF β) (j : ι) (g : (ι → β) → ℝ≥0∞) :
    mean (indep P) g = mean (indep P) fun s => mean (P j) fun b => g (update s j b) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  have := mean_indep_update P j (P j) g
  rwa [update_eq_self, mean_comm] at this

variable {G : Sharing} (D : Draws G)
instance : Countable (Key G) :=
  Function.Injective.countable (f := fun k : Key G => (k.piece, k.estimate)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
/-- The laws of the pieces and of the noises in Game 6 of proofs/rime-capped-any.md. -/
def pieces (U : PieceSet G) : PMF Pair := if U = G.C then exactPiece G else sure D.piece
def noises (X : Group G) : PMF Pair := if Disjoint G.C.1 X.1 then exactNoise G #X.1 else sure (D.noise #X.1)
/-- The hidden piece a at each group of holders, and the noises with it. -/
def lift (G : Sharing) (a : Pair) (X : Group G) : Pair := if Disjoint G.C.1 X.1 then a else 0
def seen (a : Pair) : PMF (Group G → Pair) := (indep (noises D)).map (· + lift G a)
/-- The evidence, from the noises with the hidden piece. -/
def weighed (d : Group G → Pair) : Centre := ∑ X ∈ inner G, (1 / G.v #X.1) • real (d X)
theorem mean_mixed (H : Key G → Pair → Centre → ℝ≥0∞) : (mean D.mixed fun k => H k.shown (k.piece G.C) k.evidence) =
    mean (indep (pieces D)) fun x => mean (exactPiece G) fun a => mean (seen D a) fun d =>
      H (.of (update x G.C 0) d) a (weighed d) := by
  have e0 : D.mixed = keys (pieces D) (noises D) := rfl
  rw [e0, keys, mean_bind', mean_redraw _ G.C, pieces, if_pos rfl]
  refine congrArg _ (funext fun x => congrArg _ (funext fun a => ?_))
  rw [mean_bind', seen, mean_map]
  refine congrArg _ (funext fun ξ => ?_)
  have est (X : Group G) : ∑ U with Disjoint U.1 X.1, update x G.C a U = ∑ U with Disjoint U.1 X.1, update x G.C 0 U + lift G a X := by
    have u : update x G.C a = update x G.C 0 + Pi.single G.C a := by
      funext U; by_cases h : U = G.C
      · subst h; simp
      · simp [h]
    simp only [u, Pi.add_apply, sum_add_distrib, sum_pi_single', lift, mem_filter, mem_univ, true_and]
  have sh : (Key.of (update x G.C a) ξ).shown = .of (update x G.C 0) (ξ + lift G a) := by
    simp only [Key.shown, Key.of, update_idem, est, Pi.add_apply, add_assoc, add_comm (ξ _)]
  have ev : (Key.of (update x G.C a) ξ).evidence = weighed (ξ + lift G a) := by
    rw [Key.evidence, sh]
    simp only [Key.of, est, Pi.zero_apply, add_zero, add_assoc, add_sub_cancel_left, weighed, Pi.add_apply, add_comm (ξ _)]
  rw [mean_pure', sh, ev]
  exact congrArg (H _ · _) (update_self ..)

/-- The row whose widths are those of the hidden piece given the estimates, with the budget g Π. -/
def given (G : Sharing) : Row := { pooled G with
  σ1 := √((1 / G.γ + ∑ X ∈ inner G, 1 / G.v #X.1) / G.σ1 ^ 2)⁻¹, σ2 := √((1 / G.γ + ∑ X ∈ inner G, 1 / G.v #X.1) / G.σ2 ^ 2)⁻¹ }
def scaled (G : Sharing) (y : Centre) : Centre := (fun i => y.1 i / G.σ1 ^ 2, fun i => y.2 i / G.σ2 ^ 2)
def back (d : Group G → Pair) : PMF Pair := around (1024 * (given G).σ1, 1024 * (given G).σ2) (start (given G) (scaled G (weighed d)))
variable {κ : Choice} {ℓ : ℕ} (fit : Fit G κ ℓ)
include fit
theorem v_pos (X : Group G) : 0 < G.v #X.1 := (fit.sizes.2.2 _ X.2).2.2
theorem precision_pos : 0 < 1 / G.γ + ∑ X ∈ inner G, 1 / G.v #X.1 :=
  add_pos_of_pos_of_nonneg (one_div_pos.2 fit.widths.2.2.1) (sum_nonneg fun X _ => (one_div_pos.2 (v_pos fit X)).le)
/-- The groups of holders of a size k are at most the sets of k among the g holders. -/
theorem precision_le : 1 / G.γ + ∑ X ∈ inner G, 1 / G.v #X.1 ≤ 1 := by
  refine le_trans (add_le_add le_rfl ?_) fit.widths.2.2.2.1
  rw [← sum_fiberwise_of_maps_to (g := fun X : Group G => #X.1) (t := G.sizes) fun X _ => X.2]
  refine sum_le_sum fun k hk => ?_
  rw [sum_congr rfl (g := fun _ => 1 / G.v k) fun X h => by rw [(mem_filter.1 h).2], sum_const, nsmul_eq_mul, mul_one_div]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (fit.sizes.2.2 k hk).2.2.le
  have c : #G.C.1ᶜ = holders G := by
    have := fit.sizes.1; have := fit.sizes.2.1
    rw [card_compl, G.C.2, Fintype.card_fin, holders]; omega
  rw [← c, ← card_powersetCard]
  refine card_le_card_of_injOn (·.1) (fun X h => ?_) fun _ _ _ _ => Subtype.ext
  have h := mem_filter.1 (mem_coe.1 h)
  exact mem_coe.2 (mem_powersetCard.2 ⟨subset_compl_iff_disjoint_left.2 (mem_filter.1 h.1).2, h.2⟩)
theorem bayes_seen (grid : ¬ G.stock) (d : Group G → Pair) : ∃ z, ∀ a, exactPiece G a * seen D a d = z * back d a := by
  obtain ⟨z1, h1⟩ := bayes_noises (inner G) (fun X _ => v_pos fit X) fit.widths.2.2.1 fit.widths.1 fun X => (d X).1
  obtain ⟨z2, h2⟩ := bayes_noises (inner G) (fun X _ => v_pos fit X) fit.widths.2.2.1 fit.widths.2.1 fun X => (d X).2
  refine ⟨z1 * z2 * ∏ X with ¬ Disjoint G.C.1 X.1, sure (D.noise #X.1) (d X), fun a => ?_⟩
  have e : seen D a d = (∏ X ∈ inner G, exactNoise G #X.1 (d X - a)) * ∏ X with ¬ Disjoint G.C.1 X.1, sure (D.noise #X.1) (d X) := by
    refine (Subgaussian.map_equiv_apply _ (Equiv.addRight (lift G a)) d).trans ?_
    rw [indep_apply, ← prod_filter_mul_prod_filter_not univ fun X : Group G => Disjoint G.C.1 X.1]
    congr 1 <;> refine prod_congr rfl fun X h => ?_
    · simp [noises, lift, (mem_filter.1 h).2, sub_eq_add_neg]
    · simp [noises, lift, (mem_filter.1 h).2]
  have w1 (i) : (weighed d).1 i = ∑ X ∈ inner G, 1 / G.v #X.1 * ((d X).1 i / 1024) := by simp [weighed, Prod.fst_sum, real]
  have w2 (i) : (weighed d).2 i = ∑ X ∈ inner G, 1 / G.v #X.1 * ((d X).2 i / 1024) := by simp [weighed, Prod.snd_sum, real]
  rw [e, exactPiece, if_neg grid, ← mul_assoc, mul_right_comm (z1 * z2), back, around, indep₂_apply, mul_mul_mul_comm z1]
  simp only [exactNoise, gauss₂_apply, prod_mul_distrib, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, given, start, scaled, w1, w2]
  rw [mul_mul_mul_comm, h1, h2]
theorem given_pos : 0 < (given G).σ1 ∧ 0 < (given G).σ2 ∧ 0 ≤ (given G).pool1 ∧ 0 ≤ (given G).pool2 := by
  have := precision_pos fit; have := fit.widths.1; have := fit.widths.2.1
  obtain ⟨-, -, -, -, -, p1, p2⟩ := fit.row.1.shares
  exact ⟨sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity), mul_nonneg (Nat.cast_nonneg _) p1, mul_nonneg (Nat.cast_nonneg _) p2⟩
theorem kept_given : kept (given G).σ1 (given G).pool1 = posterior G G.σ1 G.ρ.pool1 ∧
    kept (given G).σ2 (given G).pool2 = posterior G G.σ2 G.ρ.pool2 := by
  have := precision_pos fit; have := fit.widths.1; have := fit.widths.2.1
  constructor <;> rw [kept, given, sq_sqrt (by positivity), one_div _⁻¹, inv_inv] <;> rfl
/-- **The posterior of the hidden piece.** -/
theorem posterior_mixed (grid : ¬ G.stock) (F : Key G → Centre → Pair → ℝ≥0∞) (hF : ∀ k x, Measurable (F k · x)) :
    (mean D.mixed fun k => ∫⁻ ω, F k.shown (noisy (given G) (real (k.piece G.C)) ω) (k.piece G.C) ∂standard) =
      mean D.mixed fun k => ∫⁻ ω, mean (around (widths (given G))
        (centre (given G) (scaled G k.evidence) (noisy (given G) (real (k.piece G.C)) ω)))
        (F k.shown (noisy (given G) (real (k.piece G.C)) ω)) ∂standard := by
  obtain ⟨s1, s2, p1, p2⟩ := given_pos fit
  rw [mean_mixed D fun k a _ => ∫⁻ ω, F k (noisy (given G) (real a) ω) a ∂standard,
    mean_mixed D fun k a y => ∫⁻ ω, mean (around (widths (given G)) (centre (given G) (scaled G y) (noisy (given G) (real a) ω)))
      (F k (noisy (given G) (real a) ω)) ∂standard]
  refine congrArg _ (funext fun x => (Subgaussian.mean_again _ _ back (bayes_seen D fit grid) _).trans
    (Eq.trans ?_ (Subgaussian.mean_again _ _ back (bayes_seen D fit grid) _).symm))
  exact congrArg _ (funext fun a => congrArg _ (funext fun d => RimeCapped.Embed.posterior s1 s2 p1 p2 _ _ (hF _)))
end RimeCapped.Any.Embed
