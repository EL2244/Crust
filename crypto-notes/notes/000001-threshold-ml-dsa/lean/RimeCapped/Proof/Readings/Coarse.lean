import RimeCapped.Proof.BasicsGrid
import RimeCapped.Proof.Prices.Cosets
/-! # The coarse draw: its masses, the chance to keep it, and its index -/
noncomputable section
namespace RimeCapped
open Finset hiding image
open Classical Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {e N : ℝ}

/-- The share and the bound on the normaliser are those of the signer or those of the simulator. -/
abbrev Row.Side (ρ : Row) (e N : ℝ) : Prop := (e, N) ∈ [(0, ρ.NA), (ρ.η, ρ.NA')]
theorem Row.side_signer (ρ : Row) : ρ.Side 0 ρ.NA := by simp [Side]
theorem Row.side_simulator (ρ : Row) : ρ.Side ρ.η ρ.NA' := by simp [Side]
theorem Fit.dvd (F : Fit ρ κ) : (ρ.L : ℕ) ∣ 523776 := (Dvd.intro _ rfl).trans F.sizes.2.2.2
theorem Fit.eta_lt_one (F : Fit ρ κ) : ρ.η < 1 := by linarith [F.smoothing.1.1, F.smoothing.1.2.2]
theorem Fit.share (F : Fit ρ κ) (S : ρ.Side e N) : 0 ≤ e ∧ e ≤ ρ.η := by
  have := F.shares.2.2.1
  simp only [Side, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at S
  rcases S with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [this]
theorem Fit.e1_sub_le (F : Fit ρ κ) : κ.e1 - 1 ≤ 1 / 2 ^ 28 := by
  obtain ⟨-, ⟨a, b⟩, -⟩ := F.smoothing
  rw [Choice.e1, sub_le_iff_le_add, div_le_iff₀ (by linarith [F.eps_lt_one])]; nlinarith
theorem Fit.e1_pos (F : Fit ρ κ) : 0 < κ.e1 := zero_lt_one.trans_le F.one_le_e1
/-- The variances of a coarse draw. -/
def Row.broad (ρ : Row) (e : ℝ) : Centre := (fun _ => (1 - e) * ρ.V1, fun _ => ρ.VA - e * ρ.VB)
theorem Fit.broad_pos (F : Fit ρ κ) (S : ρ.Side e N) : Positive (ρ.broad e) := by
  obtain ⟨h0, h1⟩ := F.share S; obtain ⟨a, b, c⟩ := F.variances; have := F.eta_lt_one
  exact ⟨fun _ => mul_pos (by linarith) a, fun _ => show 0 < ρ.VA - e * ρ.VB by nlinarith⟩
theorem Fit.bound_pos (F : Fit ρ κ) (S : ρ.Side e N) : 0 < N :=
  pos_of_normaliser_le ((F.broad_pos S).2 0) ((F.coarse _ S).1 0)
variable (t : Vec 6 Fq) (h : Centre)

theorem coarse_prod (y : Pair) : ρ.coarse e N A t h (some y) = (∏ i, gauss √((1 - e) * ρ.V1) (h.1 i) (y.1 i)) *
    ∏ p, roundTo ρ.dA (ρ.VA - e * ρ.VB) N ((A.app (modq y.1) - t) p) (h.2 p) (some (y.2 p)) := by
  rw [← mean_ind_eq, coarse, mean_bind', mean, tsum_eq_single y.1, Gauss.each_eq, ← every_each_some, map_apply', mean_bind']
  · refine congrArg₂ (· * ·) rfl (mean_congr _ fun x _ => (mean_pure' _ _).trans (ind_congr ?_))
    cases every x <;> simp [Prod.ext_iff]
  · intro z hz
    rw [mean_bind', mean_congr (g' := fun _ => 0), mean_const, mul_zero]
    refine fun x _ => (mean_pure' _ _).trans (ind_neg ?_)
    cases every x <;> simp [Prod.ext_iff, hz]
/-- The product of the normalisers of the first part and of the bounds N. -/
def Row.scaleOf (ρ : Row) (e N : ℝ) (h : Centre) : ℝ := (∏ i, total ((1 - e) * ρ.V1) (h.1 i)) * N ^ 1536
theorem Fit.scaleOf_pos (F : Fit ρ κ) (S : ρ.Side e N) : 0 < ρ.scaleOf e N h :=
  mul_pos (prod_pos fun i _ => total_pos ((F.broad_pos S).1 i) _) (pow_pos (F.bound_pos S) _)
/-- **The mass of a coarse draw.** -/
theorem coarse_some (F : Fit ρ κ) (S : ρ.Side e N) (y : Pair) : ρ.coarse e N A t h (some y) =
    if ∀ p, OnGrid ρ.dA ((image A y - t) p) then .ofReal (bell (ρ.broad e) (cast y - h) / ρ.scaleOf e N h) else 0 := by
  have P := F.broad_pos S; have hN := F.bound_pos S
  have g (p) : (A.app (modq y.1) - t) p + (y.2 p : Fq) = (image A y - t) p := by simp [image, modq]; ring
  rw [coarse_prod]
  have v1 : 0 < (1 - e) * ρ.V1 := P.1 0
  have v2 : 0 < ρ.VA - e * ρ.VB := P.2 0
  have b (a) : normaliser ρ.dA (ρ.VA - e * ρ.VB) a ≤ N := (F.coarse _ S).1 a
  simp only [gauss_sqrt v1, roundTo_some v2 (b _), g]
  by_cases c : ∀ p, OnGrid ρ.dA ((image A y - t) p)
  swap
  · obtain ⟨p, hp⟩ := not_forall.1 c
    rw [if_neg c, prod_eq_zero (mem_univ p) (if_neg hp), mul_zero]
  simp only [if_pos c, if_pos (c _)]
  have n1 (i) : 0 ≤ dens ((1 - e) * ρ.V1) (y.1 i - h.1 i) / total ((1 - e) * ρ.V1) (h.1 i) :=
    div_nonneg (dens_nonneg _ _) (total_pos (P.1 0) _).le
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => n1 i, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => div_nonneg (dens_nonneg _ _) hN.le,
    ← ENNReal.ofReal_mul (prod_nonneg fun i _ => n1 i), prod_div_distrib, prod_div_distrib, div_mul_div_comm, prod_const, card_univ,
    Fintype.card_fin]
  rfl
theorem grid_iff (F : Fit ρ κ) (y : Pair) (k : ρ.Index) :
    image A y = point k + t ↔ (∀ p, OnGrid ρ.dA ((image A y - t) p)) ∧ index (image A y - t) = k := by
  rw [← eq_point_iff F.dvd, sub_eq_iff_eq_add]
/-- A sum over pairs on the grid, split by the index. -/
theorem tsum_grid (F : Fit ρ κ) (f : Pair → ℝ≥0∞) : (∑' y : Pair, if ∀ p, OnGrid ρ.dA ((image A y - t) p) then f y else 0) =
    ∑ k : ρ.Index, ∑' y, if image A y = point k + t then f y else 0 := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun y => ?_
  simp only [grid_iff t F, ite_and]
  split_ifs with c
  · rw [sum_ite_eq, if_pos (mem_univ _)]
  · exact sum_const_zero.symm
/-- The sum of the coarse weights over the cosets of all points of the grid. -/
def Row.gridSum (ρ : Row) (e : ℝ) (A : Mat) (t : Vec 6 Fq) (h : Centre) : ℝ := ∑ k : ρ.Index, cosetReal A (ρ.broad e) h (point k + t)
theorem tsum_coset_div {V : Centre} (P : Positive V) {c : ℝ} (hc : 0 < c) (w : Vec 6 Fq) :
    (∑' y : Pair, if image A y = w then ENNReal.ofReal (bell V (cast y - h) / c) else 0) = .ofReal (cosetReal A V h w / c) := by
  rw [ENNReal.ofReal_div_of_pos hc, ← P.tsum_coset, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  split_ifs
  exacts [(ENNReal.ofReal_div_of_pos hc).trans (div_eq_mul_inv _ _), (zero_mul _).symm]
theorem cosetReal_nonneg (V : Centre) (w : Vec 6 Fq) : 0 ≤ cosetReal A V h w :=
  tsum_nonneg fun _ => by split_ifs; exacts [bell_nonneg _ _, le_rfl]
theorem isSome_coarse (F : Fit ρ κ) (S : ρ.Side e N) :
    (Option.isSome <$> ρ.coarse e N A t h) true = .ofReal (ρ.gridSum e A t h / ρ.scaleOf e N h) := by
  have c := F.scaleOf_pos h S
  simp only [isSome_true, coarse_some t h F S]
  rw [tsum_grid t F, gridSum, sum_div, ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (cosetReal_nonneg _ _ _) c.le]
  exact sum_congr rfl fun k _ => tsum_coset_div h (F.broad_pos S) c _
theorem rate_mem {a b c ε s Z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (e0 : 0 ≤ ε) (e1 : ε < 1) (lo : a * ((1 - ε) / b) ≤ s)
    (hi : s ≤ a * ((1 + ε) / b)) (hZ : |Z - 1| ≤ ε) :
    a / (b * c) / ((1 + ε) / (1 - ε)) ≤ s / (Z * c) ∧ s / (Z * c) ≤ (1 + ε) / (1 - ε) * (a / (b * c)) := by
  obtain ⟨z1, z2⟩ := abs_le.1 hZ
  have : 0 < Z := by linarith
  have : 0 < 1 - ε := by linarith
  constructor
  · calc _ = a * ((1 - ε) / b) / ((1 + ε) * c) := by field_simp
      _ ≤ _ := by gcongr; exacts [le_trans (by positivity) lo, by linarith]
  · calc _ ≤ a * ((1 + ε) / b) / ((1 - ε) * c) := by gcongr; linarith
      _ = _ := by field_simp

variable (F : Fit ρ κ) (G : Good ρ κ A) (S : ρ.Side e N) (I : Places ρ.m)
include F S I
theorem Fit.above_broad : Above κ I (ρ.broad e) := F.above_coarse (F.share S).1 (F.share S).2 I
theorem Fit.above_lowered : Above κ I (lowered e I) := F.above (F.share S).1 (F.share S).2 I
include G
theorem gridSum_mem : (16 * ρ.L) ^ 1536 * ((1 - κ.ε) / q ^ 1536) ≤ ρ.gridSum e A t h ∧
    ρ.gridSum e A t h ≤ (16 * ρ.L) ^ 1536 * ((1 + κ.ε) / q ^ 1536) := by
  have c : ((#(univ : Finset ρ.Index) : ℕ) : ℝ) = (16 * ρ.L) ^ 1536 := by rw [card_univ, card_index]; push_cast; rfl
  rw [← c, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact ⟨card_nsmul_le_sum _ _ _ fun k _ => le_cosetReal F G (F.above_broad S I) _ _,
    sum_le_card_nsmul _ _ _ fun k _ => cosetReal_le F G (F.above_broad S I) _ _⟩
theorem gridSum_pos : 0 < ρ.gridSum e A t h :=
  sum_pos (fun _ _ => cosetReal_pos F G (F.above_broad S I) _ _) univ_nonempty
/-- **The chance to keep a draw** lies within e₁ of a fixed rate. -/
theorem keep_mem : .ofReal ((16 * ρ.L / (q * N)) ^ 1536 / κ.e1) ≤ (Option.isSome <$> ρ.coarse e N A t h) true ∧
    (Option.isSome <$> ρ.coarse e N A t h) true ≤ .ofReal (κ.e1 * (16 * ρ.L / (q * N)) ^ 1536) := by
  obtain ⟨lo, hi⟩ := gridSum_mem t h F G S I
  have := rate_mem (by positivity) qpow_pos (pow_pos (F.bound_pos S) 1536) F.smoothing.2.1.1 F.eps_lt_one lo hi
    (first_prod_abs F G (F.above_broad S I) h.1)
  rw [isSome_coarse t h F S, div_pow, mul_pow (q : ℝ)]
  exact ⟨ENNReal.ofReal_le_ofReal this.1, ENNReal.ofReal_le_ofReal this.2⟩
/-- A draw is kept with a chance of at least 0.05. -/
theorem keep_ge : .ofReal 0.05 ≤ (Option.isSome <$> ρ.coarse e N A t h) true := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (keep_mem t h F G S I).1
  refine le_trans ?_ (div_le_div_of_nonneg_right (F.coarse _ S).2 F.e1_pos.le)
  rw [le_div_iff₀ F.e1_pos]; linarith [F.e1_sub_le]
theorem keep_ne_zero : (Option.isSome <$> ρ.coarse e N A t h) true ≠ 0 :=
  ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le (keep_ge t h F G S I)).ne'
/-- The rounding process stops with a chance under 2^-300. -/
theorem coarse_stop : tries (ρ.coarse e N A t h) 4096 none ≤ .ofReal (1 / 2 ^ 300) := tries_stop (keep_ge t h F G S I)
/-- **The mass of a kept draw.** -/
theorem kept_apply (y : Pair) : sure (ρ.coarse e N A t h) y =
    if ∀ p, OnGrid ρ.dA ((image A y - t) p) then .ofReal (bell (ρ.broad e) (cast y - h) / ρ.gridSum e A t h) else 0 := by
  have c := F.scaleOf_pos h S
  rw [sure_apply (keep_ne_zero t h F G S I), coarse_some t h F S, isSome_coarse t h F S]
  split_ifs
  · rw [← ENNReal.ofReal_div_of_pos (div_pos (gridSum_pos t h F G S I) c), div_div_div_cancel_right₀ c.ne']
  · simp
theorem kept_onGrid {y : Pair} (hy : y ∈ (sure (ρ.coarse e N A t h)).support) (p : Place) : OnGrid ρ.dA ((image A y - t) p) := by
  by_contra c
  exact hy (by rw [kept_apply t h F G S I, if_neg fun a => c (a p)])
theorem kept_point {y : Pair} (hy : y ∈ (sure (ρ.coarse e N A t h)).support) :
    point (index (image A y - t) : ρ.Index) = image A y - t := point_index F.dvd (kept_onGrid t h F G S I hy)
/-- The mass of a kept draw with the index k. -/
theorem kept_index (y : Pair) (k : ρ.Index) : sure (ρ.coarse e N A t h) y * ind (index (image A y - t) = k) =
    if image A y = point k + t then .ofReal (bell (ρ.broad e) (cast y - h) / ρ.gridSum e A t h) else 0 := by
  simp only [kept_apply t h F G S I, grid_iff t F, ind, ite_and]
  split_ifs <;> simp
/-- The mass of the index k. -/
theorem index_apply (k : ρ.Index) : ((fun y => index (image A y - t)) <$> sure (ρ.coarse e N A t h)) k =
    .ofReal (cosetReal A (ρ.broad e) h (point k + t) / ρ.gridSum e A t h) := by
  rw [map_apply', mean, ← tsum_coset_div h (F.broad_pos S) (gridSum_pos t h F G S I)]
  exact tsum_congr fun y => kept_index t h F G S I y k
/-- **The index is nearly uniform.** -/
theorem index_within : Within κ.e1 ((fun y => index (image A y - t)) <$> sure (ρ.coarse e N A t h)) (unif ρ.Index) := by
  have s := gridSum_pos t h F G S I
  have c : (0 : ℝ) < Fintype.card ρ.Index := Nat.cast_pos.2 Fintype.card_pos
  have r (k k' : ρ.Index) := cosetReal_ratio F G (F.above_broad S I) (F.above_broad S I) h h (point k + t) (point k' + t)
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> rw [index_apply t h F G S I, unif_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos c,
    ← ENNReal.ofReal_mul F.e1_pos.le] <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [← div_eq_mul_inv, div_le_div_iff₀ s c, gridSum, mul_sum, mul_comm, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun k' _ => r k k'
  · rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ c s, one_mul, mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun k' _ => r k' k
end RimeCapped
