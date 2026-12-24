import RimeWider.Proof.Family
import Mathlib.LinearAlgebra.Matrix.DotProduct
/-! # Lemma 3, second half: all holder sets

Counts of sets give the eigenvector of each `PₖᵀPₖ` at the all-ones vector, hence `Θ⁻¹1 = 1/λ` for the eigenvalue `λ`
of `Θ`. That gives `ϱ²`, the centre and the direction of `HiddenSum` in closed form, and the split of the exponent at
the mean of the pieces. -/
noncomputable section
namespace RimeWider.Proof
open Finset RimeWider
open scoped Matrix

lemma card_sets (n k : ℕ) : (univ : Finset (Sets n k)).card = n.choose k := by
  rw [card_univ, Fintype.card_finset_len, Fintype.card_fin]

/-- The sets of `g` parties that contain a given set of `k ≤ g` parties number `C(n - k, g - k)`. -/
lemma card_supersets {n g k : ℕ} {K : Finset (Fin n)} (hK : K.card = k) (hkg : k ≤ g) :
    (univ.filter (fun V : Sets n g => K ⊆ V.1)).card = (n - k).choose (g - k) := by
  have hc : Kᶜ.card = n - k := by rw [card_compl, Fintype.card_fin, hK]
  rw [← hc, ← card_powersetCard]
  refine card_bij' (fun V _ => V.1 \ K) (fun W hW => ⟨K ∪ W, ?_⟩) ?_ ?_ ?_ ?_
  · obtain ⟨hWs, hWc⟩ := mem_powersetCard.1 hW
    rw [card_union_of_disjoint (disjoint_of_subset_right hWs disjoint_compl_right), hK, hWc]
    omega
  · intro V hV
    have hKV := (mem_filter.1 hV).2
    refine mem_powersetCard.2 ⟨?_, ?_⟩
    · intro x hx
      rw [mem_sdiff] at hx
      simpa using hx.2
    · rw [card_sdiff_of_subset hKV, V.2, hK]
  · intro W hW
    simp
  · intro V hV
    apply Subtype.ext
    simp [union_sdiff_of_subset (mem_filter.1 hV).2]
  · intro W hW
    obtain ⟨hWs, -⟩ := mem_powersetCard.1 hW
    simp [union_sdiff_cancel_left (disjoint_of_subset_right hWs disjoint_compl_right)]

/-- The sets of `k` parties inside a set of `g` parties number `C(g, k)`. -/
lemma card_subsets {n g k : ℕ} (V : Sets n g) :
    (univ.filter (fun K : Sets n k => K.1 ⊆ V.1)).card = g.choose k := by
  trans (powersetCard k V.1).card
  swap
  · rw [card_powersetCard, V.2]
  refine card_bij' (fun K _ => K.1) (fun W hW => ⟨W, (mem_powersetCard.1 hW).2⟩) ?_ ?_ ?_ ?_
  · intro K hK
    exact mem_powersetCard.2 ⟨(mem_filter.1 hK).2, K.2⟩
  · intro W hW
    exact mem_filter.2 ⟨mem_univ _, (mem_powersetCard.1 hW).1⟩
  · intro K _
    rfl
  · intro W _
    rfl

/-- `C(n, g) C(g, k) = C(n, k) C(n - k, g - k)`, in the reals. -/
lemma choose_cast {n g k : ℕ} (hkg : k ≤ g) :
    (n.choose g : ℝ) * g.choose k = n.choose k * (n - k).choose (g - k) := by
  exact_mod_cast Nat.choose_mul (n := n) (k := g) (s := k) hkg

lemma choose_pos' {n k : ℕ} (h : k ≤ n) : (0 : ℝ) < n.choose k := by
  exact_mod_cast Nat.choose_pos h

/-- The all-ones vector is an eigenvector of `PₖᵀPₖ`. -/
lemma gram_ones {n g k : ℕ} (hkg : k ≤ g) :
    ((incidence n g k)ᵀ * incidence n g k) *ᵥ (fun _ => 1) =
      fun _ => (g.choose k * (n - k).choose (g - k) : ℝ) := by
  funext V
  have h1 : ∀ K : Sets n k, ∑ V' : Sets n g, (if K.1 ⊆ V'.1 then (1 : ℝ) else 0) = (n - k).choose (g - k) := by
    intro K
    rw [sum_boole, card_supersets K.2 hkg]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, incidence, mul_one]
  rw [sum_comm]
  simp_rw [← mul_sum, h1, ← sum_mul, sum_boole, card_subsets V]

/-- The eigenvalue of the precision matrix at the all-ones vector. -/
def eig (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) : ℝ :=
  v⁻¹ + ∑ k ∈ ks, (σ k ^ 2)⁻¹ * (g.choose k * (n - k).choose (g - k) : ℝ)

lemma eig_pos {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    0 < eig n g v σ ks := by
  unfold eig
  have := inv_pos.2 hw.pos
  have : 0 ≤ ∑ k ∈ ks, (σ k ^ 2)⁻¹ * (g.choose k * (n - k).choose (g - k) : ℝ) :=
    sum_nonneg fun k _ => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (by positivity)
  linarith

lemma prec_ones {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    precisionMatrix n g v σ ks *ᵥ (fun _ => 1) = fun _ => eig n g v σ ks := by
  unfold precisionMatrix
  rw [Matrix.add_mulVec, Matrix.sum_mulVec]
  funext V
  simp only [Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.sum_apply, eig]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [gram_ones (hw.small k hk)]

lemma sumPrecision_eq {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    sumPrecision n g v σ ks = eig n g v σ ks / n.choose g := by
  have hH := choose_pos' hw.holders
  unfold sumPrecision eig
  rw [add_div, sum_div]
  congr 1
  · field_simp
  · refine sum_congr rfl fun k hk => ?_
    have hkg := hw.small k hk
    have hσ : σ k ^ 2 ≠ 0 := pow_ne_zero 2 (hw.noise k hk)
    have hnk := choose_pos' (hkg.trans hw.holders)
    have hc := choose_cast (n := n) hkg
    field_simp
    linear_combination ((g.choose k : ℝ) / σ k ^ 2) * hc

lemma sumPrecision_pos {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    0 < sumPrecision n g v σ ks := by
  rw [sumPrecision_eq hw]
  exact div_pos (eig_pos hw) (choose_pos' hw.holders)

/-- The precision matrix is invertible: its quadratic form is at least `|x|²/v`. -/
lemma prec_isUnit {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    IsUnit (precisionMatrix n g v σ ks).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hq : x ⬝ᵥ (precisionMatrix n g v σ ks *ᵥ x) =
      v⁻¹ * (x ⬝ᵥ x) + ∑ k ∈ ks, (σ k ^ 2)⁻¹ * ((incidence n g k *ᵥ x) ⬝ᵥ (incidence n g k *ᵥ x)) := by
    unfold precisionMatrix
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hself : ∀ w : Sets n g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => sum_nonneg fun i _ => mul_self_nonneg _
  have hself' : ∀ (k : ℕ) (w : Sets n k → ℝ), 0 ≤ w ⬝ᵥ w := fun _ w => sum_nonneg fun i _ => mul_self_nonneg _
  have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (hself x) (Ne.symm fun h => hx0 (dotProduct_self_eq_zero.1 h))
  have hsum : 0 ≤ ∑ k ∈ ks, (σ k ^ 2)⁻¹ * ((incidence n g k *ᵥ x) ⬝ᵥ (incidence n g k *ᵥ x)) :=
    sum_nonneg fun k _ => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (hself' k _)
  have : 0 < x ⬝ᵥ (precisionMatrix n g v σ ks *ᵥ x) := by
    rw [hq]
    have := mul_pos (inv_pos.2 hw.pos) hpos
    linarith
  rw [hx, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- `Θ⁻¹1 = 1/λ`. -/
lemma inv_ones {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    (precisionMatrix n g v σ ks)⁻¹ *ᵥ (fun _ => (1 : ℝ)) = fun _ => (eig n g v σ ks)⁻¹ := by
  set Q := precisionMatrix n g v σ ks
  have hμ := eig_pos hw
  have h1 : Q⁻¹ *ᵥ (Q *ᵥ fun _ => (1 : ℝ)) = fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (prec_isUnit hw), Matrix.one_mulVec]
  rw [prec_ones hw] at h1
  have h3 : (fun _ => eig n g v σ ks) = eig n g v σ ks • (fun _ : Sets n g => (1 : ℝ)) := by
    funext V; simp
  rw [h3, Matrix.mulVec_smul] at h1
  funext V
  have := congrFun h1 V
  simp only [Pi.smul_apply, smul_eq_mul] at this
  field_simp
  linarith

/-- The quadratic form of the inverse precision matrix at the all-ones vector. -/
lemma ones_inv {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    (fun _ => 1) ⬝ᵥ ((precisionMatrix n g v σ ks)⁻¹ *ᵥ fun _ => 1) = (sumPrecision n g v σ ks)⁻¹ := by
  rw [inv_ones hw, sumPrecision_eq hw]
  simp only [dotProduct, one_mul, sum_const, card_sets, nsmul_eq_mul]
  have := choose_pos' hw.holders
  have := eig_pos hw
  field_simp

/-! ## The split of the exponent -/

/-- The pieces' deviation from their mean. -/
def dev {n g : ℕ} (s : Sets n g → ℝ) : Sets n g → ℝ := fun V => s V - hiddenSum s / n.choose g

lemma hiddenSum_dev {n g : ℕ} (hg : g ≤ n) (s : Sets n g → ℝ) : hiddenSum (dev s) = 0 := by
  have hH := choose_pos' hg
  unfold hiddenSum dev
  rw [sum_sub_distrib, sum_const, card_sets, nsmul_eq_mul]
  field_simp
  unfold hiddenSum
  ring

lemma sq_sum_dev {n g : ℕ} (hg : g ≤ n) (s : Sets n g → ℝ) :
    ∑ V, s V ^ 2 = ∑ V, dev s V ^ 2 + hiddenSum s ^ 2 / n.choose g := by
  have hH := choose_pos' hg
  have h0 := hiddenSum_dev hg s
  have : ∀ V, s V = dev s V + hiddenSum s / n.choose g := fun V => by unfold dev; ring
  calc ∑ V, s V ^ 2 = ∑ V, (dev s V ^ 2 + 2 * (hiddenSum s / n.choose g) * dev s V +
        (hiddenSum s / n.choose g) ^ 2) := sum_congr rfl fun V _ => by rw [this V]; ring
    _ = ∑ V, dev s V ^ 2 + 2 * (hiddenSum s / n.choose g) * hiddenSum (dev s) +
        (n.choose g : ℝ) * (hiddenSum s / n.choose g) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_sets, nsmul_eq_mul]; rfl
    _ = _ := by rw [h0]; field_simp; ring

lemma heldBy_dev {n g k : ℕ} (hkg : k ≤ g) (s : Sets n g → ℝ) (K : Sets n k) :
    heldBy s K.1 = heldBy (dev s) K.1 + hiddenSum s / n.choose g * (n - k).choose (g - k) := by
  unfold heldBy
  have : ∀ V, s V = dev s V + hiddenSum s / n.choose g := fun V => by unfold dev; ring
  simp_rw [this]
  rw [sum_add_distrib, sum_const, card_supersets K.2 hkg, nsmul_eq_mul]
  ring_nf

lemma sum_heldBy {n g k : ℕ} (u : Sets n g → ℝ) :
    ∑ K : Sets n k, heldBy u K.1 = g.choose k * hiddenSum u := by
  unfold heldBy hiddenSum
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun V _ => ?_
  rw [← sum_filter, sum_const, card_subsets V, nsmul_eq_mul]

/-- One size of estimates: the square in the hidden sum, and the rest at the deviation. -/
lemma term_split {n g k : ℕ} (hkg : k ≤ g) (hg : g ≤ n) (s : Sets n g → ℝ) (yk : Sets n k → ℝ) :
    ∑ K : Sets n k, (yk K - heldBy s K.1) ^ 2 = ∑ K : Sets n k, (yk K - heldBy (dev s) K.1) ^ 2 +
      ((g.choose k : ℝ) ^ 2 / n.choose k * hiddenSum s ^ 2 -
        2 * (g.choose k / n.choose k) * hiddenSum s * ∑ K : Sets n k, yk K) := by
  have hH := choose_pos' hg
  have hnk := choose_pos' (hkg.trans hg)
  have hc := choose_cast (n := n) hkg
  have h0 : ∑ K : Sets n k, heldBy (dev s) K.1 = 0 := by rw [sum_heldBy, hiddenSum_dev hg, mul_zero]
  have key : ((n - k).choose (g - k) : ℝ) = n.choose g * g.choose k / n.choose k := by
    rw [hc]; field_simp
  have hcd : hiddenSum s / n.choose g * ((n - k).choose (g - k) : ℝ) = hiddenSum s * (g.choose k / n.choose k) := by
    rw [key]; field_simp
  set c := hiddenSum s / n.choose g
  set d : ℝ := ((n - k).choose (g - k) : ℝ)
  calc ∑ K : Sets n k, (yk K - heldBy s K.1) ^ 2
      = ∑ K : Sets n k, ((yk K - heldBy (dev s) K.1) ^ 2 - 2 * (c * d) * yk K
          + 2 * (c * d) * heldBy (dev s) K.1 + (c * d) ^ 2) :=
        sum_congr rfl fun K _ => by rw [heldBy_dev hkg s K]; ring
    _ = ∑ K : Sets n k, (yk K - heldBy (dev s) K.1) ^ 2 - 2 * (c * d) * ∑ K : Sets n k, yk K
          + 2 * (c * d) * ∑ K : Sets n k, heldBy (dev s) K.1 + (n.choose k : ℝ) * (c * d) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_sets,
          nsmul_eq_mul]
    _ = _ := by
        rw [h0, hcd]
        field_simp
        ring

/-- Part 4 of `RampSum`. -/
lemma split {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks)
    (s : Sets n g → ℝ) (y : (k : ℕ) → Sets n k → ℝ) :
    exponent v σ ks s y = sumPrecision n g v σ ks * (hiddenSum s - rampCentre n g v σ ks y) ^ 2
      + exponent v σ ks (fun V => s V - hiddenSum s / n.choose g) y
      - sumPrecision n g v σ ks * rampCentre n g v σ ks y ^ 2 := by
  have hP := sumPrecision_pos hw
  have hH := choose_pos' hw.holders
  have hv := hw.pos
  change exponent v σ ks s y = _ + exponent v σ ks (dev s) y - _
  have hk : ∀ k ∈ ks, ∑ K : Sets n k, (y k K - heldBy s K.1) ^ 2 / σ k ^ 2 =
      ∑ K : Sets n k, (y k K - heldBy (dev s) K.1) ^ 2 / σ k ^ 2 +
      ((g.choose k : ℝ) ^ 2 / (n.choose k * σ k ^ 2) * hiddenSum s ^ 2 -
        2 * ((g.choose k : ℝ) / (n.choose k * σ k ^ 2) * ∑ K : Sets n k, y k K) * hiddenSum s) := by
    intro k hk
    have hσ : σ k ^ 2 ≠ 0 := pow_ne_zero 2 (hw.noise k hk)
    rw [← sum_div, ← sum_div, term_split (hw.small k hk) hw.holders s (y k)]
    field_simp
  unfold exponent
  rw [sum_congr rfl hk, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
  have e1 : ∑ V, s V ^ 2 / v = ∑ V, dev s V ^ 2 / v + hiddenSum s ^ 2 / (n.choose g * v) := by
    rw [← sum_div, ← sum_div, sq_sum_dev hw.holders s]
    field_simp
  rw [e1]
  have hP0 := (sumPrecision_pos hw).ne'
  unfold rampCentre sumPrecision at *
  generalize ∑ V, dev s V ^ 2 / v = D
  generalize ∑ k ∈ ks, ∑ K : Sets n k, (y k K - heldBy (dev s) K.1) ^ 2 / σ k ^ 2 = E
  generalize ∑ k ∈ ks, (g.choose k : ℝ) / (n.choose k * σ k ^ 2) * ∑ K : Sets n k, y k K = b
  generalize ∑ k ∈ ks, (g.choose k : ℝ) ^ 2 / (n.choose k * σ k ^ 2) = A at *
  have hsq : ∀ P x Z : ℝ, P ≠ 0 → P * (x - b / P) ^ 2 + Z - P * (b / P) ^ 2 = P * x ^ 2 - 2 * b * x + Z := by
    intro P x Z hP
    field_simp
    ring
  rw [hsq _ _ _ hP0]
  ring

/-! ## The terms of `HiddenSum` for all holder sets -/

/-- The precision matrix is `HiddenSum`'s `Θ` for this family. -/
lemma prec_eq_theta (n g : ℕ) (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) :
    precisionMatrix n g v σ ks = Theta (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) := by
  unfold precisionMatrix Theta rampNoise
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

lemma incidence_mulVec {n g k : ℕ} (s : Sets n g → ℝ) (K : Sets n k) :
    (incidence n g k *ᵥ s) K = heldBy s K.1 := by
  simp only [Matrix.mulVec, dotProduct, incidence, heldBy, ite_mul, one_mul, zero_mul]
  rw [sum_filter]

lemma exponent_eq_any {n g : ℕ} (v : ℝ) (σ : ℕ → ℝ) (ks : Finset ℕ) (s : Sets n g → ℝ)
    (y : (k : ℕ) → Sets n k → ℝ) :
    exponent v σ ks s y = anyExponent (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) s y := by
  unfold exponent anyExponent rampNoise
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun K _ => ?_
  rw [incidence_mulVec, div_eq_inv_mul]

lemma spread_eq {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    spread (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) = (sumPrecision n g v σ ks)⁻¹ := by
  unfold spread
  rw [← prec_eq_theta]
  exact ones_inv hw

lemma centre_eq {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks)
    (y : (k : ℕ) → Sets n k → ℝ) :
    centre (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) y = rampCentre n g v σ ks y := by
  rw [centre_eq_dot, ← prec_eq_theta, inv_ones hw, dotProduct_sum]
  have hk : ∀ k ∈ ks, (fun _ => (eig n g v σ ks)⁻¹) ⬝ᵥ ((incidence n g k)ᵀ *ᵥ (rampNoise n σ k * y k)) =
      (eig n g v σ ks)⁻¹ * ((σ k ^ 2)⁻¹ * ((n - k).choose (g - k) : ℝ) * ∑ K : Sets n k, y k K) := by
    intro k hk
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hc : incidence n g k *ᵥ (fun _ => (eig n g v σ ks)⁻¹) =
        fun _ => (eig n g v σ ks)⁻¹ * ((n - k).choose (g - k) : ℝ) := by
      funext K
      rw [incidence_mulVec]
      unfold heldBy
      rw [sum_const, card_supersets K.2 (hw.small k hk), nsmul_eq_mul]
      ring
    rw [hc]
    simp only [dotProduct, rampNoise, Pi.mul_apply, mul_sum]
    exact sum_congr rfl fun K _ => by ring
  rw [sum_congr rfl hk]
  unfold rampCentre
  rw [sumPrecision_eq hw]
  have hE := (eig_pos hw).ne'
  have hH := (choose_pos' hw.holders).ne'
  rw [eq_div_iff (div_ne_zero hE hH), sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkg := hw.small k hk
  have hσ : σ k ^ 2 ≠ 0 := pow_ne_zero 2 (hw.noise k hk)
  have hnk := (choose_pos' (hkg.trans hw.holders)).ne'
  have hc := choose_cast (n := n) hkg
  have key : ((n - k).choose (g - k) : ℝ) = n.choose g * g.choose k / n.choose k := by
    rw [hc]; field_simp
  rw [key]
  field_simp

lemma along_eq {n g : ℕ} {v : ℝ} {σ : ℕ → ℝ} {ks : Finset ℕ} (hw : RampWidths n g v σ ks) :
    along (κ := fun k => Sets n k) v ks (incidence n g) (rampNoise n σ) = fun _ => 1 / (n.choose g : ℝ) := by
  unfold along
  rw [spread_eq hw, ← prec_eq_theta, inv_ones hw, sumPrecision_eq hw, inv_inv]
  funext V
  simp only [Pi.smul_apply, smul_eq_mul]
  have hE := (eig_pos hw).ne'
  have hH := (choose_pos' hw.holders).ne'
  field_simp

theorem rampSum : RampSum := fun n g v σ ks hw =>
  ⟨fun k hk => gram_ones (hw.small k hk), prec_eq_theta n g v σ ks, exponent_eq_any v σ ks, spread_eq hw,
    centre_eq hw, along_eq hw, split hw⟩

end RimeWider.Proof
