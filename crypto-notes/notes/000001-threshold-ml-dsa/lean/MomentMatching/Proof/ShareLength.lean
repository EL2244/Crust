import MomentMatching.Proof.Hermite
import MomentMatching.Proof.Poisson
/-! # Long shares -/

section
open scoped BigOperators
open Finset
namespace MomentMatching.Proof.Shares
variable {κ : ℕ}

theorem card_mem (f : ℕ) (i : Fin κ) (hf : 1 ≤ f) :
    ((powersetCard f (univ : Finset (Fin κ))).filter (fun C => i ∈ C)).card = (κ - 1).choose (f - 1) := by
  have e : (powersetCard f (univ : Finset (Fin κ))).filter (fun C => i ∈ C) =
      (powersetCard (f - 1) (univ.erase i)).image (insert i) := by
    ext C
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hC, hi⟩
      refine ⟨C.erase i, ⟨?_, ?_⟩, insert_erase hi⟩
      · intro x hx; simp only [mem_erase] at hx ⊢; exact ⟨hx.1, mem_univ _⟩
      · rw [card_erase_of_mem hi, hC]
    · rintro ⟨D, ⟨hD, hDc⟩, rfl⟩
      have hiD : i ∉ D := fun h => by have := hD h; simp at this
      refine ⟨?_, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hiD, hDc]; omega
  rw [e, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro D hD E hE hDE
  have hiD : i ∉ D := fun h => by
    have := (mem_powersetCard.1 (mem_coe.1 hD)).1 h; simp at this
  have hiE : i ∉ E := fun h => by
    have := (mem_powersetCard.1 (mem_coe.1 hE)).1 h; simp at this
  rw [← erase_insert hiD, hDE, erase_insert hiE]

theorem card_mem2 (f : ℕ) (i j : Fin κ) (hij : i ≠ j) (hf : 2 ≤ f) :
    ((powersetCard f (univ : Finset (Fin κ))).filter (fun C => i ∈ C ∧ j ∈ C)).card =
      (κ - 2).choose (f - 2) := by
  have e : (powersetCard f (univ : Finset (Fin κ))).filter (fun C => i ∈ C ∧ j ∈ C) =
      (powersetCard (f - 2) ((univ.erase i).erase j)).image (fun D => insert i (insert j D)) := by
    ext C
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hC, hi, hj⟩
      refine ⟨(C.erase i).erase j, ⟨?_, ?_⟩, ?_⟩
      · intro x hx; simp only [mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, mem_univ _⟩
      · rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hj⟩), card_erase_of_mem hi, hC]; omega
      · rw [insert_erase (mem_erase.2 ⟨Ne.symm hij, hj⟩), insert_erase hi]
    · rintro ⟨D, ⟨hD, hDc⟩, rfl⟩
      have hjD : j ∉ D := fun h => by have := hD h; simp at this
      have hiD : i ∉ D := fun h => by have := hD h; simp at this
      have hijD : i ∉ insert j D := by simp [hij, hiD]
      refine ⟨?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
      rw [card_insert_of_notMem hijD, card_insert_of_notMem hjD, hDc]; omega
  rw [e, card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ _⟩),
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · congr 1
  intro D hD E hE hDE
  have hD' := (mem_powersetCard.1 (mem_coe.1 hD)).1
  have hE' := (mem_powersetCard.1 (mem_coe.1 hE)).1
  have hjD : j ∉ D := fun h => by have := hD' h; simp at this
  have hiD : i ∉ insert j D := by
    simp only [mem_insert, not_or]; exact ⟨hij, fun h => by have := hD' h; simp at this⟩
  have hjE : j ∉ E := fun h => by have := hE' h; simp at this
  have hiE : i ∉ insert j E := by
    simp only [mem_insert, not_or]; exact ⟨hij, fun h => by have := hE' h; simp at this⟩
  have h1 := congrArg (fun S => S.erase i) hDE
  simp only [erase_insert hiD, erase_insert hiE] at h1
  have h2 := congrArg (fun S => S.erase j) h1
  simpa [erase_insert hjD, erase_insert hjE] using h2

theorem n1_eq (f : ℕ) (hf : 1 ≤ f) (hκ : f ≤ κ) :
    (κ : ℝ) * ((κ - 1).choose (f - 1) : ℕ) = f * (κ.choose f : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have := Nat.add_one_mul_choose_eq k g
  simp only [Nat.add_sub_cancel]
  push_cast
  have h' : ((k + 1 : ℕ) : ℝ) * (k.choose g : ℕ) = ((k + 1).choose (g + 1) : ℕ) * (g + 1 : ℕ) := by
    exact_mod_cast this
  push_cast at h'
  linarith

theorem n2_eq (f : ℕ) (hf : 2 ≤ f) (hκ : f ≤ κ) :
    (κ : ℝ) * (κ - 1) * ((κ - 2).choose (f - 2) : ℕ) = f * (f - 1) * (κ.choose f : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 2 := ⟨κ - 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (k + 1) (g + 1)
  have h2 := Nat.add_one_mul_choose_eq k g
  simp only [Nat.add_sub_cancel]
  push_cast
  have h1' : ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1).choose (g + 1) : ℕ) = ((k + 1 + 1).choose (g + 1 + 1) : ℕ) * (g + 1 + 1 : ℕ) := by
    exact_mod_cast h1
  have h2' : ((k + 1 : ℕ) : ℝ) * (k.choose g : ℕ) = ((k + 1).choose (g + 1) : ℕ) * (g + 1 : ℕ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  nlinarith [h1', h2']

end MomentMatching.Proof.Shares
end

section
open scoped BigOperators RealInnerProductSpace
open Finset
namespace MomentMatching.Proof.Shares

theorem frame {V ι J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [DecidableEq ι]
    (S : Finset J) (φ : J → V) (q : ι → J → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hq : ∀ i j, ∑ C ∈ S, q i C * q j C = if i = j then b else 0) :
    ∑ i, ‖∑ C ∈ S, q i C • φ C‖ ^ 2 ≤ b * ∑ C ∈ S, ‖φ C‖ ^ 2 := by
  set h : ι → V := fun i => ∑ C ∈ S, q i C • φ C
  set k : J → V := fun C => ∑ i, q i C • h i
  set X := ∑ i, ‖h i‖ ^ 2
  have hX : X = ∑ C ∈ S, ⟪k C, φ C⟫ := by
    simp only [X, k, ← real_inner_self_eq_norm_sq, h]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
  have hk : ∑ C ∈ S, ‖k C‖ ^ 2 = b * X := by
    simp only [← real_inner_self_eq_norm_sq, k, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [X, ← real_inner_self_eq_norm_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have e : ∀ j, ∑ C ∈ S, q i C * (q j C * ⟪h j, h i⟫) = (if j = i then b else 0) * ⟪h j, h i⟫ := by
      intro j
      rw [← hq j i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun C _ => by ring
    simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : X ≤ √(∑ C ∈ S, ‖k C‖ ^ 2) * √(∑ C ∈ S, ‖φ C‖ ^ 2) := by
    rw [hX]
    calc ∑ C ∈ S, ⟪k C, φ C⟫ ≤ ∑ C ∈ S, ‖k C‖ * ‖φ C‖ :=
          Finset.sum_le_sum fun C _ => real_inner_le_norm _ _
      _ ≤ √(∑ C ∈ S, ‖k C‖ ^ 2) * √(∑ C ∈ S, ‖φ C‖ ^ 2) := by
          exact Real.sum_mul_le_sqrt_mul_sqrt S (fun C => ‖k C‖) fun C => ‖φ C‖
  rw [hk] at hcs
  by_cases h0 : X = 0
  · rw [h0]; positivity
  have hXp : 0 < X := lt_of_le_of_ne hX0 (Ne.symm h0)
  have h2 := mul_self_le_mul_self hX0 hcs
  rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt (by positivity)] at h2
  nlinarith

theorem weights (κ f M n1 n2 : ℝ) (hf : 1 ≤ f) (hfκ : f < κ) (hM : 0 < M) (h1 : κ * n1 = f * M)
    (h2 : κ * (κ - 1) * n2 = f * (f - 1) * M) :
    let s := √(f * (κ - 1) / (κ - f))
    let c := -(κ * s) / (f * (1 + s))
    M + 2 * c * n1 + c ^ 2 * n2 = 0 ∧ M + 2 * c * n1 + c ^ 2 * n1 = M * κ / (1 + s) ^ 2 := by
  intro s c
  have hκf : 0 < κ - f := by linarith
  have hκ1 : 0 < κ - 1 := by linarith
  have hκ : 0 < κ := by linarith
  have hf0 : 0 < f := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 * (κ - f) = f * (κ - 1) := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hn1 : n1 = f * M / κ := by field_simp; linarith
  have hn2 : n2 = f * (f - 1) * M / (κ * (κ - 1)) := by field_simp; linarith
  have h1s : 0 < 1 + s := by linarith
  have hA : M + 2 * c * n1 + c ^ 2 * n2 = 0 := by
    simp only [c, hn1, hn2]
    field_simp
    linear_combination (-M) * hs2
  refine ⟨hA, ?_⟩
  have hB : c ^ 2 * (n1 - n2) = M * κ / (1 + s) ^ 2 := by
    simp only [c, hn1, hn2]
    field_simp
    linear_combination hs2
  linarith [hA, hB]

theorem shareLength_holds : ShareLength := by
  intro V _ _ κ f x hf hfκ s r rbar
  classical
  set 𝒞 := powersetCard f (univ : Finset (Fin κ))
  set M : ℝ := ((κ.choose f : ℕ) : ℝ)
  have hMpos : 0 < M := by simp only [M]; exact_mod_cast Nat.choose_pos hfκ.le
  have hcard : (𝒞.card : ℝ) = M := by simp [𝒞, M, card_powersetCard]
  let W : Finset (Fin κ) → Submodule ℝ V := fun C => Submodule.span ℝ (x '' (C : Set (Fin κ)))
  have : ∀ C, FiniteDimensional ℝ (W C) := fun C =>
    FiniteDimensional.span_of_finite ℝ ((C.finite_toSet).image x)
  let e : Finset (Fin κ) → V := fun C => s - (W C).starProjection s
  let ρ : Finset (Fin κ) → ℝ := fun C => ‖e C‖
  let φ : Finset (Fin κ) → V := fun C => (ρ C)⁻¹ • e C
  have hxW : ∀ C, ∀ i ∈ C, x i ∈ W C := fun C i hi =>
    Submodule.subset_span ⟨i, hi, rfl⟩
  have horth_e : ∀ C, ∀ i ∈ C, ⟪x i, e C⟫ = 0 := fun C i hi => by
    rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero s (x i) (hxW C i hi)
  have hsum_e : ∀ C, ∑ i, ⟪x i, e C⟫ = ρ C ^ 2 := by
    intro C
    rw [← sum_inner]
    show ⟪s, e C⟫ = ‖e C‖ ^ 2
    have h0 : ⟪(W C).starProjection s, e C⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero s _ (Submodule.starProjection_apply_mem _ _)
    have : s = e C + (W C).starProjection s := by simp [e]
    calc ⟪s, e C⟫ = ⟪e C + (W C).starProjection s, e C⟫ := by rw [← this]
      _ = ‖e C‖ ^ 2 := by rw [inner_add_left, h0, add_zero, real_inner_self_eq_norm_sq]
  have horth : ∀ C, ∀ i ∈ C, ⟪x i, φ C⟫ = 0 := fun C i hi => by
    simp only [φ, inner_smul_right, horth_e C i hi, mul_zero]
  have hsum : ∀ C, ∑ i, ⟪x i, φ C⟫ = ρ C := by
    intro C
    simp only [φ, inner_smul_right, ← Finset.mul_sum, hsum_e C]
    by_cases h0 : ρ C = 0
    · rw [h0]; simp
    · field_simp
  have hφ : ∀ C, ‖φ C‖ ^ 2 ≤ 1 := by
    intro C
    by_cases h0 : ρ C = 0
    · simp [φ, h0]
    · have : ‖φ C‖ = 1 := by
        simp only [φ, norm_smul, norm_inv, Real.norm_eq_abs]
        rw [abs_of_nonneg (norm_nonneg (e C))]
        exact inv_mul_cancel₀ h0
      rw [this]; norm_num
  have hr : ∀ C, r C ≤ ρ C := fun C => by
    have := Metric.infDist_le_dist_of_mem (x := s) (Submodule.starProjection_apply_mem (W C) s)
    simpa [dist_eq_norm, e, ρ, r] using this
  set sq := √(((κ : ℝ) - 1) * f / ((κ : ℝ) - f))
  have hsq : sq = √((f : ℝ) * ((κ : ℝ) - 1) / ((κ : ℝ) - f)) := by simp only [sq]; congr 1; ring
  set n1 : ℝ := (((κ - 1).choose (f - 1) : ℕ) : ℝ)
  set n2 : ℝ := if 2 ≤ f then (((κ - 2).choose (f - 2) : ℕ) : ℝ) else 0
  have hn1 : (κ : ℝ) * n1 = f * M := n1_eq f hf hfκ.le
  have hn2 : (κ : ℝ) * (κ - 1) * n2 = f * (f - 1) * M := by
    by_cases h2 : 2 ≤ f
    · simp only [n2, if_pos h2]; exact n2_eq f h2 hfκ.le
    · have : f = 1 := by omega
      simp only [n2, if_neg h2, this]; norm_num
  have hfr : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hfκr : (f : ℝ) < κ := by exact_mod_cast hfκ
  obtain ⟨hA, hB⟩ := weights (κ : ℝ) f M n1 n2 hfr hfκr hMpos hn1 hn2
  rw [← hsq] at hA hB
  set c := -((κ : ℝ) * sq) / (f * (1 + sq))
  set b := M * κ / (1 + sq) ^ 2
  let q : Fin κ → Finset (Fin κ) → ℝ := fun i C => 1 + c * (if i ∈ C then 1 else 0)
  have hc1 : ∀ i, (𝒞.filter fun C => i ∈ C).card = n1 := by
    intro i; simp only [n1, 𝒞]; rw [card_mem f i hf]
  have hc2 : ∀ i j, i ≠ j → ((𝒞.filter fun C => i ∈ C ∧ j ∈ C).card : ℝ) = n2 := by
    intro i j hij
    by_cases h2 : 2 ≤ f
    · simp only [n2, if_pos h2, 𝒞]; rw [card_mem2 f i j hij h2]
    · simp only [n2, if_neg h2]
      have : f = 1 := by omega
      have hE : (𝒞.filter fun C => i ∈ C ∧ j ∈ C) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun C hC hij' => ?_
        have hC1 := (mem_powersetCard.1 hC).2
        rw [this] at hC1
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hC1
        simp only [mem_singleton] at hij'
        exact hij (hij'.1.trans hij'.2.symm)
      rw [hE]; simp
  have hq : ∀ i j, ∑ C ∈ 𝒞, q i C * q j C = if i = j then b else 0 := by
    intro i j
    have e1 : ∀ C, q i C * q j C = 1 + c * (if i ∈ C then 1 else 0) + c * (if j ∈ C then 1 else 0) +
        c ^ 2 * (if i ∈ C ∧ j ∈ C then 1 else 0) := fun C => by
      simp only [q]; split_ifs <;> simp_all <;> ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul,
      mul_one, hcard]
    rw [hc1 i, hc1 j]
    split_ifs with hij
    · subst hij
      simp only [and_self]
      rw [hc1 i]
      linarith [hB]
    · rw [hc2 i j hij]; linarith [hA]
  set h : Fin κ → V := fun i => ∑ C ∈ 𝒞, q i C • φ C
  have hb0 : 0 ≤ b := by positivity
  have hfr := frame 𝒞 φ q b hb0 hq
  have hφs : ∑ C ∈ 𝒞, ‖φ C‖ ^ 2 ≤ M := by
    rw [← hcard]
    calc ∑ C ∈ 𝒞, ‖φ C‖ ^ 2 ≤ ∑ C ∈ 𝒞, (1 : ℝ) := Finset.sum_le_sum fun C _ => hφ C
      _ = 𝒞.card := by simp
  have hH : ∑ i, ‖h i‖ ^ 2 ≤ b * M := hfr.trans (mul_le_mul_of_nonneg_left hφs hb0)
  have hlhs : ∑ C ∈ 𝒞, ρ C = ∑ i, ⟪x i, h i⟫ := by
    simp only [h, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    have : ∀ i, q i C * ⟪x i, φ C⟫ = ⟪x i, φ C⟫ := fun i => by
      by_cases hi : i ∈ C
      · simp [horth C i hi]
      · simp [q, hi]
    simp only [this, hsum C]
  set S := ∑ i, ‖x i‖ ^ 2
  have hcs : ∑ i, ⟪x i, h i⟫ ≤ √S * √(∑ i, ‖h i‖ ^ 2) :=
    (Finset.sum_le_sum fun i _ => real_inner_le_norm (x i) (h i)).trans
      (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have h1s : 0 < 1 + sq := by positivity
  have hbM : √(b * M) = M * √κ / (1 + sq) := by
    rw [show b * M = (M * √κ / (1 + sq)) ^ 2 by
      simp only [b]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring]
    exact Real.sqrt_sq (by positivity)
  have hT : ∑ C ∈ 𝒞, ρ C ≤ √S * (M * √κ / (1 + sq)) := by
    rw [hlhs, ← hbM]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (Real.sqrt_nonneg _))
  have hr0 : 0 ≤ rbar := by
    simp only [rbar]
    exact div_nonneg (Finset.sum_nonneg fun C _ => Metric.infDist_nonneg) (by positivity)
  have hrb : rbar ≤ √S * √κ / (1 + sq) := by
    simp only [rbar]
    rw [div_le_iff₀ (by exact_mod_cast Nat.choose_pos hfκ.le)]
    calc ∑ C ∈ powersetCard f univ, r C ≤ ∑ C ∈ 𝒞, ρ C := Finset.sum_le_sum fun C _ => hr C
      _ ≤ √S * (M * √κ / (1 + sq)) := hT
      _ = √S * √κ / (1 + sq) * (κ.choose f : ℝ) := by simp only [M]; push_cast; ring
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : rbar * (1 + sq) ≤ √S * √κ := by
    rw [le_div_iff₀ h1s] at hrb; linarith
  have key2 : (rbar * (1 + sq)) ^ 2 ≤ S * κ := by
    calc (rbar * (1 + sq)) ^ 2 ≤ (√S * √κ) ^ 2 := pow_le_pow_left₀ (by positivity) key 2
      _ = S * κ := by rw [mul_pow, Real.sq_sqrt hS0, Real.sq_sqrt hκ0.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ hκ0]
  nlinarith [key2]

end MomentMatching.Proof.Shares
end
