import CorrelatedParts.Statement.Parts
import MomentMatching.Proof.ShareLength
/-! # Propositions 2 and 3 of `Statement/Parts` -/
noncomputable section
namespace CorrelatedParts.Proof
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem missed_le {x : ι → E} {C : Set ι} {s z : E} (hz : z ∈ Submodule.span ℝ (x '' C)) : missed x C s ≤ ‖s - z‖ ^ 2 :=
  pow_le_pow_left₀ Metric.infDist_nonneg ((Metric.infDist_le_dist_of_mem hz).trans_eq (dist_eq_norm ..)) 2
/-- A prediction whose error is orthogonal to the known values is best. -/
theorem missed_eq {x : ι → E} {C : Set ι} {s z : E} (hz : z ∈ Submodule.span ℝ (x '' C)) (h : ∀ i ∈ C, ⟪s - z, x i⟫ = 0) :
    missed x C s = ‖s - z‖ ^ 2 := by
  refine le_antisymm (missed_le hz) (pow_le_pow_left₀ (norm_nonneg _) ((Metric.le_infDist ⟨z, hz⟩).2 fun y hy => ?_) 2)
  have o {w : E} (hw : w ∈ Submodule.span ℝ (x '' C)) : ⟪s - z, w⟫ = 0 := by
    induction hw using Submodule.span_induction with
    | mem _ m => obtain ⟨i, hi, rfl⟩ := m; exact h i hi
    | zero => exact inner_zero_right _
    | add _ _ _ _ a b => rw [inner_add_right, a, b, add_zero]
    | smul c _ _ a => rw [inner_smul_right, a, mul_zero]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real (o (Submodule.sub_mem _ hz hy))
  rw [sub_add_sub_cancel] at this
  rw [dist_eq_norm]
  exact abs_le_of_sq_le_sq' (by nlinarith [mul_self_nonneg ‖z - y‖]) (norm_nonneg _) |>.2
theorem norm_comb {A : Type} [Fintype A] {ξ : A → E} (h : Orthonormal ℝ ξ) (c : A → ℝ) : ‖∑ a, c a • ξ a‖ ^ 2 = ∑ a, c a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_sum]; exact sum_congr rfl fun a _ => by simp [sq]

/-! ## Proposition 2 -/
theorem missed_parts {N : ℕ} {ξ : Option (Fin N) → E} {κ v : ℝ} (C : Finset (Fin N)) (o : Orthonormal ℝ ξ) (hκ : 0 < κ) (hv : 0 < v) :
    missed (fun i => √κ • ξ none + √v • ξ (some i)) C (∑ i, (√κ • ξ none + √v • ξ (some i))) = spread #Cᶜ #C κ v := by
  set h : ℝ := ((#Cᶜ : ℕ) : ℝ); set f : ℝ := ((#C : ℕ) : ℝ)
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  have f0 : 0 ≤ f := Nat.cast_nonneg _
  set a := h * κ / (v + f * κ)
  have ea : a * (v + f * κ) = h * κ := div_mul_cancel₀ _ (by positivity)
  let c : Option (Fin N) → ℝ := fun u => u.elim ((h - a * f) * √κ) fun i => if i ∈ C then -a * √v else √v
  have e : ∑ i, (√κ • ξ none + √v • ξ (some i)) - (1 + a) • ∑ i ∈ C, (√κ • ξ none + √v • ξ (some i)) = ∑ u, c u • ξ u := by
    rw [Fintype.sum_option, ← sum_add_sum_compl C, ← sum_add_sum_compl C]
    have c1 : ∑ i ∈ C, c (some i) • ξ (some i) = -a • ∑ i ∈ C, √v • ξ (some i) := by
      rw [smul_sum]; exact sum_congr rfl fun i hi => by simp only [c, Option.elim, if_pos hi, mul_smul]
    have c2 : ∑ i ∈ Cᶜ, c (some i) • ξ (some i) = ∑ i ∈ Cᶜ, √v • ξ (some i) :=
      sum_congr rfl fun i hi => by simp only [c, Option.elim, if_neg (mem_compl.1 hi)]
    rw [c1, c2]
    simp only [sum_add_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, c, Option.elim]
    module
  have k2 := mul_self_sqrt hκ.le; have v2 := mul_self_sqrt hv.le
  rw [missed_eq (z := (1 + a) • ∑ i ∈ C, (√κ • ξ none + √v • ξ (some i)))
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩)) fun i hi => ?_, e, norm_comb o]
  · rw [Fintype.sum_option, ← sum_add_sum_compl C, sum_congr rfl (g := fun _ => a ^ 2 * v) fun i hi => by
        simp only [c, Option.elim, if_pos hi]; linear_combination a ^ 2 * v2,
      sum_congr (s₁ := Cᶜ) rfl (g := fun _ => v) fun i hi => by simp only [c, Option.elim, if_neg (mem_compl.1 hi)]; linear_combination v2]
    simp only [sum_const, nsmul_eq_mul, c, Option.elim, spread, narrowed, mul_pow, sq_sqrt hκ.le]
    change (h - a * f) ^ 2 * κ + (f * (a ^ 2 * v) + h * v) = h ^ 2 * (1 / κ + f / v)⁻¹ + h * v
    simp only [a]; field_simp; ring
  · rw [e, inner_add_right, inner_smul_right, inner_smul_right, o.inner_left_fintype, o.inner_left_fintype]
    simp only [c, Option.elim, if_pos (mem_coe.1 hi), conj_trivial]
    linear_combination (h - a * f) * k2 - a * v2 - ea
theorem root_sq {h f : ℕ} (h1 : 1 ≤ h) : h * root h f ^ 2 = ((h + f : ℕ) - 1) * f := by
  have : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have n : (0 : ℝ) ≤ ((h + f : ℕ) - 1) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) f]
  rw [root, sq_sqrt (by positivity)]; field_simp
theorem shortest : Shortest := by
  intro h f h1
  have hr : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have x0 : 0 ≤ root h f := sqrt_nonneg _
  have x2 := root_sq (f := f) h1
  refine ⟨fun E _ _ ξ κ v C o hκ hv hC => ?_, fun κ v hκ hv e => ?_, fun h2 f1 => ?_, fun E _ _ x hx => ?_⟩
  · have := missed_parts C o hκ hv
    rwa [card_compl, Fintype.card_fin, hC, Nat.add_sub_cancel] at this
  · unfold bestPart spread narrowed at *
    push_cast at *
    generalize root h f = x at *
    set N : ℝ := h + f
    have N1 : 1 ≤ N := by simp only [N]; linarith
    set a := N * (N * κ + v)
    set b := N * (N - 1) * v
    have a0 : 0 < a := by positivity
    have b0 : 0 ≤ b := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hv.le
    have s : N ^ 2 * (κ + v) = a + b := by simp only [a, b]; ring
    have one : h * v * a = N * (v + f * κ) := by
      have : (v + f * κ) = h ^ 2 * (κ * v) + h * v * (v + f * κ) := by
        have := congrArg (· * (v + f * κ)) e
        field_simp at this; linarith
      simp only [a]; rw [mul_left_comm, this]; congr 1; simp only [N]; ring
    rw [div_le_iff₀ (by positivity), mul_comm, s]
    rcases eq_or_lt_of_le b0 with z | z
    · have : N = 1 := by
        rcases mul_eq_zero.1 z.symm with y | y
        · nlinarith [mul_eq_zero.1 y]
        · exact absurd y hv.ne'
      have f' : (f : ℝ) = 0 := by simp only [N] at this; linarith
      have h' : (h : ℝ) = 1 := by simp only [N] at this; linarith
      have : x = 0 := by rw [f', h'] at x2; nlinarith
      rw [f', h', ‹N = 1›] at one
      have : a = 1 := mul_left_cancel₀ hv.ne' (by linarith)
      rw [‹x = 0›]; linarith
    · have key : a * b = b + x ^ 2 * a := by
        have : h * (a * b) = h * (b + x ^ 2 * a) := by
          simp only [b]; rw [mul_add, ← mul_assoc (h : ℝ) (x ^ 2), x2]
          have : (h : ℝ) * (a * (N * (N - 1) * v)) = N * (N - 1) * (h * v * a) := by ring
          rw [this, one]; simp only [a, N]; ring
        exact mul_left_cancel₀ (by linarith) this
      refine le_of_mul_le_mul_left ?_ (mul_pos a0 z)
      nlinarith [sq_nonneg (b - x * a)]
  · have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
    have f1' : (1 : ℝ) ≤ f := by exact_mod_cast f1
    unfold bestPart bestCommon spread narrowed
    push_cast at *
    generalize root h f = x at *
    set n : ℝ := h + f - 1 with hn
    have n0 : 0 < n := by linarith
    have xp : 0 < x := by by_contra c; have : x = 0 := le_antisymm (not_lt.1 c) x0; subst this; nlinarith
    have xn : x < n := by
      refine lt_of_pow_lt_pow_left₀ 2 n0.le (lt_of_mul_lt_mul_left (a := (h : ℝ)) ?_ (by linarith))
      rw [x2]; nlinarith [mul_pos n0 (show (0 : ℝ) < h * n - f by nlinarith)]
    rw [show (h : ℝ) + f = n + 1 by linarith]
    have ev : (1 + x) ^ 2 / (n + 1) ^ 2 - (1 + x) * (1 - x / n) / (n + 1) ^ 2 = (1 + x) * x / ((n + 1) * n) := by field_simp; ring
    have d : 0 < n - x := by linarith
    have ek : (1 + x) * (1 - x / n) / (n + 1) ^ 2 = (1 + x) * (n - x) / (n * (n + 1) ^ 2) := by field_simp
    simp only [ev]
    simp only [ek]
    refine ⟨by positivity, by positivity, ?_⟩
    have w : 0 < (n + 1) * x + f * (n - x) := by positivity
    have i : (1 / ((1 + x) * (n - x) / (n * (n + 1) ^ 2)) + f / ((1 + x) * x / ((n + 1) * n)))⁻¹ =
        (1 + x) * x * (n - x) / (n * (n + 1) * ((n + 1) * x + f * (n - x))) := by field_simp
    have key : h * (1 + x) * x = (n + 1) * x + f * (n - x) := by linear_combination x2 - x * hn
    have sum : h * (n - x) + ((n + 1) * x + f * (n - x)) = (n + 1) * n := by linear_combination -(n - x) * hn
    rw [i]
    generalize (n + 1) * x + f * (n - x) = W at *
    rw [show h ^ 2 * ((1 + x) * x * (n - x) / (n * (n + 1) * W)) + h * ((1 + x) * x / ((n + 1) * n)) =
      h * (1 + x) * x * (h * (n - x) + W) / (n * (n + 1) * W) by field_simp, key, sum]
    field_simp
  · rcases Nat.eq_zero_or_pos f with rfl | f1
    · have a := (hx ∅ rfl).trans (missed_le (Submodule.zero_mem _))
      have b := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ x) 2).trans sq_sum_le_card_mul_sum_sq
      rw [sub_zero] at a
      rw [card_univ, Fintype.card_fin] at b
      simp only [bestPart, root, Nat.cast_zero, mul_zero, zero_div, sqrt_zero, add_zero, one_pow] at b ⊢
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have main := MomentMatching.Proof.Shares.shareLength_holds E (h + f) f x f1 (by omega)
    have M : (0 : ℝ) < ((h + f).choose f : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    have one : 1 ≤ (∑ C ∈ powersetCard f (univ : Finset (Fin (h + f))), Metric.infDist (∑ i, x i) (Submodule.span ℝ (x '' (C : Set (Fin (h + f)))))) / ((h + f).choose f : ℝ) := by
      rw [le_div_iff₀ M, one_mul]
      refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ 1 fun C hC => abs_le_of_sq_le_sq' ?_ Metric.infDist_nonneg |>.2)
      · simp [card_powersetCard]
      · rw [one_pow]; exact hx C (mem_powersetCard.1 hC).2
    have N0 : (0 : ℝ) < (h + f : ℕ) := by push_cast; linarith
    rw [le_div_iff₀ N0]
    refine le_trans ?_ main
    rw [show ((h + f : ℕ) : ℝ) - f = h by push_cast; ring, bestPart, ← root, sq ((h + f : ℕ) : ℝ), ← div_div, div_mul_cancel₀ _ N0.ne', div_mul_eq_mul_div]
    gcongr
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one)

/-! ## Proposition 3 -/
theorem count_missing {N f : ℕ} (U : Finset (Fin N)) : #{C ∈ powersetCard f (univ : Finset (Fin N)) | Disjoint U C} = (N - #U).choose f := by
  rw [show N - #U = #Uᶜ by rw [card_compl, Fintype.card_fin], ← card_powersetCard]
  congr 1
  ext C
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_left, and_comm]
theorem seeded : Seeded := by
  intro h f h1 N bound
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have M : (0 : ℝ) < (N.choose f : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨fun E A _ _ _ ξ U b m o hb => ?_, fun two => ?_⟩
  · intro r hC hm
    set S : A → ℝ := fun a => ∑ i, b i a
    have each (C : Finset (Fin N)) (c : #C = f) : 1 ≤ ∑ a, if Disjoint (U a) C then S a ^ 2 else 0 := by
      let d (a : A) := ∑ i ∈ Cᶜ, b i a
      refine (hC C c).trans ((missed_le (z := ∑ a, (if Disjoint (U a) C then 0 else d a) • ξ a) (Submodule.sum_mem _ fun a _ => ?_)).trans_eq ?_)
      · split_ifs with k
        exacts [by simp, Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, k, rfl⟩)]
      · simp only [r]
        rw [sum_comm, ← sum_sub_distrib]
        simp only [← sum_smul, ← sub_smul]
        rw [norm_comb o]
        refine sum_congr rfl fun a _ => ?_
        split_ifs with k
        · rw [sub_zero, show S a = ∑ i, b i a from rfl, ← sum_add_sum_compl C, sum_eq_zero fun i hi => hb i a (disjoint_right.1 k hi), zero_add]
        · simp [d]
    have avg : 1 ≤ ∑ a, misses N f #(U a) * S a ^ 2 := by
      have := card_nsmul_le_sum (powersetCard f univ) _ 1 fun C hC => each C (mem_powersetCard.1 hC).2
      rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_comm] at this
      simp only [misses, div_mul_eq_mul_div, ← sum_div]
      rw [le_div_iff₀ M, one_mul]
      refine this.trans_eq (sum_congr rfl fun a _ => ?_)
      rw [← sum_filter, sum_const, count_missing, nsmul_eq_mul]
    simp only [r, norm_comb o]
    rw [le_div_iff₀ N0, sum_comm]
    rcases le_or_gt m 0 with m0 | m0
    · exact (mul_nonpos_of_nonpos_of_nonneg m0 N0.le).trans (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    refine (le_mul_of_one_le_right (by positivity) avg).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have cs : S a ^ 2 ≤ #(U a) * ∑ i, b i a ^ 2 := by
      rw [show S a = ∑ i ∈ U a, b i a from (sum_subset (subset_univ _) fun i _ hi => hb i a hi).symm]
      exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
        (Nat.cast_nonneg _))
    have t0 : 0 ≤ ∑ i, b i a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have p0 : 0 ≤ misses N f #(U a) := by unfold misses; positivity
    have k : m * (N * #(U a) * misses N f #(U a)) ≤ 1 := by
      rcases eq_or_lt_of_le (show 0 ≤ N * #(U a) * misses N f #(U a) by positivity) with z | z
      · rw [← z, mul_zero]; exact zero_le_one
      · refine (le_div_iff₀ z).1 (hm _ (mem_Icc.2 ⟨?_, ?_⟩)) <;> by_contra n
        · rw [show #(U a) = 0 by omega] at z; simp at z
        · rw [misses, Nat.choose_eq_zero_of_lt (show N - #(U a) < f by have := (card_le_univ (U a)).trans_eq (Fintype.card_fin N); omega)] at z; simp at z
    calc _ ≤ m * N * (misses N f #(U a) * (#(U a) * ∑ i, b i a ^ 2)) := by gcongr
      _ = m * (N * #(U a) * misses N f #(U a)) * ∑ i, b i a ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_left t0 k
  · have one : N * (N - 1).choose f = h * N.choose f := by
      have := Nat.choose_mul_succ_eq (N - 1) f
      rw [show N - 1 + 1 = N by omega, show N - f = h by omega] at this
      rw [mul_comm, this, mul_comm]
    have fall (γ : ℕ) (h0 : 1 ≤ γ) (hγ : γ ≤ h) : γ * (N - γ).choose f ≤ (N - 1).choose f := by
      induction γ, h0 using Nat.le_induction with
      | base => rw [one_mul]
      | succ γ g1 ih =>
        refine le_trans ?_ (ih (by omega))
        have := Nat.choose_mul_succ_eq (N - (γ + 1)) f
        rw [show N - (γ + 1) + 1 = N - γ by omega, show N - γ - f = h - γ by omega] at this
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < N - γ by omega)
        rw [mul_assoc, this, mul_comm _ (h - γ), ← mul_assoc, mul_right_comm γ]
        refine Nat.mul_le_mul_right _ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show γ ≤ h by omega)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le g1
        rw [Nat.add_sub_cancel_left, show N - (1 + j) = k + f by omega]
        nlinarith [show j + k ≤ f by omega]
    have e : (N : ℝ) * misses N f 1 = h := by
      rw [misses, ← mul_div_assoc, div_eq_iff M.ne']; exact_mod_cast one
    refine ⟨by simp only [bound, Nat.cast_one, mul_one, e], fun γ hγ => ?_⟩
    obtain ⟨g1, g2⟩ := mem_Icc.1 hγ
    have p : (0 : ℝ) < ((N - γ).choose f : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
    have g0 : (0 : ℝ) < γ := by exact_mod_cast g1
    refine one_div_le_one_div_of_le (by unfold misses; positivity) ?_
    rw [← e, mul_assoc, misses, misses, ← mul_div_assoc]
    gcongr
    exact_mod_cast fall γ g1 g2
end CorrelatedParts.Proof
