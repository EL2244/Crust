import Graupel.Proof.NoiseLawFar
import Graupel.Proof.NoiseLawPairs
import Graupel.Proof.NoiseRuleSpec
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows

def incl : Emb := RingSk.val.toRingHom
def count (ms : List Auto) (τ : Emb) : ℕ :=
  ms.countP fun h => decide (after RingSk.val.toRingHom h = τ ∨ after RingSk.val.toRingHom h = (starRingEnd ℂ).comp τ)
theorem profile_eq (ms : List Auto) : profile ms = ∑ l ∈ Icc 1 ms.length, min etot (∑ ρ ∈ (univ.filter Kept).image odd,
    min (#{τ : Emb | odd τ = ρ ∧ l ≤ count ms τ} * smax ^ 2) ex) := rfl
theorem count_cons (h : Auto) (ms : List Auto) (τ : Emb) :
    (count (h :: ms) τ : ℝ) = (if after incl h = τ ∨ after incl h = bar τ then 1 else 0) + count ms τ := by
  simp only [count, List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact add_comm ..
theorem one_class (T : RingSk) (κ : Emb) :
    ‖κ T‖ ^ 2 ≤ ∑ τ : Emb with Kept τ, (if κ = τ ∨ κ = bar τ then 1 else 0) * ‖τ T‖ ^ 2 := by
  have pos : ∀ τ ∈ univ.filter Kept, 0 ≤ (if κ = τ ∨ κ = bar τ then (1 : ℝ) else 0) * ‖τ T‖ ^ 2 := fun τ _ => by positivity
  by_cases k : Kept κ
  · exact le_trans (by simp) (single_le_sum pos (a := κ) (by simpa using k))
  · exact le_trans (by simp [bar_bar, norm_bar]) (single_le_sum pos (a := bar κ) (by simpa [kept_bar] using k))
theorem by_classes (T : RingSk) (ms : List Auto) :
    ∑ i : Fin ms.length, ‖incl (ms[i] T)‖ ^ 2 ≤ ∑ τ : Emb with Kept τ, count ms τ * ‖τ T‖ ^ 2 := by
  induction ms with
  | nil => simp [count]
  | cons h ms ih =>
    change ∑ i : Fin (ms.length + 1), ‖incl ((h :: ms)[i] T)‖ ^ 2 ≤ _
    simp only [Fin.sum_univ_succ, count_cons, add_mul, sum_add_distrib]
    exact add_le_add (one_class T (after incl h)) ih
theorem by_levels (s : Finset Emb) (n : Emb → ℕ) (N : ℕ) (hn : ∀ τ, n τ ≤ N) (V : Emb → ℝ) :
    ∑ τ ∈ s, n τ * V τ = ∑ l ∈ Icc 1 N, ∑ τ ∈ s with l ≤ n τ, V τ := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, show {l ∈ Icc 1 N | l ≤ n τ} = Icc 1 (n τ) from
    Finset.ext fun l => by have := hn τ; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]
  simp
theorem one_level {T : RingSk} (hT : Inside T) (p : Emb → Prop) [DecidablePred p] : ∑ τ ∈ univ.filter Kept with p τ, ‖τ T‖ ^ 2 ≤
    min etot (∑ ρ ∈ (univ.filter Kept).image odd, min (#{τ : Emb | odd τ = ρ ∧ p τ} * smax ^ 2) ex) := by
  refine le_min ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _).trans hT.2.2) ?_
  rw [← sum_fiberwise_of_maps_to (g := odd) (t := (univ.filter Kept).image odd)
    fun τ hτ => mem_image_of_mem _ (mem_filter.1 hτ).1]
  refine sum_le_sum fun ρ hρ => le_min ?_ ?_
  · refine (sum_le_card_nsmul _ _ (smax ^ 2) fun τ _ => pow_le_pow_left₀ (norm_nonneg _) (hT.1 τ) 2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card fun τ hτ => ?_)) (sq_nonneg _)
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    exact ⟨hτ.2, hτ.1.2⟩
  · obtain ⟨κ, -, rfl⟩ := mem_image.1 hρ
    refine (sum_le_sum_of_subset_of_nonneg (fun τ hτ => ?_) fun _ _ _ => sq_nonneg _).trans (hT.2.1 κ)
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    exact hτ.2

theorem profile_held (hA : Abelian) : Profile := fun S ms hS σ => by
  obtain ⟨j, rfl⟩ := hA.2 σ
  have swap (h : Auto) : after RingSk.val.toRingHom j (h S) = incl (h (j S)) :=
    congrArg incl (RingEquiv.congr_fun (hA.1 j h) S)
  simp only [swap]
  refine (by_classes (j S) ms).trans ?_
  rw [by_levels _ (count ms) ms.length (fun _ => List.countP_le_length), profile_eq]
  exact sum_le_sum fun l _ => one_level (Inside.moved hS j) fun τ => l ≤ count ms τ
theorem folded (hP : Profile) : Folded := fun S w x f hS h => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, a, hd, hr, hF⟩ := meets_iff.1 h σ
  exact ⟨d, r + F, 0, by rw [a]; simp only [Claim.fold]; ring, hd,
    (norm_add_le ..).trans (add_le_add hr (hF.norm_le (hP S x.ms hS σ))), far_nil.2 ⟨rfl, le_rfl⟩⟩

theorem orbit_le (w : Seeds) (a : Fin 8 → Fin 48 → RingSk) (σ : Emb) :
    ‖σ (Claim.orbit a w)‖ ≤ √(∑ g, ∑ b, ‖σ ((auto (449, 0, 0, 0) ^ g.val) (a g b))‖ ^ 2) * reach w σ := by
  have e : σ (Claim.orbit a w) = ∑ p : Fin 8 × Fin 48,
      σ ((auto (449, 0, 0, 0) ^ p.1.val) (a p.1 p.2)) * σ ((auto (449, 0, 0, 0) ^ p.1.val) (w p.2)) := by
    simp only [Claim.orbit, map_sum, map_mul, Fintype.sum_prod_type]
  rw [e]
  exact (cauchy ..).trans (le_of_eq (by rw [Fintype.sum_prod_type, Fintype.sum_prod_type, reach]))
theorem absorbed : Absorbed := fun S w a B x f hw hx h => meets_iff.2 fun σ => by
  obtain ⟨d, r, F, e, hd, hr, hF⟩ := meets_iff.1 h σ
  refine ⟨d, r + σ (Claim.orbit a w), F, ?_, hd, (norm_add_le ..).trans (add_le_add hr ((orbit_le w a σ).trans
    (mul_le_mul_of_nonneg_left (hw σ) (Real.sqrt_nonneg _)))), hF⟩
  rw [e, hx]; simp only [Claim.absorb, Pi.zero_apply]; ring
end Graupel.Proof.Noise.Law
