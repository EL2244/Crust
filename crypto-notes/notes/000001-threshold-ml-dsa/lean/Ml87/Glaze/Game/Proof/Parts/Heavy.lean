import Ml87.Glaze.Game.Proof.Parts.Fair
import Ml87.Glaze.Game.Proof.Parts.Sizes
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `Glaze.Game.Proof.Parts.Heavy` at the constants of ML-DSA-87.
/-! # Whole answers are not light -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Function Classical OnEngine
open Finset hiding image
variable {α β : Type} {b : ℕ}

theorem gauss_flat : gauss 0 0 = pure 0 := by
  unfold gauss
  refine dif_neg fun h => h.2 ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero, Real.exp_zero, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
theorem zero_mem (s : ℝ) : gauss s 0 0 ≠ 0 := by
  by_cases h : s = 0
  · rw [h, gauss_flat]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · exact (Gauss.gauss_pos h ..).ne'
theorem pair_support (s t : ℝ) : (gauss₂ s t).support.encard = 1 ∨ (gauss₂ s t).support.encard = ⊤ := by
  by_cases hs : s = 0
  · by_cases ht : t = 0
    · refine .inl (Set.encard_eq_one.2 ⟨0, Set.ext fun x => ?_⟩)
      simp only [hs, ht, PMF.mem_support_iff, Gauss.gauss₂_apply, gauss_flat, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, true_imp_iff,
        Set.mem_singleton_iff, Prod.ext_iff, funext_iff]
      exact and_congr (forall_congr' fun _ => PMF.mem_support_pure_iff ..) (forall_congr' fun _ => PMF.mem_support_pure_iff ..)
    · refine .inr (Set.encard_eq_top (Set.infinite_of_injective_forall_mem (f := fun k : ℤ => ((0, fun _ => k) : Pair))
        (fun _ _ e => congrFun (congrArg (·.2) e) 0) fun k => ?_))
      simp only [PMF.mem_support_iff, Gauss.gauss₂_apply, mul_ne_zero_iff, prod_ne_zero_iff]
      exact ⟨fun _ _ => zero_mem s, fun _ _ => (Gauss.gauss_pos ht ..).ne'⟩
  · refine .inr (Set.encard_eq_top (Set.infinite_of_injective_forall_mem (f := fun k : ℤ => ((fun _ => k, 0) : Pair))
      (fun _ _ e => congrFun (congrArg (·.1) e) 0) fun k => ?_))
    simp only [PMF.mem_support_iff, Gauss.gauss₂_apply, mul_ne_zero_iff, prod_ne_zero_iff]
    exact ⟨fun _ _ => (Gauss.gauss_pos hs ..).ne', fun _ _ => zero_mem t⟩
theorem Light.cases {p : PMF α} (h : Light b p) : p.support.encard ≤ 2 ^ b ∨ p.support.encard = 1 ∨ p.support.encard = ⊤ := by
  cases h with
  | few h => exact .inl h
  | pair => exact .inr (pair_support ..)
/-- A finite support with more than `2 ^ b` points. -/
theorem not_light {p : PMF α} (fin : p.support.Finite) [Finite β] (f : β → α) (inj : Injective f) (mem : ∀ w, f w ∈ p.support) {c : ℕ}
    (card : Nat.card β = 2 ^ c) (big : b < c) : ¬ Light b p := fun h => by
  have low : (2 : ℕ∞) ^ c ≤ p.support.encard := by
    refine le_trans ?_ (Set.encard_le_encard (Set.range_subset_iff.2 mem))
    rw [← Set.image_univ, inj.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard, card, Nat.cast_pow, Nat.cast_ofNat]
  have lt : ((2 ^ b : ℕ) : ℕ∞) < (2 ^ c : ℕ) := Nat.cast_lt.2 (Nat.pow_lt_pow_right one_lt_two big)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at lt
  rcases h.cases with h | h | h
  exacts [(lt.trans_le low).not_ge h, (lt.trans_le low).not_ge (h.le.trans (one_le_pow₀ one_le_two)), fin.encard_lt_top.ne h]
theorem mem_product {σ : Cut α} {μ} (h : σ.Product μ) {v} : v ∈ μ.support ↔ ∀ i, σ.e v i ∈ (σ.β i).support := by
  simp only [PMF.mem_support_iff, h v, prod_ne_zero_iff, mem_univ, true_imp_iff]
theorem finite_product {σ : Cut α} {μ} (h : σ.Product μ) (fin : ∀ i, (σ.β i).support.Finite) : μ.support.Finite :=
  ((Set.Finite.pi' fin).preimage σ.e.injective.injOn).subset fun _ hv => (mem_product h).1 hv
theorem card_words {I : Type} [Finite I] {c : ℕ} (h : Nat.card α = 2 ^ c) : Nat.card (I → α) = 2 ^ (c * Nat.card I) := by
  rw [Nat.card_fun, h, pow_mul]
theorem pool_heavy {Γ : Setting} {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws) (s id i) (B : ℕ) (big : b < 256 * B) :
    ¬ Light b (Streams.law N (.pool s id i B)) := by
  obtain ⟨a, ha⟩ := (each (B * Γ.ρ.K) fun _ => do pure (← each 257 fun _ => normalWord, ← Common.unif _) : PMF (_ → Streams.Fixing)).support_nonempty
  refine not_light (Set.toFinite _) (fun w : Fin B → B32 => (a, w, 0, 0)) (fun _ _ e => congrArg (·.2.1) e) (fun w => ?_)
    (card_words (card_words (c := 8) (Nat.card_fin _))) (by simpa only [Nat.card_fin] using big)
  simp only [Streams.law, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha ⊢
  exact ⟨a, ha, w, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩
theorem tries_heavy {Γ : Setting} (P : Routine Γ.Δ Γ.R) (k : Fin Γ.ρ.K) (fin : ∀ t, (P.base t).support.Finite) : ¬ Light (2 ^ 23) (Streams.tries P).law := by
  choose n hn using fun t => (P.base t).support_nonempty
  have h := Streams.tries_product P
  refine not_light (finite_product h ?_) (fun w : Fin (15 * 256) → Fin 512 → Word 128 × Word 64 => (0, fun _ => (0, fun _ => (fun t => n t, w))))
    (fun _ _ e => congrArg (fun x => ((x.2 k).2 0).2) e) (fun w => (mem_product h).2 ?_)
    (card_words (card_words (c := 128 + 64) (by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, pow_add]))) (by simp only [Nat.card_fin]; norm_num)
  · rintro (_ | ⟨_, _ | ⟨_, _ | _⟩⟩)
    exacts [Set.toFinite _, Set.toFinite _, fin _, Set.toFinite _]
  · rintro (_ | ⟨_, _ | ⟨_, _ | _⟩⟩)
    exacts [PMF.mem_support_uniformOfFintype _, PMF.mem_support_uniformOfFintype _, hn _, PMF.mem_support_uniformOfFintype _]
theorem Bits.finite {p : PMF α} (h : Bits p b) : p.support.Finite := Set.finite_of_encard_le_coe (k := 2 ^ b) (by exact_mod_cast h)
theorem wholesAreHeavy : WholesAreHeavy := fun ρ row L σ =>
  ⟨fun N s id i => pool_heavy N s id i _ (by norm_num), tries_heavy (Γ := ρ.written L) _
    ⟨0, (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.K) ρ row⟩ fun t => (bits_sampled ((ρ.written L).row t)).finite⟩

end Glaze.Game.OnParts
