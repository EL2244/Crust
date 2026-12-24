import Rime.Proof.Lemmas.Hybrids.CDefs

open Finset
open scoped BigOperators

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace Rime.Lemmas.Hybrids.C
open Rime.Lemmas.SampleInBall (ball weight mem_ball card_ball ball_nonempty sum_ball_prod support_mem_powersetCard)

lemma add_single_apply (c : Fin 256 → ℤ) (j k : Fin 256) (e : ℤ) :
    (c + Pi.single j e : Fin 256 → ℤ) k = if k = j then c k + e else c k := by
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma weight_eq (c : Fin 256 → ℤ) : weight c = (univ.filter fun k => c k ≠ 0).card := rfl

lemma filter_add_single {c : Fin 256 → ℤ} {j : Fin 256} {e : ℤ} (hj : c j = 0) (he : e ≠ 0) :
    (univ.filter fun k => (c + Pi.single j e : Fin 256 → ℤ) k ≠ 0) = insert j (univ.filter fun k => c k ≠ 0) := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_insert, add_single_apply]
  by_cases h : k = j
  · subst h; simp [hj, he]
  · simp [h]

lemma weight_add_single {c : Fin 256 → ℤ} {j : Fin 256} {e : ℤ} (hj : c j = 0) (he : e ≠ 0) :
    weight (c + Pi.single j e : Fin 256 → ℤ) = weight c + 1 := by
  rw [weight_eq, weight_eq, filter_add_single hj he, card_insert_of_notMem]
  simp [hj]

lemma filter_sub_single {c : Fin 256 → ℤ} {j : Fin 256} (hj : c j ≠ 0) :
    (univ.filter fun k => (c - Pi.single j (c j) : Fin 256 → ℤ) k ≠ 0) = (univ.filter fun k => c k ≠ 0).erase j := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_erase, Pi.sub_apply]
  by_cases h : k = j
  · subst h; simp
  · simp [h]

lemma weight_sub_single {c : Fin 256 → ℤ} {j : Fin 256} (hj : c j ≠ 0) :
    weight (c - Pi.single j (c j) : Fin 256 → ℤ) = weight c - 1 := by
  rw [weight_eq, weight_eq, filter_sub_single hj, card_erase_of_mem]
  simp [hj]

lemma mem_ball_add_single {k : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball (k - 1)) (hk : 1 ≤ k) {j : Fin 256}
    (hj : c j = 0) {e : ℤ} (he : e ∈ ({-1, 1} : Finset ℤ)) : (c + Pi.single j e : Fin 256 → ℤ) ∈ ball k := by
  rw [mem_ball] at hc ⊢
  have he0 : e ≠ 0 := by simp only [mem_insert, mem_singleton] at he; rcases he with h | h <;> simp [h]
  refine ⟨fun m => ?_, ?_⟩
  · rw [add_single_apply]
    split_ifs with h
    · subst h; rw [hj, zero_add]; simp only [mem_insert, mem_singleton] at he; tauto
    · exact hc.1 m
  · rw [weight_add_single hj he0, hc.2]; omega

lemma mem_ball_sub_single {k : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball k) {j : Fin 256} (hj : c j ≠ 0) :
    (c - Pi.single j (c j) : Fin 256 → ℤ) ∈ ball (k - 1) := by
  rw [mem_ball] at hc ⊢
  refine ⟨fun m => ?_, ?_⟩
  · by_cases h : m = j
    · subst h; simp
    · simp only [Pi.sub_apply, Pi.single_apply, h, if_false, sub_zero]; exact hc.1 m
  · rw [weight_sub_single hj, hc.2]

lemma val_pm {k : ℕ} {c : Fin 256 → ℤ} (hc : c ∈ ball k) {j : Fin 256} (hj : c j ≠ 0) :
    c j ∈ ({-1, 1} : Finset ℤ) := by
  rw [mem_ball] at hc
  rcases hc.1 j with h | h | h <;> simp_all

theorem card_unused {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 257) {c : Fin 256 → ℤ} (hc : c ∈ ball (k - 1)) :
    (univ.filter fun j => c j = 0).card = 257 - k := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 256))) (fun j => c j = 0)
  rw [mem_ball, weight_eq] at hc
  rw [card_univ, Fintype.card_fin] at h1
  have : (univ.filter fun j => ¬ c j = 0).card = k - 1 := hc.2
  omega

lemma card_pm : (({-1, 1} : Finset ℤ)).card = 2 := card_pair (by norm_num)

theorem ball_grow (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 256) (F : (Fin 256 → ℤ) → ℝ) :
    ∑ c ∈ ball (k - 1), ∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
      F (c + Pi.single j e) = k * ∑ c ∈ ball k, F c := by
  set S1 := (ball (k - 1)).sigma (fun c => (univ.filter fun j => c j = 0) ×ˢ ({-1, 1} : Finset ℤ)) with hS1
  set S2 := (ball k).sigma (fun c => univ.filter fun j => c j ≠ 0) with hS2
  have lhs : ∑ c ∈ ball (k - 1), ∑ j ∈ univ.filter (fun j => c j = 0), ∑ e ∈ ({-1, 1} : Finset ℤ),
      F (c + Pi.single j e) = ∑ a ∈ S1, F (a.1 + Pi.single a.2.1 a.2.2) := by
    rw [sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_product]
  have rhs : ∑ b ∈ S2, F b.1 = (k : ℝ) * ∑ c ∈ ball k, F c := by
    rw [sum_sigma, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have hcard : (univ.filter fun j => c j ≠ 0).card = k := by
      rw [mem_ball, weight_eq] at hc; exact hc.2
    calc ∑ j ∈ univ.filter (fun j => c j ≠ 0), F (⟨c, j⟩ : (_ : Fin 256 → ℤ) × Fin 256).1
        = ∑ j ∈ univ.filter (fun j => c j ≠ 0), F c := rfl
      _ = (k : ℝ) * F c := by rw [sum_const, hcard, nsmul_eq_mul]
  rw [lhs, ← rhs]
  refine sum_nbij' (fun a => ⟨a.1 + Pi.single a.2.1 a.2.2, a.2.1⟩)
    (fun b => ⟨b.1 - Pi.single b.2 (b.1 b.2), (b.2, b.1 b.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, j, e⟩ ha
    have h1 := mem_sigma.1 ha
    have hc : c ∈ ball (k - 1) := h1.1
    have h2 := mem_product.1 h1.2
    have hj : c j = 0 := (mem_filter.1 h2.1).2
    have he : e ∈ ({-1, 1} : Finset ℤ) := h2.2
    rw [hS2, mem_sigma, mem_filter]
    refine ⟨mem_ball_add_single hc hk hj he, mem_univ _, ?_⟩
    dsimp only
    rw [add_single_apply, if_pos rfl, hj, zero_add]
    rw [mem_insert, mem_singleton] at he
    rcases he with h | h <;> rw [h] <;> norm_num
  · rintro ⟨c, j⟩ hb
    have h1 := mem_sigma.1 hb
    have hc : c ∈ ball k := h1.1
    have hj : c j ≠ 0 := (mem_filter.1 h1.2).2
    rw [hS1, mem_sigma, mem_product, mem_filter]
    refine ⟨mem_ball_sub_single hc hj, ⟨mem_univ _, ?_⟩, val_pm hc hj⟩
    dsimp only
    simp only [Pi.sub_apply, Pi.single_eq_same, sub_self]
  · rintro ⟨c, j, e⟩ ha
    have hj : c j = 0 := (mem_filter.1 (mem_product.1 (mem_sigma.1 ha).2).1).2
    have hv : (c + Pi.single j e : Fin 256 → ℤ) j = e := by rw [add_single_apply, if_pos rfl, hj, zero_add]
    dsimp only
    rw [hv, add_sub_cancel_right]
  · rintro ⟨c, j⟩ _
    dsimp only
    rw [sub_add_cancel]
  · rintro ⟨c, j, e⟩ _
    rfl

theorem card_grow (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 256) :
    (k : ℝ) * (ball k).card = 2 * (257 - k : ℕ) * (ball (k - 1)).card := by
  have h0 := ball_grow k hk hk' fun _ => 1
  have h1 : ∑ _c ∈ ball k, (1 : ℝ) = (ball k).card := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [h1] at h0
  rw [← h0]
  have e : ∀ c ∈ ball (k - 1), ∑ j ∈ univ.filter (fun j => c j = 0), ∑ _e ∈ ({-1, 1} : Finset ℤ),
      (1 : ℝ) = 2 * (257 - k : ℕ) := by
    intro c hc
    have h3 : (univ.filter fun j => c j = 0).card = 257 - k := card_unused hk (by omega) hc
    calc ∑ j ∈ univ.filter (fun j => c j = 0), ∑ _e ∈ ({-1, 1} : Finset ℤ), (1 : ℝ)
        = ∑ j ∈ univ.filter (fun j => c j = 0), (2 : ℝ) :=
          sum_congr rfl fun j _ => by rw [sum_const, card_pm, nsmul_eq_mul, mul_one]; norm_num
      _ = ((257 - k : ℕ) : ℝ) * 2 := by rw [sum_const, h3, nsmul_eq_mul]
      _ = 2 * (257 - k : ℕ) := by ring
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  ring

theorem avg_grow (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 256) (F : (Fin 256 → ℤ) → ℝ) :
    avgB k F = avgB (k - 1) (fun c => (∑ j ∈ univ.filter (fun j => c j = 0),
      ∑ e ∈ ({-1, 1} : Finset ℤ), F (c + Pi.single j e)) / (2 * (257 - k : ℕ))) := by
  unfold avgB
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hm : ((257 - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 257 - k ≠ 0)
  have hb : ((ball (k - 1)).card : ℝ) ≠ 0 := by
    exact_mod_cast (ball_nonempty (w := k - 1) (by omega)).card_pos.ne'
  have hbk : ((ball k).card : ℝ) = 2 * (257 - k : ℕ) * (ball (k - 1)).card / k := by
    rw [← card_grow k hk hk', mul_div_cancel_left₀ _ hk0]
  have hs : ∑ c ∈ ball k, F c = (∑ c ∈ ball (k - 1), ∑ j ∈ univ.filter (fun j => c j = 0),
      ∑ e ∈ ({-1, 1} : Finset ℤ), F (c + Pi.single j e)) / k := by
    rw [ball_grow k hk hk' F, mul_div_cancel_left₀ _ hk0]
  rw [hs, hbk, ← sum_div]
  generalize (∑ c ∈ ball (k - 1), ∑ j ∈ univ.filter (fun j => c j = 0),
      ∑ e ∈ ({-1, 1} : Finset ℤ), F (c + Pi.single j e)) = S
  generalize ((257 - k : ℕ) : ℝ) = M at hm ⊢
  generalize ((ball (k - 1)).card : ℝ) = B at hb ⊢
  generalize (k : ℝ) = K at hk0 ⊢
  field_simp

end Rime.Lemmas.Hybrids.C
