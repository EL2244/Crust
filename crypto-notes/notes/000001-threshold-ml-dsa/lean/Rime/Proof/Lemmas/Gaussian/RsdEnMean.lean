import Rime.Proof.Lemmas.Gaussian.RsdEnBnd

open Finset

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 10000

namespace Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball sum_ball_prod card_ball)

def mult (a b d e i : Fin 256) : ℕ :=
  (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = d then 1 else 0) + (if i = e then 1 else 0)

lemma prod_pow_mult (x : Fin 256 → ℝ) (a b d e : Fin 256) :
    ∏ i, x i ^ mult a b d e i = x a * x b * x d * x e := by
  simp only [mult, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', mem_univ, if_true]

lemma sum_ball_four (w : ℕ) (a b d e : Fin 256) :
    ∑ c ∈ ball w, ((c a : ℝ) * c b * c d * c e) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin 256)),
        ∏ i, (if i ∈ S then ((-1 : ℤ) : ℝ) ^ mult a b d e i + ((1 : ℤ) : ℝ) ^ mult a b d e i
          else ((0 : ℤ) : ℝ) ^ mult a b d e i) := by
  rw [← sum_ball_prod w (fun i j => (j : ℝ) ^ mult a b d e i)]
  exact Finset.sum_congr rfl fun c _ => (prod_pow_mult (fun i => (c i : ℝ)) a b d e).symm

lemma sum_ball_four_odd (w : ℕ) (a b d e i0 : Fin 256) (h : Odd (mult a b d e i0)) :
    ∑ c ∈ ball w, ((c a : ℝ) * c b * c d * c e) = 0 := by
  rw [sum_ball_four]
  refine Finset.sum_eq_zero fun S _ => Finset.prod_eq_zero (mem_univ i0) ?_
  have hpos : mult a b d e i0 ≠ 0 := by rintro h0; rw [h0] at h; exact (Nat.not_odd_zero h)
  by_cases hi : i0 ∈ S
  · simp only [hi, if_true]; push_cast; rw [h.neg_one_pow, one_pow]; norm_num
  · simp only [hi, if_false]; push_cast; exact zero_pow hpos

lemma card_pair_sets {w : ℕ} (hw : 2 ≤ w) {a b : Fin 256} (hab : a ≠ b) :
    ((powersetCard w (univ : Finset (Fin 256))).filter fun S => a ∈ S ∧ b ∈ S).card = Nat.choose 254 (w - 2) := by
  have hcard : (((univ : Finset (Fin 256)).erase a).erase b).card = 254 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a)]; simp
  rw [← hcard, ← card_powersetCard]
  refine Finset.card_nbij' (fun S => (S.erase a).erase b) (fun T => insert a (insert b T)) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_erase] at hx ⊢; exact ⟨hx.1, hx.2.1, mem_univ x⟩
    · rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, hS.2.2⟩), card_erase_of_mem hS.2.1, hS.1.2]; omega
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
    have ha : a ∉ T := fun h => by have := hT.1 h; simp at this
    have hb : b ∉ T := fun h => by have := hT.1 h; simp at this
    refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    rw [card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb, hT.2]; omega
  · intro S hS
    simp only [mem_coe, mem_filter] at hS
    ext x; simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hx⟩) <;> first | exact hS.2.1 | exact hS.2.2 | exact hx
    · intro hx; by_cases h1 : x = a
      · left; exact h1
      · right; by_cases h2 : x = b
        · left; exact h2
        · right; exact ⟨h2, h1, hx⟩
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    have ha : a ∉ T := fun h => by have := hT.1 h; simp at this
    have hb : b ∉ T := fun h => by have := hT.1 h; simp at this
    ext x; simp only [mem_insert, mem_erase]
    constructor
    · rintro ⟨h2, h1, (rfl | rfl | hx)⟩
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hx
    · intro hx
      refine ⟨fun h => hb (h ▸ hx), fun h => ha (h ▸ hx), Or.inr (Or.inr hx)⟩

lemma sum_ball_sq_sq {w : ℕ} (hw : 2 ≤ w) {a b : Fin 256} (hab : a ≠ b) :
    ∑ c ∈ ball w, ((c a : ℝ) * c a * c b * c b) = 2 ^ w * Nat.choose 254 (w - 2) := by
  rw [sum_ball_four]
  have hm : ∀ i, mult a a b b i = if i = a then 2 else if i = b then 2 else 0 := by
    intro i; unfold mult; by_cases h1 : i = a
    · subst h1; simp [hab]
    · by_cases h2 : i = b <;> simp [h1, h2, Ne.symm hab]
  have hterm : ∀ S ∈ powersetCard w (univ : Finset (Fin 256)),
      ∏ i, (if i ∈ S then ((-1 : ℤ) : ℝ) ^ mult a a b b i + ((1 : ℤ) : ℝ) ^ mult a a b b i
        else ((0 : ℤ) : ℝ) ^ mult a a b b i) = if a ∈ S ∧ b ∈ S then 2 ^ w else 0 := by
    intro S hS
    have hc : S.card = w := (mem_powersetCard.1 hS).2
    have hfac : ∀ i, (if i ∈ S then ((-1 : ℤ) : ℝ) ^ mult a a b b i + ((1 : ℤ) : ℝ) ^ mult a a b b i
        else ((0 : ℤ) : ℝ) ^ mult a a b b i) =
        (if i ∈ S then 2 else (if i = a ∨ i = b then 0 else 1)) := by
      intro i; rw [hm i]; by_cases h1 : i = a
      · subst h1; by_cases hs : i ∈ S <;> simp [hs]; norm_num
      · by_cases h2 : i = b
        · subst h2; by_cases hs : i ∈ S <;> simp [hs, h1, Ne.symm hab]; norm_num
        · by_cases hs : i ∈ S <;> simp [hs, h1, h2]; norm_num
    simp only [hfac]
    by_cases hab' : a ∈ S ∧ b ∈ S
    · rw [if_pos hab']
      have : ∀ i, (if i ∈ S then (2 : ℝ) else (if i = a ∨ i = b then 0 else 1)) = if i ∈ S then 2 else 1 := by
        intro i; by_cases hs : i ∈ S
        · simp [hs]
        · have : ¬ (i = a ∨ i = b) := by rintro (rfl | rfl); exacts [hs hab'.1, hs hab'.2]
          simp [hs, this]
      simp only [this]; rw [Fintype.prod_ite_mem, prod_const, hc]
    · rw [if_neg hab']
      have : ∃ i, i ∉ S ∧ (i = a ∨ i = b) := by
        by_cases ha : a ∈ S
        · exact ⟨b, fun hb => hab' ⟨ha, hb⟩, Or.inr rfl⟩
        · exact ⟨a, ha, Or.inl rfl⟩
      obtain ⟨i, hi, hi'⟩ := this
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi, hi'])
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, card_pair_sets hw hab, nsmul_eq_mul]
  ring

lemma two_m (m : Fin 256) (h0 : m ≠ 0) (h1 : m ≠ 128) : m + m ≠ 0 := by
  revert m; decide

lemma sum_acZ_sq {w : ℕ} (hw : 2 ≤ w) {m : Fin 256} (h0 : m ≠ 0) (h1 : m ≠ 128) :
    ∑ c ∈ ball w, ((acZ c m : ℤ) : ℝ) ^ 2 = 256 * (2 ^ w * Nat.choose 254 (w - 2)) := by
  have hexp : ∀ c : Fin 256 → ℤ, ((acZ c m : ℤ) : ℝ) ^ 2 =
      ∑ k, ∑ k', (eps m k : ℝ) * eps m k' * ((c (m + k) : ℝ) * c k * c (m + k') * c k') := by
    intro c
    unfold acZ; push_cast
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
  simp only [hexp]
  rw [Finset.sum_comm]
  have hk : ∀ k, ∑ c ∈ ball w, ∑ k', (eps m k : ℝ) * eps m k' * ((c (m + k) : ℝ) * c k * c (m + k') * c k') =
      2 ^ w * Nat.choose 254 (w - 2) := by
    intro k
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ k)]
    have hzero : ∑ k' ∈ univ.erase k, ∑ c ∈ ball w,
        (eps m k : ℝ) * eps m k' * ((c (m + k) : ℝ) * c k * c (m + k') * c k') = 0 := by
      refine Finset.sum_eq_zero fun k' hk' => ?_
      have hkk : k' ≠ k := (mem_erase.1 hk').1
      rw [← Finset.mul_sum]
      suffices h : ∑ c ∈ ball w, ((c (m + k) : ℝ) * c k * c (m + k') * c k') = 0 by rw [h, mul_zero]
      by_cases hc : k = m + k'
      · refine sum_ball_four_odd w _ _ _ _ k' ?_
        have e1 : k' ≠ m + k := by
          intro h; apply two_m m h0 h1
          have : k' = m + (m + k') := by rw [← hc]; exact h
          have := congrArg (· - k') this; simp only [sub_self] at this
          rw [this]; abel
        have e2 : k' ≠ m + k' := by intro h; apply h0; have := congrArg (· - k') h; simpa using this.symm
        unfold mult; simp [e1, hkk, e2]
      · refine sum_ball_four_odd w _ _ _ _ k ?_
        have e1 : k ≠ m + k := by intro h; apply h0; have := congrArg (· - k) h; simpa using this.symm
        unfold mult; simp [e1, hc, hkk.symm]
    rw [hzero, add_zero, ← Finset.mul_sum]
    have hab : m + k ≠ k := by intro h; apply h0; have := congrArg (· - k) h; simpa using this
    have hs := sum_ball_sq_sq hw hab
    have e : ∀ c : Fin 256 → ℤ, ((c (m + k) : ℝ) * c k * c (m + k) * c k) = (c (m + k) : ℝ) * c (m + k) * c k * c k :=
      fun c => by ring
    simp only [e, hs]
    have : (eps m k : ℝ) * eps m k = 1 := by exact_mod_cast eps_sq m k
    rw [this, one_mul]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma choose_id (j : ℕ) : Nat.choose 256 (j + 2) * ((j + 2) * (j + 1)) = 256 * 255 * Nat.choose 254 j := by
  have h1 := Nat.add_one_mul_choose_eq 255 (j + 1)
  have h2 := Nat.add_one_mul_choose_eq 254 j
  calc Nat.choose 256 (j + 2) * ((j + 2) * (j + 1)) = (Nat.choose 256 (j + 2) * (j + 2)) * (j + 1) := by ring
    _ = 256 * Nat.choose 255 (j + 1) * (j + 1) := by rw [← h1]
    _ = 256 * (Nat.choose 255 (j + 1) * (j + 1)) := by ring
    _ = 256 * (255 * Nat.choose 254 j) := by rw [← h2]
    _ = _ := by ring

theorem enMean : EnMean := by
  intro τ hτ
  rcases Nat.lt_or_ge τ 2 with hs | hw
  ·
    have : ∀ c ∈ ball τ, EnZ c = 0 := by
      intro c hc
      have := enBound τ c hc
      have h0 : 0 ≤ EnZ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
      interval_cases τ <;> norm_num at this <;> linarith
    rw [Finset.sum_congr rfl this]
    have hz : (τ * (τ - 1) * 254 : ℕ) = 0 := by interval_cases τ <;> rfl
    rw [hz, Finset.sum_const_zero]; push_cast; ring
  have hR : ∑ c ∈ ball τ, ((EnZ c : ℤ) : ℝ) = 254 * (256 * (2 ^ τ * Nat.choose 254 (τ - 2))) := by
    unfold EnZ; push_cast
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨(by decide : (128 : Fin 256) ≠ 0), mem_univ _⟩)]
    have h128 : ∑ c ∈ ball τ, ((acZ c 128 : ℤ) : ℝ) ^ 2 = 0 := by simp [acZ_128]
    rw [h128, zero_add, Finset.sum_congr rfl fun m hm => sum_acZ_sq hw (mem_erase.1 (mem_erase.1 hm).2).1
      (mem_erase.1 hm).1, Finset.sum_const]
    have : ((univ.erase (0 : Fin 256)).erase 128).card = 254 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨by decide, mem_univ _⟩), card_erase_of_mem (mem_univ _)]; simp
    rw [this, nsmul_eq_mul]; push_cast; ring
  have key : (255 : ℝ) * ∑ c ∈ ball τ, ((EnZ c : ℤ) : ℝ) = ((ball τ).card : ℝ) * ((τ * (τ - 1) * 254 : ℕ) : ℝ) := by
    rw [hR, card_ball]
    obtain ⟨j, rfl⟩ : ∃ j, τ = j + 2 := ⟨τ - 2, by omega⟩
    have hc := choose_id j
    simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
    have hcR : (Nat.choose 256 (j + 2) : ℝ) * ((j + 2) * (j + 1)) = 256 * 255 * Nat.choose 254 j := by
      exact_mod_cast hc
    push_cast
    linear_combination (-(2 : ℝ) ^ (j + 2) * 254) * hcR
  have : ((255 * ∑ c ∈ ball τ, EnZ c : ℤ) : ℝ) = (((ball τ).card : ℤ) * (τ * (τ - 1) * 254 : ℕ) : ℤ) := by
    push_cast at key ⊢; linarith [key]
  exact_mod_cast this

end Rime.Lemmas.Energy
