import Common.Tools.ChallengeMoment
import Moulin.Statement.Test
/-! # A uniform challenge passes the filter with chance at least 0.063

The mean of the filter's sum of squared autocorrelations over a uniform challenge of weight 49 is 127 · 49 · 48/255,
about 1,171.4, so by Markov's inequality at most 298,704/319,005 of challenges fail the filter. The computed share that
passes is 0.68. -/
noncomputable section
set_option linter.constructorNameAsVariable false
namespace Moulin.Live
open Finset Common.Challenge
attribute [local irreducible] ball

/-- The count of j among four indices. -/
def mult (j a b a' b' : Fin 256) : ℕ :=
  (if j = a then 1 else 0) + (if j = b then 1 else 0) + (if j = a' then 1 else 0) + (if j = b' then 1 else 0)

theorem prod_four (c : Fin 256 → ℤ) (a b a' b' : Fin 256) :
    ∏ i, ((if i = a then (c i : ℝ) else 1) * (if i = b then (c i : ℝ) else 1) * (if i = a' then (c i : ℝ) else 1) *
      (if i = b' then (c i : ℝ) else 1)) = (c a : ℝ) * c b * c a' * c b' := by
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

theorem factor_eq (a b a' b' j : Fin 256) (x : ℤ) :
    (if j = a then (x : ℝ) else 1) * (if j = b then (x : ℝ) else 1) * (if j = a' then (x : ℝ) else 1) *
      (if j = b' then (x : ℝ) else 1) = (x : ℝ) ^ mult j a b a' b' := by
  unfold mult
  split_ifs <;> ring

/-- A product of four coefficients in which some index occurs an odd number of times has mean 0. -/
theorem sum_ball_four (w : ℕ) (a b a' b' j : Fin 256) (hodd : Odd (mult j a b a' b')) :
    ∑ c ∈ ball w, (c a : ℝ) * c b * c a' * c b' = 0 := by
  have h := sum_ball_prod w fun i x => (if i = a then (x : ℝ) else 1) * (if i = b then (x : ℝ) else 1) *
    (if i = a' then (x : ℝ) else 1) * (if i = b' then (x : ℝ) else 1)
  simp only [prod_four] at h
  rw [h]
  refine sum_eq_zero fun S _ => prod_eq_zero (mem_univ j) ?_
  simp only [factor_eq]
  have hm : mult j a b a' b' ≠ 0 := fun e => by rw [e] at hodd; exact (Nat.not_odd_zero hodd)
  split_ifs
  · push_cast; rw [hodd.neg_one_pow, one_pow]; ring
  · push_cast; exact zero_pow hm

/-- The same mean when two distinct indices occur twice each: 2^w times the number of supports that hold both. -/
theorem sum_ball_sq_sq (w : ℕ) {a b : Fin 256} (hab : a ≠ b) :
    ∑ c ∈ ball w, (c a : ℝ) * c b * c a * c b = 2 ^ w * #{S ∈ powersetCard w (univ : Finset (Fin 256)) | a ∈ S ∧ b ∈ S} := by
  have h := sum_ball_prod w fun i x => (if i = a then (x : ℝ) else 1) * (if i = b then (x : ℝ) else 1) *
    (if i = a then (x : ℝ) else 1) * (if i = b then (x : ℝ) else 1)
  simp only [prod_four] at h
  simp only [factor_eq] at h
  rw [h, card_filter]; push_cast; rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hcard : #S = w := (mem_powersetCard.1 hS).2
  have hmult (x : Fin 256) : mult x a b a b = if x = a ∨ x = b then 2 else 0 := by
    unfold mult; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp_all
  simp only [hmult]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [if_pos ⟨ha, hb⟩, mul_one, ← hcard, ← prod_const (s := S) (2 : ℝ),
      ← prod_subset (subset_univ S) (fun x _ hx => by
        have : x ≠ a := fun e => hx (e ▸ ha)
        have : x ≠ b := fun e => hx (e ▸ hb)
        simp [hx, *])]
    refine prod_congr rfl fun x hx => ?_
    rw [if_pos hx]; split_ifs <;> norm_num
  · rw [if_neg (fun h => hb h.2), mul_zero]
    exact prod_eq_zero (mem_univ b) (by simp [hb])
  · rw [if_neg (fun h => ha h.1), mul_zero]
    exact prod_eq_zero (mem_univ a) (by simp [ha])
  · rw [if_neg (fun h => ha h.1), mul_zero]
    exact prod_eq_zero (mem_univ a) (by simp [ha])

/-- The supports of weight w that hold two given indices. -/
theorem card_with_pair (w : ℕ) (hw : 2 ≤ w) {a b : Fin 256} (hab : a ≠ b) :
    #{S ∈ powersetCard w (univ : Finset (Fin 256)) | a ∈ S ∧ b ∈ S} = Nat.choose 254 (w - 2) := by
  have hp : #({a, b} : Finset (Fin 256)) = 2 := Finset.card_pair hab
  have e : #(univ \ ({a, b} : Finset (Fin 256))) = 254 := by rw [card_sdiff_of_subset (subset_univ _), hp, card_univ, Fintype.card_fin]
  rw [← e, ← card_powersetCard]
  refine card_nbij' (fun S => S \ {a, b}) (fun T => T ∪ {a, b}) (fun S hS => ?_) (fun T hT => ?_) (fun S hS => ?_) (fun T hT => ?_)
  · obtain ⟨h1, ha, hb⟩ := by simpa [mem_filter, mem_powersetCard] using hS
    have sub : ({a, b} : Finset (Fin 256)) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    simp only [coe_filter, Set.mem_setOf_eq, mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, by rw [card_sdiff_of_subset sub, h1, hp]⟩
  · simp only [mem_coe, mem_powersetCard] at hT
    have dj : Disjoint T {a, b} := disjoint_left.2 fun x hx h => (mem_sdiff.1 (hT.1 hx)).2 h
    simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, mem_union, mem_insert, mem_singleton, or_true, true_or,
      and_true, subset_univ, true_and]
    rw [card_union_of_disjoint dj, hT.2, hp]; omega
  · obtain ⟨-, ha, hb⟩ := by simpa [mem_filter, mem_powersetCard] using hS
    have sub : ({a, b} : Finset (Fin 256)) ⊆ S := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    exact sdiff_union_of_subset sub
  · simp only [mem_coe, mem_powersetCard] at hT
    have dj : Disjoint T {a, b} := disjoint_left.2 fun x hx h => (mem_sdiff.1 (hT.1 hx)).2 h
    exact union_sdiff_cancel_right dj

open Fin.CommRing in
theorem fin_facts (e e' k : Fin 256) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 127) :
    k - e ≠ -e ∧ (e' = e + k → k - e ≠ -e') ∧ (e ≠ e' → -e ≠ -e' ∧ k - e ≠ k - e') ∧ (e' ≠ e + k → -e ≠ k - e') := by
  have k0 : k ≠ 0 := fun h => by subst h; simp at hk1
  refine ⟨fun h => k0 (by linear_combination h), fun h h' => ?_, fun h => ⟨fun h' => h (by linear_combination -h'),
    fun h' => h (by linear_combination -h')⟩, fun h h' => h (by linear_combination h')⟩
  have : k + k = 0 := by rw [h] at h'; linear_combination h'
  have := congrArg Fin.val this
  rw [Fin.val_add] at this; simp at this; omega

/-- The autocorrelation of c at k, as a sum over pairs of coefficients. -/
theorem mul_conj_eq (c : Moulin.Poly) (k : Fin 256) :
    (Moulin.Poly.mul c (Moulin.Poly.conj c) k : ℝ) = ∑ e, ((if e ≤ k then 1 else -1) * (if e = 0 then 1 else -1) : ℝ) * c (k - e) * c (-e) := by
  unfold Moulin.Poly.mul Moulin.Poly.conj
  push_cast
  refine sum_congr rfl fun e _ => ?_
  by_cases h0 : e = 0
  · subst h0; simp
  · split_ifs <;> simp_all <;> ring

/-- **The mean of the filter's sum.** Over a uniform challenge of weight 49 it is 127 · 49 · 48/255. -/
theorem sum_sides (k : Fin 256) (hk1 : 1 ≤ k.val) (hk2 : k.val ≤ 127) :
    ∑ c ∈ ball 49, ((Moulin.Poly.mul c (Moulin.Poly.conj c) k : ℤ) : ℝ) ^ 2 = (ball 49).card * (49 * 48 / 255) := by
  have k0 : k ≠ 0 := fun h => by subst h; simp at hk1
  simp_rw [mul_conj_eq, sq, sum_mul_sum]
  rw [sum_comm]
  have diag (e : Fin 256) : ∑ c ∈ ball 49, ∑ e', ((if e ≤ k then 1 else -1) * (if e = 0 then 1 else -1) : ℝ) * c (k - e) * c (-e) *
      (((if e' ≤ k then 1 else -1) * (if e' = 0 then 1 else -1) : ℝ) * c (k - e') * c (-e')) =
      2 ^ 49 * Nat.choose 254 47 := by
    rw [sum_comm, sum_eq_single e]
    · have hab := (fin_facts e e k hk1 hk2).1
      have s : ∀ c : Fin 256 → ℤ, ((if e ≤ k then 1 else -1) * (if e = 0 then 1 else -1) : ℝ) * c (k - e) * c (-e) *
          (((if e ≤ k then 1 else -1) * (if e = 0 then 1 else -1) : ℝ) * c (k - e) * c (-e)) =
          (c (k - e) : ℝ) * c (-e) * c (k - e) * c (-e) := fun c => by split_ifs <;> ring
      simp_rw [s]
      rw [sum_ball_sq_sq 49 hab, card_with_pair 49 (by norm_num) hab]
    · intro e' _ hne
      obtain ⟨-, h4, h5, h6⟩ := fin_facts e e' k hk1 hk2
      have hne' : e ≠ e' := Ne.symm hne
      obtain ⟨h5a, h5b⟩ := h5 hne'
      have zero : ∑ c ∈ ball 49, (c (k - e) : ℝ) * c (-e) * c (k - e') * c (-e') = 0 := by
        by_cases hd : e' = e + k
        · refine sum_ball_four 49 _ _ _ _ (k - e) ?_
          have h1 := (fin_facts e e' k hk1 hk2).1
          simp [mult, h1, h5b, h4 hd, k0]
        · refine sum_ball_four 49 _ _ _ _ (-e) ?_
          have h1 := (fin_facts e e' k hk1 hk2).1
          simp [mult, h1, Ne.symm h1, h6 hd, h5a]
      calc _ = ((if e ≤ k then 1 else -1) * (if e = 0 then 1 else -1) * ((if e' ≤ k then 1 else -1) * (if e' = 0 then 1 else -1)) : ℝ) *
            ∑ c ∈ ball 49, (c (k - e) : ℝ) * c (-e) * c (k - e') * c (-e') := by
              rw [mul_sum]; exact sum_congr rfl fun c _ => by ring
        _ = 0 := by rw [zero, mul_zero]
    · intro h; exact absurd (mem_univ e) h
  simp_rw [diag]
  rw [sum_const, card_univ, Fintype.card_fin, card_ball]
  have h1 := Nat.add_one_mul_choose_eq 255 48
  have h2 := Nat.add_one_mul_choose_eq 254 47
  have key : Nat.choose 256 49 * 49 * 48 = 256 * 255 * Nat.choose 254 47 := by
    norm_num at h1 h2; nlinarith
  have c256 : ((Nat.choose 256 49 : ℕ) : ℝ) = 256 * 255 * Nat.choose 254 47 / (49 * 48) := by
    generalize Nat.choose 256 49 = A at key ⊢
    generalize Nat.choose 254 47 = B at key ⊢
    rw [eq_div_iff (by norm_num)]
    have := congrArg (Nat.cast : ℕ → ℝ) key
    push_cast at this; linarith
  rw [nsmul_eq_mul]; push_cast; rw [c256]; ring

theorem card_split {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (#{x ∈ s | p x} : ℝ) + #{x ∈ s | ¬ p x} = #s := by
  have := card_filter_add_card_filter_not (s := s) p
  exact_mod_cast this

theorem share_arith {F G N : ℝ} (hs : F + G = N) (m : G * 1251 ≤ N * (127 * (49 * 48 / 255))) :
    N * (20301 / 319005) ≤ F := by linarith

open scoped Classical in
/-- **The filter.** At least 20,301/319,005 of the challenges of weight 49 pass it. -/
theorem filter_share : (ball 49).card * (20301 / 319005 : ℝ) ≤ #{c ∈ ball 49 | Moulin.Filter c} := by
  have total : ∑ c ∈ ball 49, ((Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ) : ℝ) = (ball 49).card * (127 * (49 * 48 / 255)) := by
    have e : ∀ c : Moulin.Poly, ((Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ) : ℝ) =
        ∑ k ∈ (univ : Finset (Fin 256)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ 127), ((Moulin.Poly.mul c (Moulin.Poly.conj c) k : ℤ) : ℝ) ^ 2 := fun c => by
      unfold Moulin.sides; push_cast; rfl
    simp_rw [e]
    rw [sum_comm, sum_congr rfl fun k hk => sum_sides k (mem_filter.1 hk).2.1 (mem_filter.1 hk).2.2, sum_const]
    have : #((univ : Finset (Fin 256)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ 127)) = 127 := by
      have hm : ((univ : Finset (Fin 256)).filter (fun k => 1 ≤ k.val ∧ k.val ≤ 127)).map Fin.valEmbedding = Finset.Icc 1 127 := by
        ext n
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Icc]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hn; exact ⟨⟨n, by omega⟩, hn, rfl⟩
      rw [← card_map Fin.valEmbedding, hm, Nat.card_Icc]
    rw [this]; push_cast; ring
  have markov : (#{c ∈ ball 49 | ¬ Moulin.Filter c} : ℝ) * 1251 ≤ ∑ c ∈ ball 49, ((Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ) : ℝ) := by
    rw [card_filter]; push_cast; rw [sum_mul]
    refine sum_le_sum fun c _ => ?_
    by_cases h : Moulin.Filter c
    · simp only [h, not_true_eq_false, if_false, zero_mul]
      unfold Moulin.sides; push_cast
      exact sum_nonneg fun k _ => sq_nonneg _
    · simp only [h, not_false_eq_true, if_true, one_mul]
      unfold Moulin.Filter at h
      have : (1251 : ℤ) ≤ Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 := by
        have := not_le.1 h; omega
      exact_mod_cast this
  have hs := card_split (ball 49) Moulin.Filter
  exact share_arith hs (markov.trans total.le)
end Moulin.Live
