import Graupel.Proof.Delivery.HintJoin
import Graupel.Proof.Delivery.HintMorePlan
/-! # Graupel: the parts of the larger factor add up -/
noncomputable section
namespace Graupel.Luck.Hint.More
open Classical Finset Function Common Graupel.Live
open scoped BigOperators
set_option maxRecDepth 20000

section Abstract
variable {K I Ω : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype Ω]
/-- The bound on the mean, for any cost that is at least 1 where h holds with many marks. -/
theorem bound (h : Ω → K → Prop) (s : Ω → K → ℤ) (B : Ω → K → K → Prop) (hB : ∀ m k k', s m k' ≤ s m k → B m k k')
    (b : Ω → K → I → Bool) (cost : Ω → K → ℝ) (c0 : ∀ m k, 0 ≤ cost m k)
    (c1 : ∀ m k, h m k → 56 ≤ #{i | b m k i} → 1 ≤ cost m k) {a p w : ℝ} (ha : ∀ k, a ≤ 𝔼 m, ind (h m k))
    (hp : ∀ k, ∑ k' ∈ univ.erase k, 𝔼 m, ind (h m k ∧ B m k k') ≤ p) (hw : ∀ k, 𝔼 m, cost m k ≤ w) :
    Fintype.card K * (a - p - w) ≤ 𝔼 m, ind (∃ k, (∀ k' ≠ k, s m k < s m k') ∧ #{i | b m k i} ≤ 55) := by
  have term (m k) : ind (h m k) - ∑ k' ∈ univ.erase k, ind (h m k ∧ B m k k') - cost m k ≤
      ind ((∀ k' ≠ k, s m k < s m k') ∧ #{i | b m k i} ≤ 55) := by
    have p : 0 ≤ ∑ k' ∈ univ.erase k, ind (h m k ∧ B m k k') := sum_nonneg fun _ _ => ind_nonneg _
    have := c0 m k
    by_cases hh : h m k
    · rw [ind_pos hh]
      by_cases alone : ∀ k' ≠ k, s m k < s m k'
      · by_cases few : #{i | b m k i} ≤ 55
        · rw [ind_pos ⟨alone, few⟩]; linarith
        · have := c1 m k hh (not_le.1 few)
          rw [ind_neg fun x => few x.2]; linarith
      · obtain ⟨k', ne, le⟩ : ∃ k' ≠ k, s m k' ≤ s m k := by simpa using alone
        have := single_le_sum (f := fun k' => ind (h m k ∧ B m k k')) (fun _ _ => ind_nonneg _)
          (mem_erase.2 ⟨ne, mem_univ k'⟩)
        rw [ind_pos ⟨hh, hB m k k' le⟩] at this
        rw [ind_neg fun x => alone x.1]; linarith
    · have := ind_nonneg ((∀ k' ≠ k, s m k < s m k') ∧ #{i | b m k i} ≤ 55)
      rw [ind_neg hh]; linarith
  refine le_trans ?_ (expect_le_expect fun m _ => (sum_le_sum fun k _ => term m k).trans (sum_alone (s m) _))
  rw [expect_sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun k _ => ?_
  rw [expect_sub_distrib, expect_sub_distrib, expect_sum_comm]
  linarith [ha k, hp k, hw k]
theorem singles (h : Prop) (hh : h) (b : I → Bool) : ∑ i, ind (h ∧ b i) = (#{i | b i} : ℕ) := by
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by cases b i <;> simp [ind, hh]
theorem doubles (h : Prop) (hh : h) (b : I → Bool) (many : 56 ≤ #{i | b i}) :
    3080 ≤ ∑ i, ∑ j ∈ univ.erase i, ind (h ∧ b i ∧ b j) := by
  have w : (56 : ℝ) ≤ (#{i | b i} : ℕ) := by exact_mod_cast many
  have row (i) (hi : i ∈ ({i | b i} : Finset I)) : 55 ≤ ∑ j ∈ univ.erase i, ind (h ∧ b i ∧ b j) := by
    have bi : b i = true := (mem_filter.1 hi).2
    have := add_sum_erase univ (fun j => ind (h ∧ b j)) (mem_univ i)
    rw [singles h hh, ind_pos ⟨hh, bi⟩] at this
    simp only [bi, true_and]
    linarith
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ({i | b i} : Finset I))
    fun _ _ _ => sum_nonneg fun _ _ => ind_nonneg _)
  refine le_trans ?_ (card_nsmul_le_sum _ _ 55 row)
  rw [nsmul_eq_mul]
  linarith
end Abstract

/-- Pairs in one polynomial and pairs in different polynomials. -/
theorem pair_total (P Q : Fin 6 × Fin 256 → ℝ) :
    ∑ x, ∑ y ∈ univ.erase x, (if x.1 = y.1 then (Q x + Q y) / 2 else P x * P y) ≤ 5 / 6 * (∑ x, P x) ^ 2 + 255 * ∑ x, Q x := by
  have off (x : Fin 6 × Fin 256) : ∑ y ∈ univ.erase x, (if x.1 = y.1 then (Q x + Q y) / 2 else P x * P y) =
      ∑ y, (if x.1 = y.1 then (Q x + Q y) / 2 else P x * P y) - Q x := by
    rw [sum_erase_eq_sub (mem_univ x), if_pos rfl, add_self_div_two]
  let A (p : Fin 6) := ∑ a, P (p, a)
  let B (p : Fin 6) := ∑ a, Q (p, a)
  have block (p p' : Fin 6) : ∑ a, ∑ a', (if p = p' then (Q (p, a) + Q (p', a')) / 2 else P (p, a) * P (p', a')) =
      A p * A p' + if p = p' then 256 * B p - A p ^ 2 else 0 := by
    by_cases e : p = p'
    · subst e
      simp only [if_true, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, B]
      push_cast; ring
    · simp only [e, if_false, add_zero, A, sum_mul_sum]
  have all : ∑ x, ∑ y, (if x.1 = y.1 then (Q x + Q y) / 2 else P x * P y) = (∑ p, A p) ^ 2 + (256 * ∑ p, B p - ∑ p, A p ^ 2) := by
    rw [Fintype.sum_prod_type, sq, sum_mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm, sum_congr rfl fun p' _ => block p p', sum_add_distrib, sum_ite_eq, if_pos (mem_univ p)]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := A)
  rw [card_univ, Fintype.card_fin] at cs
  rw [sum_congr rfl fun x _ => off x, sum_sub_distrib, all, Fintype.sum_prod_type P, Fintype.sum_prod_type Q]
  push_cast at cs
  linarith
theorem pair_places (P Q : Place → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, (if i.divNat = j.divNat then (Q i + Q j) / 2 else P i * P j) ≤
      5 / 6 * (∑ i, P i) ^ 2 + 255 * ∑ i, Q i := by
  have := pair_total (fun x => P (finProdFinEquiv x)) fun x => Q (finProdFinEquiv x)
  rw [Equiv.sum_comp finProdFinEquiv P, Equiv.sum_comp finProdFinEquiv Q] at this
  refine le_of_eq_of_le ?_ this
  rw [← Equiv.sum_comp finProdFinEquiv]
  refine sum_congr (Eq.refl _) fun x _ => (sum_equiv finProdFinEquiv (fun y => by simp) fun y _ => ?_).symm
  have (z : Fin 6 × Fin 256) : (finProdFinEquiv z).divNat = z.1 := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply z)
  rw [this, this]

theorem card_near (k : Fin 8192) : #{k' | Near k k'} = 32 := by
  have e : ({k' | Near k k'} : Finset (Fin 8192)) =
      univ.image fun r : Fin 32 => (⟨512 * (k.val / 512) + 16 * r.val + k.val % 16, by omega⟩ : Fin 8192) := by
    ext k'
    simp only [mem_filter, mem_univ, true_and, mem_image, Fin.ext_iff]
    rw [Near]
    have low := Nat.mod_lt k.val (show 0 < 16 by norm_num)
    generalize k.val % 16 = e at low ⊢
    generalize k.val / 512 = a
    refine ⟨fun ⟨h, h'⟩ => ⟨⟨k'.val % 512 / 16, by omega⟩, ?_⟩, fun ⟨r, h⟩ => ?_⟩
    · have := Nat.div_add_mod k'.val 512
      have := Nat.div_add_mod (k'.val % 512) 16
      have := Nat.mod_mod_of_dvd k'.val (show 16 ∣ 512 by norm_num)
      dsimp only
      omega
    · have := r.2
      rw [← h]
      constructor <;> omega
  rw [e, card_image_of_injective _ fun r r' h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega), card_fin]
theorem pair_sum (k : Fin 8192) (f : Fin 8192 → ℝ) {a b : ℝ} (near : ∀ k', k ≠ k' → f k' ≤ a) (far : ∀ k', ¬ Near k k' → f k' ≤ b) :
    ∑ k' ∈ univ.erase k, f k' ≤ 8160 * b + 31 * a := by
  have self : Near k k := ⟨rfl, rfl⟩
  have c₁ : #{k' ∈ univ.erase k | Near k k'} = 31 := by
    rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, self⟩), card_near]
  have c₂ : #{k' ∈ univ.erase k | ¬ Near k k'} = 8160 := by
    have := card_filter_add_card_filter_not (s := univ.erase k) (Near k)
    rw [c₁, card_erase_of_mem (mem_univ k), card_fin] at this
    omega
  rw [← sum_filter_add_sum_filter_not _ (Near k), add_comm]
  refine add_le_add ((sum_le_card_nsmul _ _ b fun k' h => far k' (mem_filter.1 h).2).trans_eq ?_)
    ((sum_le_card_nsmul _ _ a fun k' h => near k' (mem_erase.1 (mem_filter.1 h).1).1.symm).trans_eq ?_)
  · rw [c₂, nsmul_eq_mul]; norm_num
  · rw [c₁, nsmul_eq_mul]; norm_num

/-- The bound at any level T, for any cost of a heavy hint. -/
theorem general (modelled : Modelled) (single : Single) (pairs : Pairs) (far : PairsFar) {T n : ℕ} {M p p' L κ : ℝ}
    (mass : M ≤ 8192 * cdf up 1536 T) (mix : bothMix T ≤ p) (both' : both T ≤ p')
    (cost : Finset Party → Vec 6 ℤ → Challenge → Model → Fin 8192 → ℝ) (c0 : ∀ S V c m k, 0 ≤ cost S V c m k)
    (c1 : ∀ S V c m k, coarse (digits S m k) ≤ T → 56 ≤ #{i | hints S V c m k i} → 1 ≤ cost S V c m k)
    (hw : ∀ S V c k, GoodChallenge c → ∑ i, ((V i : ℝ) ^ 2 + (#S + 2) * 65536) ≤ L + 1536 * (n + 1) * 65536 →
      𝔼 m, cost S V c m k ≤ κ) :
    Hinted n L (M * (1 - 1536 / q) - 8192 * 1.456 * (8160 * p + 31 * p') - 8192 * κ) := fun S s c y ne few good ⟨spans, short⟩ => by
  refine le_trans ?_ (modelled S _ s c y (isLeast_min' S ne) spans)
  set S' := S.erase (S.min' ne)
  set V := rest S s c y
  have count : (#S' : ℝ) + 2 ≤ n + 1 := by
    have : #S' + 1 = #S := card_erase_add_one (min'_mem S ne)
    exact_mod_cast (by omega : #S' + 2 ≤ n + 1)
  have total : ∑ i, ((V i : ℝ) ^ 2 + (#S' + 2) * 65536) ≤ L + 1536 * (n + 1) * 65536 := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have key := bound (fun (m : Model) k => coarse (digits S' m k) ≤ T) (fun m k => score (digits S' m k))
    (fun m k k' => fine (digits S' m k') ≤ coarse (digits S' m k)) (fun _ _ _ => fine_le) (fun m k => hints S' V c m k)
    (cost S' V c) (c0 S' V c) (c1 S' V c) (fun k => single S' k T)
    (fun k => pair_sum k _ (fun k' h => pairs S' k k' T h) fun k' h => far S' k k' T h) fun k => hw S' V c k good total
  refine le_trans ?_ (key.trans_eq (by congr))
  have room : (0 : ℝ) ≤ 1 - 1536 / q := by norm_num [q]
  have m := mul_le_mul_of_nonneg_right mass room
  rw [Fintype.card_fin]
  push_cast
  linarith
theorem sum_eq (α β : ℝ) (x : Place → ℝ) : ∑ i, (α + β * x i) = 1536 * α + β * ∑ i, x i := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]; norm_num
/-- The bound by single hints. -/
theorem once (modelled : Modelled) (single : Single) (pairs : Pairs) (far : PairsFar) {T : ℕ} {M p p' α β : ℝ}
    (mass : M ≤ 8192 * cdf up 1536 T) (mix : bothMix T ≤ p) (both' : both T ≤ p') (b0 : 0 ≤ β) (weighted : Weighted T α β)
    (n : ℕ) (L : ℝ) : Hinted n L (M * (1 - 1536 / q) - 8192 * 1.456 * (8160 * p + 31 * p') -
      8192 * (1.0001 * (1536 * α + β * (L + 1536 * (n + 1) * 65536)) / 56)) := by
  refine general modelled single pairs far mass mix both'
    (fun S V c m k => (∑ i, ind (coarse (digits S m k) ≤ T ∧ hints S V c m k i)) / 56)
    (fun _ _ _ _ _ => div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by norm_num)) (fun S V c m k h many => ?_)
    fun S V c k good total => ?_
  · rw [singles _ h, le_div_iff₀ (by norm_num), one_mul]; exact_mod_cast many
  · rw [← expect_div, expect_sum_comm]
    refine div_le_div_of_nonneg_right ((sum_le_sum fun i _ => weighted S V c k i good).trans ?_) (by norm_num)
    rw [← mul_sum, sum_eq]
    have := mul_le_mul_of_nonneg_left total b0
    linarith

theorem joined : Joined := fun modelled single pairs far ⟨mass, mix, both', _, _⟩ weighted twice n L => by
  have b0 : 0 ≤ beta := by norm_num [beta]
  have b2 : 0 ≤ beta₂ := by norm_num [beta₂]
  have a0 : 0 ≤ alpha := by norm_num [alpha]
  constructor
  · refine (congrArg (Hinted n L) ?_).mp (once modelled single pairs far mass mix both' b0 weighted n L)
    rw [factor, lead]; ring
  · refine (congrArg (Hinted n L) ?_).mp (general modelled single pairs far mass mix both'
      (κ := 1.0002 * 60020 * (5 / 6 * (1536 * alpha + beta * (L + 1536 * (n + 1) * 65536)) ^ 2 +
        255 * (1536 * alpha₂ + beta₂ * (L + 1536 * (n + 1) * 65536))) / 3080)
      (fun S V c m k => (∑ i, ∑ j ∈ univ.erase i, ind (coarse (digits S m k) ≤ level ∧ hints S V c m k i ∧ hints S V c m k j)) / 3080)
      (fun _ _ _ _ _ => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (by norm_num))
      (fun S V c m k h many => ?_) fun S V c k good total => ?_)
    · rw [factorTwo, lead]; ring
    · rw [le_div_iff₀ (by norm_num), one_mul]; exact doubles _ h _ many
    · rw [← expect_div, expect_sum_comm]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      let x (i : Place) : ℝ := V i ^ 2 + (#S + 2) * 65536
      have step (i : Place) : 𝔼 m, ∑ j ∈ univ.erase i, ind (coarse (digits S m k) ≤ level ∧ hints S V c m k i ∧ hints S V c m k j) ≤
          1.0002 * 60020 * ∑ j ∈ univ.erase i, (if i.divNat = j.divNat then (alpha₂ + beta₂ * x i + (alpha₂ + beta₂ * x j)) / 2
            else (alpha + beta * x i) * (alpha + beta * x j)) := by
        rw [expect_sum_comm, mul_sum]
        refine sum_le_sum fun j hj => (twice S V c k i j (mem_erase.1 hj).1.symm good).trans_eq ?_
        dsimp only [x]
        split_ifs <;> ring_nf
      refine (sum_le_sum fun i _ => step i).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((pair_places (fun i => alpha + beta * x i) fun i => alpha₂ + beta₂ * x i).trans ?_)
        (by norm_num)
      rw [sum_eq, sum_eq]
      have x0 : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => by positivity
      have u := mul_le_mul_of_nonneg_left total b0
      have v := mul_le_mul_of_nonneg_left total b2
      have w : (1536 * alpha + beta * ∑ i, x i) ^ 2 ≤ (1536 * alpha + beta * (L + 1536 * (n + 1) * 65536)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith

/-- The factor at three sizes of the committee. -/
theorem factors : 0.036 ≤ factorTwo 8 3.8e11 ∧ 0.0257 ≤ factorTwo 32 4.51e11 ∧ 0.0112 ≤ factorTwo 64 5.46e11 := by
  norm_num [factorTwo, lead, alpha, beta, alpha₂, beta₂, q]
end Graupel.Luck.Hint.More
