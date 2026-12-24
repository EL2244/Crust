import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: the places of rounded values are nearly uniform

Each place modulo 1,024 is the rounding of 8,184 or 8,185 values modulo q. A mean over independent values therefore
differs from the mean over uniform places by a factor that is a power of the ratio for one value. -/
noncomputable section
namespace Graupel.Luck.Hint.Pairs
open Classical Finset Function Common
open scoped BigOperators

/-! ## Means over products -/
section Product
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]
theorem sum_fibres (g : ι → α → β) (F : (ι → β) → ℝ) :
    ∑ v : ι → α, F (fun i => g i (v i)) = ∑ d : ι → β, (∏ i, (#{a | g i a = d i} : ℝ)) * F d := by
  rw [← sum_fiberwise univ fun v : ι → α => fun i => g i (v i)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_congr rfl (g := fun _ => F d) fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul,
    ← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 3
  ext v
  simp [funext_iff]
variable [Nonempty α] [Nonempty β]
theorem mean_scale (x : ℝ) (F : (ι → β) → ℝ) : (∑ d : ι → β, x ^ Fintype.card ι * F d) / Fintype.card (ι → α) =
    (x * Fintype.card β / Fintype.card α) ^ Fintype.card ι * 𝔼 d, F d := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, ← mul_sum, Fintype.card_fun, Fintype.card_fun, div_pow, mul_pow]
  push_cast
  field_simp
/-- Fibres of at most x values give a bound from above. -/
theorem mean_le (g : ι → α → β) {F : (ι → β) → ℝ} (hF : ∀ d, 0 ≤ F d) {x : ℝ} (h : ∀ i b, (#{a | g i a = b} : ℝ) ≤ x) :
    𝔼 v : ι → α, F (fun i => g i (v i)) ≤ (x * Fintype.card β / Fintype.card α) ^ Fintype.card ι * 𝔼 d, F d := by
  rw [Fintype.expect_eq_sum_div_card, sum_fibres, ← mean_scale]
  refine div_le_div_of_nonneg_right (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (hF d)) (Nat.cast_nonneg _)
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h i (d i)).trans_eq ?_
  rw [prod_const, card_univ]
/-- Fibres of at least x values give a bound from below. -/
theorem le_mean (g : ι → α → β) {F : (ι → β) → ℝ} (hF : ∀ d, 0 ≤ F d) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i b, x ≤ (#{a | g i a = b} : ℝ)) :
    (x * Fintype.card β / Fintype.card α) ^ Fintype.card ι * 𝔼 d, F d ≤ 𝔼 v : ι → α, F (fun i => g i (v i)) := by
  rw [Fintype.expect_eq_sum_div_card (fun v : ι → α => F fun i => g i (v i)), sum_fibres, ← mean_scale]
  refine div_le_div_of_nonneg_right (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (hF d)) (Nat.cast_nonneg _)
  refine le_of_eq_of_le ?_ (prod_le_prod₀ (fun _ _ => hx) fun i _ => h i (d i))
  rw [prod_const, card_univ]
end Product
theorem mean_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) : 𝔼 x, f x = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_mono {p r : Prop} (h : p → r) : ind p ≤ ind r := by
  unfold ind; split_ifs with a b <;> first | exact absurd (h a) b | norm_num

/-! ## One value -/
/-- The rounding of n to 14 bits, and the same modulo 1,024. -/
def digit (n : ℕ) : ℕ := (2 ^ 15 * n + q) / (2 * q)
def near (x : Fq) : ZMod 1024 := digit x.val
/-- The least value whose rounding is d or more. -/
def start (d : ℕ) : ℕ := min 8380417 ((16760834 * d - 8380417 + 32767) / 32768)
theorem le_digit {n : ℕ} (hn : n < 8380417) (d : ℕ) : d ≤ digit n ↔ start d ≤ n := by
  rw [digit, Nat.le_div_iff_mul_le (by decide), start, min_le_iff, Nat.div_le_iff_le_mul_add_pred (by decide)]
  simp only [q]
  omega
theorem card_near (p : ZMod 1024) :
    #{x | near x = p} = ∑ b ∈ range 17, (start (p.val + 1024 * b + 1) - start (p.val + 1024 * b)) := by
  have hp := ZMod.val_lt p
  have e : #{x | near x = p} = #{n ∈ range 8380417 | digit n % 1024 = p.val} := by
    refine card_bij (fun x _ => x.val) (fun x hx => ?_) (fun x _ y _ h => ZMod.val_injective _ h) fun n hn => ?_
    · exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt x), by rw [← (mem_filter.1 hx).2, near, ZMod.val_natCast]⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hn
      have hv : (n : Fq).val = n := ZMod.val_cast_of_lt (mem_range.1 h1)
      refine ⟨(n : Fq), mem_filter.2 ⟨mem_univ _, ZMod.val_injective _ ?_⟩, hv⟩
      rw [near, ZMod.val_natCast, hv, h2]
  rw [e, card_eq_sum_card_fiberwise (f := fun n => digit n / 1024) (t := range 17) fun n hn => ?_]
  · refine sum_congr rfl fun b _ => ?_
    rw [← Nat.card_Ico]
    refine congrArg _ (Finset.ext fun n => ?_)
    have top : start (p.val + 1024 * b + 1) ≤ 8380417 := min_le_left ..
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases hn : n < 8380417
    · rw [← le_digit hn, ← not_le (a := start _), ← le_digit hn]
      omega
    · omega
  · have := mem_range.1 (mem_filter.1 (mem_coe.1 hn)).1
    simp only [coe_range, Set.mem_Iio, digit, q]
    omega
theorem counts : ∀ p < 1024, 8184 ≤ ∑ b ∈ range 17, (start (p + 1024 * b + 1) - start (p + 1024 * b)) ∧
    ∑ b ∈ range 17, (start (p + 1024 * b + 1) - start (p + 1024 * b)) ≤ 8185 := by decide +kernel
theorem near_neg (x : Fq) : near (-x) = -near x := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [neg_zero, near, ZMod.val_zero, show digit 0 = 0 by decide, Nat.cast_zero, neg_zero]
  · have hx := ZMod.val_lt x
    have h0 : x.val ≠ 0 := fun e => h ((ZMod.val_eq_zero x).1 e)
    have e : digit (q - x.val) + digit x.val = 16384 := by simp only [digit, q] at *; omega
    rw [eq_neg_iff_add_eq_zero, near, near, ZMod.neg_val, if_neg h, ← Nat.cast_add, e]
    decide
/-- The place in a bucket, read from the digit modulo 1,024. -/
def spot : ZMod 1024 ≃ Fin 1024 := Equiv.addRight (512 : ZMod 1024)
theorem spot_val (z : ZMod 1024) : (spot z).val = (z + 512).val := rfl
def reduce : ZMod (2 ^ 14) →+* ZMod 1024 := ZMod.castHom (by norm_num) (ZMod 1024)
theorem place_eq (x : ZMod (2 ^ 14)) : place x = spot (reduce x) := by
  refine Fin.ext ?_
  rw [spot_val, show reduce x + 512 = reduce (x + 512) by rw [map_add, map_ofNat], reduce, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.val_natCast]
  rfl
theorem reduce_round (w : Point) (i : Place) : reduce (round14 w i) = near (w i) := map_natCast reduce _
theorem card_spot (o : ZMod 1024) (b : Fin 1024) :
    (8184 : ℝ) ≤ #{x | spot (near x + o) = b} ∧ (#{x | spot (near x + o) = b} : ℝ) ≤ 8185 := by
  have e : #{x | spot (near x + o) = b} = #{x | near x = spot.symm b - o} :=
    congrArg _ (filter_congr fun x _ => by rw [eq_sub_iff_add_eq, Equiv.eq_symm_apply])
  rw [e, card_near]
  exact_mod_cast counts _ (ZMod.val_lt _)
end Graupel.Luck.Hint.Pairs
