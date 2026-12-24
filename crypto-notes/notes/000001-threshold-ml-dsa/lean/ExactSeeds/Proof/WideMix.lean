import ExactSeeds.Proof.WidePlan
import ExactSeeds.Proof.WideToolsMix
/-! # How often places show in the middle run -/
set_option exponentiation.threshold 2000
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Mix
open scoped BigOperators

/-- The mask shows at the value `O`, for the set `S`. -/
def Shows (S : Finset ℤ) (O : ℤ) : Prop := ¬ (512 ≤ O - 1023 ∧ O ≤ G - 513) ∨ O ∈ S
theorem mem_shownW (D : Sets) (x : Vec 5 ℤ × Vec 6 Fq) (m : Gate) (k : Fin (6 * 256)) :
    k ∈ shownW (finer D x m) ↔ Shows (D (tops x.2) k) (kappa (x.2 k) + (m k).val) := by
  simp only [shownW, finer, mem_filter, mem_univ, true_and, Shows, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not]
theorem mem_shownY (D : Sets) (x : Vec 5 ℤ × Vec 6 Fq) (m : Gate) (i : Fin (5 * 256)) :
    i ∈ shownY (finer D x m) ↔ kindY (x.1 i) ≠ .far := by
  simp only [shownY, finer, mem_filter, mem_univ, true_and, ne_eq, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]

/-- For each mask, at most `2048 + #S` values of a cell make it show. -/
theorem card_shows (α : ZMod 16) (S : Finset ℤ) (m : Fin 1024) :
    #{w : Fq | top w = α ∧ Shows S (kappa w + m.val)} ≤ 2048 + #S := by
  have lt := m.isLt
  refine (card_le_card_of_injOn (fun w => kappa w + m.val)
    (t := Icc ((m.val : ℤ) - 1) 1534 ∪ Icc 523264 (523775 + (m.val : ℤ)) ∪ S) (fun w hw => ?_) fun w hw w' hw' e => ?_).trans
    ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans ?_) le_rfl))
  · have h := (mem_filter.1 (mem_coe.1 hw)).2.2
    have r := kappa_range w
    simp only [coe_union, coe_Icc, Set.mem_union, Set.mem_Icc, mem_coe]
    rcases h with h | h
    · left; simp only [G] at h; omega
    · exact .inr h
  · exact eq_of_top ((mem_filter.1 (mem_coe.1 hw)).2.1.trans (mem_filter.1 (mem_coe.1 hw')).2.1.symm) (add_right_cancel e)
  · rw [Int.card_Icc, Int.card_Icc]
    omega

theorem low_mix (α : ZMod 16) {S : Finset ℤ} (hS : #S ≤ 13299) {c d : ℝ} (hd : d ≤ c) :
    𝔼 w : Fq, (if top w = α then 𝔼 m : Fin 1024, (if Shows S (kappa w + m.val) then c else d) else 0) ≤
      (𝔼 w : Fq, if top w = α then (1 : ℝ) else 0) * ((1 - 15347 / 523776) * d + 15347 / 523776 * c) := by
  have e (w : Fq) : (if top w = α then 𝔼 m : Fin 1024, (if Shows S (kappa w + m.val) then c else d) else 0) =
      𝔼 m : Fin 1024, if top w = α then if Shows S (kappa w + m.val) then c else d else 0 := by
    split_ifs
    exacts [rfl, (Fintype.expect_const _).symm]
  rw [expect_congr rfl fun w _ => e w, expect_comm]
  refine expect_le univ_nonempty fun m _ => expect_cell_two _ _ hd ?_
  have a : (#{w : Fq | top w = α ∧ Shows S (kappa w + m.val)} : ℝ) ≤ 15347 := by
    exact_mod_cast (card_shows α S m).trans (by omega)
  have b : (523776 : ℝ) ≤ #{w : Fq | top w = α} := by exact_mod_cast card_cell α
  linarith

/-- At most 1,024 coins give a near value of the nonce. -/
theorem card_near : #{z : Fin 1048576 | kindY (-524287 + z.val) ≠ .far} ≤ 1024 := by
  refine (card_le_card_of_injOn Fin.val (t := range 512 ∪ Ico 1048064 1048576) (fun z hz => ?_)
    Fin.val_injective.injOn).trans ((card_union_le _ _).trans (by rw [card_range, Nat.card_Ico]))
  have h := (mem_filter.1 (mem_coe.1 hz)).2
  have lt := z.isLt
  rw [mem_coe, mem_union, mem_range, mem_Ico]
  by_contra n
  refine h ?_
  unfold kindY distY
  split_ifs <;> first | rfl | omega

theorem nonce_mix {a b : ℝ} (h : b ≤ a) :
    𝔼 z : Fin 1048576, (if kindY (-524287 + z.val) ≠ .far then a else b) ≤ (1 - 1 / 1024) * b + 1 / 1024 * a := by
  refine expect_two _ h ?_
  have : (#{z : Fin 1048576 | kindY (-524287 + z.val) ≠ .far} : ℝ) ≤ 1024 := by exact_mod_cast card_near
  rw [Fintype.card_fin]
  push_cast
  linarith

theorem expect_split {Z W M : Type} [Fintype Z] [Fintype W] [Fintype M] (F : W → M → ℝ) (H : Z → ℝ) :
    𝔼 z, 𝔼 w, 𝔼 m, F w m * H z = (𝔼 w, 𝔼 m, F w m) * 𝔼 z, H z := by
  simp only [← expect_mul, ← mul_expect]

attribute [local irreducible] finer shownW shownY Shows top kappa kindY
theorem mixes : Mixes := by
  intro D hD a b c d hab hcd
  have c0 (k) : 0 ≤ c k := (hcd k).1.trans (hcd k).2
  have a0 (i) : 0 ≤ a i := (hab i).1.trans (hab i).2
  have hw : (𝔼 w : Vec 6 Fq, 𝔼 m : Gate, ∏ k, if Shows (D (tops w) k) (kappa (w k) + (m k).val) then c k else d k) ≤
      ∏ k, ((1 - 15347 / 523776) * d k + 15347 / 523776 * c k) := by
    refine le_trans (le_of_eq (expect_congr rfl fun w _ => ?_)) (cells_prod_le top
      (fun t k x => 𝔼 m : Fin 1024, if Shows (D t k) (kappa x + m.val) then c k else d k) _
      (fun t k x => expect_nonneg fun m _ => ?_) fun t k => low_mix (t k) (hD t k) (hcd k).2)
    · exact expect_pi fun k (m : Fin 1024) => if Shows (D (tops w) k) (kappa (w k) + m.val) then c k else d k
    · split_ifs
      exacts [c0 k, (hcd k).1]
  have y0 (i) (z : Fin 1048576) : 0 ≤ if kindY (-524287 + z.val) ≠ .far then a i else b i := by
    split_ifs
    exacts [a0 i, (hab i).1]
  have hy : (𝔼 z : Coins, ∏ i, if kindY (value z i) ≠ .far then a i else b i) ≤
      ∏ i, ((1 - 1 / 1024) * b i + 1 / 1024 * a i) :=
    (expect_pi fun i (z : Fin 1048576) => if kindY (-524287 + z.val) ≠ .far then a i else b i).trans_le
      (prod_le_prod₀ (fun i _ => expect_nonneg fun z _ => y0 i z) fun i _ => nonce_mix (hab i).2)
  simp only [midMean, mem_shownW, mem_shownY]
  refine (expect_split _ _).trans_le (mul_le_mul hw hy (expect_nonneg fun z _ => prod_nonneg fun i _ => y0 i (z i))
    (prod_nonneg fun k _ => ?_))
  exact add_nonneg (mul_nonneg (by norm_num) (hcd k).1) (mul_nonneg (by norm_num) (c0 k))

theorem midMean_mono (D : Sets) {S T : Finer → ℝ} (h : ∀ v, S v ≤ T v) : midMean D S ≤ midMean D T :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _
theorem midMean_add (D : Sets) (S T : Finer → ℝ) : midMean D (fun v => S v + T v) = midMean D S + midMean D T := by
  simp only [midMean, expect_add_distrib]
theorem midMean_div (D : Sets) (S : Finer → ℝ) (c : ℝ) : midMean D (fun v => S v / c) = midMean D S / c := by
  simp only [midMean, expect_div]
theorem midMean_const (D : Sets) (c : ℝ) : midMean D (fun _ => c) = c := by
  simp only [midMean, Fintype.expect_const]

/-- The mean of a weight `l` for each mask that shows and `l'` for each near value of the nonce. -/
theorem mean_weights {D : Sets} (hD : Small D) {l l' : ℝ} (hl : 1 ≤ l) (hl' : 1 ≤ l') :
    midMean D (fun v => l ^ #(shownW v) * l' ^ #(shownY v)) ≤
      (1 - 15347 / 523776 + 15347 / 523776 * l) ^ 1536 * (1 - 1 / 1024 + 1 / 1024 * l') ^ 1280 := by
  have h := mixes D hD (fun _ => l') (fun _ => 1) (fun _ => l) (fun _ => 1) (fun _ => ⟨zero_le_one, hl'⟩)
    fun _ => ⟨zero_le_one, hl⟩
  simp only [prod_weight, prod_const, card_univ, Fintype.card_fin, mul_one] at h
  exact h

theorem tail : Tail := by
  intro D hD
  have pt (v : Finer) : (if Kept v then (0 : ℝ) else 1) ≤
      5 ^ #(shownW v) * 1 ^ #(shownY v) / 5 ^ 201 + 1 ^ #(shownW v) * 48 ^ #(shownY v) / 48 ^ 57 := by
    have a := ite_le_pow (l := 5) (by norm_num) 200 #(shownW v)
    have b := ite_le_pow (l := 48) (by norm_num) 56 #(shownY v)
    rw [one_pow, one_pow, mul_one, one_mul]
    refine le_trans ?_ (add_le_add a b)
    unfold Kept
    split_ifs <;> first | omega | norm_num
  refine (midMean_mono D pt).trans ?_
  rw [midMean_add, midMean_div, midMean_div]
  refine (add_le_add (div_le_div_of_nonneg_right (mean_weights hD (by norm_num) le_rfl) (by positivity))
    (div_le_div_of_nonneg_right (mean_weights hD le_rfl (by norm_num)) (by positivity))).trans ?_
  norm_num
end ExactSeeds.Proof.Wide
