import Common.Regularity.Proof.Plan
import Common.Regularity.Proof.Mean

/-! # The mean of the bound from bounds for each set of slots, and the sum over an ideal with many large coefficients

If each nonzero element of an ideal has b coefficients of size r or more, then each such coefficient gives up a factor
δ when the envelope is raised to a constant c from the size r on. -/

noncomputable section
namespace Common.Regularity.Fine
open Classical Finset _root_.Common.Regularity.Ring _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal slots

theorem group_le {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hY : Shape psiY) (hW : Shape psiW) (B0 : B 0 = 0)
    (hB : ∀ J : Finset (Fin 256), J.Nonempty → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J)
    (J : Finset (Fin 256)) (U : Finset (Vec 6 Fq)) (hU : ∀ v ∈ U, v ≠ 0 ∧ slots v = J) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤ B #J := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [sum_eq_zero fun v hv => absurd ((hU v hv).2 ▸ slots_nonempty (hU v hv).1) Finset.not_nonempty_empty,
      card_empty, B0]
  · rw [sum_congr rfl fun v hv => by rw [(hU v hv).2], ← sum_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (sum_slots_le hW J U hU)
      (pow_nonneg (div_nonneg (total_nonneg hY J) (by positivity)) 5)).trans (hB J hJ)

theorem sum_le_groups {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hY : Shape psiY) (hW : Shape psiW) (B0 : B 0 = 0)
    (hB : ∀ J : Finset (Fin 256), J.Nonempty → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J)
    (U : Finset (Vec 6 Fq)) (hU : ∀ v ∈ U, v ≠ 0) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤
      ∑ J ∈ (univ : Finset (Fin 256)).powerset, B #J := by
  rw [← sum_fiberwise_of_maps_to (g := slots) fun v _ => mem_powerset.2 (subset_univ (slots v))]
  exact sum_le_sum fun J _ => group_le hY hW B0 hB J _ fun v hv => ⟨hU v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩

theorem mean_le {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hY : Shape psiY) (hW : Shape psiW) (B0 : B 0 = 0)
    (hB : ∀ J : Finset (Fin 256), J.Nonempty → (total psiY J / q ^ #J) ^ 5 * (total psiW J ^ 6 - 1) ≤ B #J) :
    𝔼 A, bound psiY psiW A ≤ 256 * B 1 + ∑ s ∈ Icc 2 256, Nat.choose 256 s * B s := by
  simp only [bound]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_adj]
  refine (sum_le_groups hY hW B0 hB _ fun _ => ne_of_mem_erase).trans_eq ?_
  rw [sum_by_size (n := 255) (Fintype.card_fin 256), B0, zero_add]
  norm_num

/-- The envelope raised to the constant c from the size r on. -/
def raised (psi : Fq → ℝ) (r : ℕ) (c : ℝ) (x : Fq) : ℝ := if r ≤ x.valMinAbs.natAbs then c else psi x

theorem shape_raised {psi : Fq → ℝ} (hs : Shape psi) {r : ℕ} (hr : 0 < r) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    Shape (raised psi r c) := by
  refine ⟨by rw [raised, if_neg (by simpa using hr.ne'), hs.1], fun x => ?_⟩
  unfold raised
  split_ifs
  exacts [⟨c0, c1⟩, hs.2 x]

theorem power_raised {psi : Fq → ℝ} (hs : Shape psi) (r : ℕ) {c : ℝ} (c0 : 0 ≤ c) (m : ℕ) :
    power (raised psi r c) m ≤ power psi m + q * c ^ m := by
  have e : (q : ℝ) * c ^ m = ∑ _x : Fq, c ^ m := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [e, power, power, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold raised
  split_ifs
  · exact le_add_of_nonneg_left (pow_nonneg (hs.2 x).1 m)
  · exact le_add_of_nonneg_right (pow_nonneg c0 m)

theorem prod_le_raised {ι : Type} [Fintype ι] {f g : ι → ℝ} {δ : ℝ} {b : ℕ} (p : ι → Prop) [DecidablePred p]
    (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (f0 : ∀ i, 0 ≤ f i) (g0 : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ (if p i then δ else 1) * g i)
    (hb : b ≤ #{i | p i}) : ∏ i, f i ≤ δ ^ b * ∏ i, g i := by
  refine (prod_le_prod₀ (fun i _ => f0 i) fun i _ => h i).trans ?_
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one δ0 δ1 hb) (prod_nonneg fun i _ => g0 i)

theorem sum_le_one_add {X : Type} (S : Finset X) {o : X} {f g : X → ℝ} {k : ℝ} (k0 : 0 ≤ k) (fo : f o = 1)
    (g0 : ∀ x, 0 ≤ g x) (h : ∀ x ∈ S, x ≠ o → f x ≤ k * g x) (ho : o ∈ S) : ∑ x ∈ S, f x ≤ 1 + k * ∑ x ∈ S, g x := by
  rw [← add_sum_erase S f ho, fo, mul_sum]
  refine add_le_add le_rfl ((sum_le_sum fun x hx => h x (mem_of_mem_erase hx) (ne_of_mem_erase hx)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun x _ _ => mul_nonneg k0 (g0 x)

theorem total_le_large {psi : Fq → ℝ} (hs : Shape psi) {s r b m : ℕ} (large : Large s r b) (hr : 0 < r) {c δ : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ δ * c)
    (hm : 0 < m) (hms : m * s ≤ 256) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ 1 + δ ^ b * (power psi m + q * c ^ m) ^ s := by
  have hc := shape_raised hs hr c0 c1
  have h1 : total psi J ≤ 1 + δ ^ b * total (raised psi r c) J := by
    refine sum_le_one_add (ideal J) (pow_nonneg δ0 b) (prod_eq_one fun _ _ => hs.1)
      (fun x => prod_nonneg fun e _ => (hc.2 _).1) (fun x hx h0 => ?_) (Slots.zero_mem J)
    refine prod_le_raised (fun e => r ≤ (x e).valMinAbs.natAbs) δ0 δ1 (fun e => (hs.2 _).1) (fun e => (hc.2 _).1)
      (fun e => ?_) (large J hJ x hx h0)
    unfold raised
    split_ifs with h
    · exact hδ _ h
    · rw [one_mul]
  have h2 := blocks _ J m hc hm (hJ ▸ hms)
  rw [hJ] at h2
  refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h2.trans ?_) (pow_nonneg δ0 b)))
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => pow_nonneg (hc.2 x).1 m) (power_raised hs r c0 m) s

end Common.Regularity.Fine
