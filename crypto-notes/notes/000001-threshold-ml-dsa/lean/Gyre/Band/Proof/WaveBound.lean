import Gyre.Band.Proof.Wave
import Common.Regularity.Proof.Mean
/-! # The bounds for attempts that open their band and for attempts that stop -/
set_option exponentiation.threshold 3000
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open scoped BigOperators
attribute [local irreducible] slots adj dir spread

theorem filter_all {X : Type} (U : Finset X) (n : X → ℕ) {c : ℕ} (h : ∀ x ∈ U, 1 ≤ n x ∧ n x ≤ c) :
    U = {x ∈ U | 1 ≤ n x ∧ n x ≤ c} := (filter_true_of_mem h).symm

theorem sum_split {X : Type} (U : Finset X) (n : X → ℕ) (g : X → ℂ) {a b c : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    ∑ x ∈ {x ∈ U | a ≤ n x ∧ n x ≤ c}, g x =
      ∑ x ∈ {x ∈ U | a ≤ n x ∧ n x ≤ b}, g x + ∑ x ∈ {x ∈ U | b + 1 ≤ n x ∧ n x ≤ c}, g x := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split_ifs <;> first | omega | simp

theorem exists_cap (I K : Type) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)
    (n : ℕ) : ∃ P : Finset (Finset I × Finset K), (∀ s t, #s + #t ≤ n → (s, t) ∈ P) ∧
      ∀ (a : K → ℝ) (b : I → ℝ), (∀ k, 0 ≤ a k) → (∀ i, 0 ≤ b i) →
        ∑ p ∈ P, (∏ k ∈ p.2ᶜ, a k) * ∏ i ∈ p.1ᶜ, b i ≤ τ⁻¹ ^ n * ((∏ k, (a k + τ)) * ∏ i, (b i + τ)) :=
  ⟨_, fun _ _ h => mem_filter.2 ⟨mem_univ _, h⟩, fun _ _ ha hb => Core.capped ha hb h0 h1 n⟩

theorem exists_cap_one (I K : Type) [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] {τ : ℝ} (h0 : 0 < τ)
    (h1 : τ ≤ 1) (n : ℕ) : ∃ P : Finset (Finset I × Finset K), (∀ t, #t ≤ n → (∅, t) ∈ P) ∧
      ∀ (a : K → ℝ) (b : I → ℝ), (∀ k, 0 ≤ a k) → (∀ i, 0 ≤ b i) →
        ∑ p ∈ P, (∏ k ∈ p.2ᶜ, a k) * ∏ i ∈ p.1ᶜ, b i ≤ τ⁻¹ ^ n * (∏ k, (a k + τ)) * ∏ i, b i := by
  refine ⟨({p | #p ≤ n} : Finset (Finset K)).map ⟨(∅, ·), fun _ _ h => (Prod.mk.inj h).2⟩,
    fun t h => mem_map.2 ⟨t, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩, fun a b ha hb => ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Core.capped_one ha h0 h1 n) (prod_nonneg fun i _ => hb i))
  rw [sum_map, sum_mul]
  exact sum_congr rfl fun p _ => congrArg (_ * ∏ i ∈ ·, b i) compl_empty

theorem slots_range {v : Vec 6 Fq} (hv : v ≠ 0) : 1 ≤ #(slots v) ∧ #(slots v) ≤ 256 :=
  ⟨(Slots.slots_nonempty hv).card_pos, (card_le_univ _).trans_eq (Fintype.card_fin 256)⟩

theorem freqs_all : univ.erase 0 = freqs 1 256 := by
  unfold freqs
  generalize hU : (univ : Finset (Vec 6 Fq)) = U
  exact filter_all (U.erase 0) (fun v => #(slots v)) fun _ hv => slots_range (ne_of_mem_erase hv)

theorem wave_split (A : Mat) {a b c : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ c) (y w) :
    wave A (freqs a c) y w = wave A (freqs a b) y w + wave A (freqs (b + 1) c) y w := by
  unfold wave freqs
  generalize (univ : Finset (Vec 6 Fq)).erase 0 = U
  exact sum_split U (fun v => #(slots v)) _ h1 h2

attribute [local irreducible] freqs wave
variable {Z V : Type} [Fintype Z] [Fintype V] [Nonempty Z] [Nonempty V] (r : Run Z V) (A : Mat) {D : Z → V → Masks → ℝ}

omit [Nonempty Z] [Nonempty V] in
theorem gap_split {a c : ℕ} (b : ℕ) (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    r.gap A (freqs a c) D ≤ r.gap A (freqs a b) D + r.gap A (freqs (b + 1) c) D := by
  simp only [Run.gap, wave_split A h1 h2, add_mul, expect_add_distrib]
  exact norm_add_le _ _

theorem gap_few (hD : r.Reads D) (hm : r.Mixes) (a b : ℕ) :
    r.gap A (freqs a b) D ≤ part a b (mix chiZ (dir 32768)) (mix chiR (dir 8192)) A :=
  (moduli Z V r A _ D hD).trans (sum_le_sum fun f _ => hm f _)

theorem prod_lift {n : ℕ} {τ : ℝ} (h0 : 0 < τ) (g : Fq → ℝ) (x : Fin n → Fq) :
    ∏ k, (g (x k) ^ 2 + τ) = (1 + τ) ^ n * ∏ k, lift τ g (x k) := by
  simp only [lift, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [mul_div_cancel₀ _ (by positivity)]

theorem prod_lift_nonneg {n : ℕ} {τ : ℝ} (h0 : 0 < τ) (g : Fq → ℝ) (x : Fin n → Fq) : 0 ≤ ∏ k, lift τ g (x k) :=
  prod_nonneg fun _ _ => by unfold lift; positivity

theorem gap_open (hD : r.Reads D) (hη : ∀ z i a, r.η z i a = -(a.val : Fq))
    (hc : ∀ z v m, D z v m ≠ 0 → #(r.I z v) + #(r.J z v) ≤ 120) (a b : ℕ) {τ C : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)
    (hC : τ⁻¹ ^ 120 * ((1 + τ) ^ (6 * 256) * (1 + τ) ^ (5 * 256)) ≤ C) :
    r.gap A (freqs a b) D ≤ √(C * part a b (lift τ (dir 32768)) (lift τ (dir 8192)) A) := by
  obtain ⟨P, hP, hs⟩ := exists_cap (Fin (5 * 256)) (Fin (6 * 256)) h0 h1 120
  refine (squares Z V r A _ D P hD fun z v m h => hP _ _ (hc z v m h)).trans
    (Real.sqrt_le_sqrt (expect_le univ_nonempty fun z _ => ?_))
  have e (i) : r.η z i = fun a => -(a.val : Fq) := funext (hη z i)
  simp only [e, spread_neg]
  rw [sum_comm, Windows.part, mul_sum]
  refine sum_le_sum fun f _ => (hs _ _ (fun _ => sq_nonneg _) fun _ => sq_nonneg _).trans ?_
  rw [prod_lift h0, prod_lift h0, mul_mul_mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (mul_nonneg (prod_lift_nonneg h0 _ _) (prod_lift_nonneg h0 _ _))

theorem gap_stop {G : Fq → ℝ} (hD : r.Reads D) (hI : ∀ z v, r.I z v = ∅)
    (hG : ∀ x : Vec 5 Fq, (𝔼 z, ∏ i, spread (r.η z i) (x i) ^ 2) ≤ ∏ i, G (x i))
    (hc : ∀ z v m, D z v m ≠ 0 → #(r.J z v) ≤ 145) (a b : ℕ) {τ C : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)
    (hC : τ⁻¹ ^ 145 * (1 + τ) ^ (6 * 256) ≤ C) :
    r.gap A (freqs a b) D ≤ √(C * part a b G (lift τ (dir 8192)) A) := by
  obtain ⟨P, hP, hs⟩ := exists_cap_one (Fin (5 * 256)) (Fin (6 * 256)) h0 h1 145
  refine (squares Z V r A _ D P hD fun z v m h => hI z v ▸ hP _ (hc z v m h)).trans (Real.sqrt_le_sqrt ?_)
  have C0 : 0 ≤ C := le_trans (by positivity) hC
  refine (expect_le_expect fun z _ => sum_comm.trans_le (sum_le_sum fun f _ =>
    hs _ _ (fun _ => sq_nonneg _) fun _ => sq_nonneg _)).trans ?_
  rw [expect_sum_comm, Windows.part, mul_sum]
  refine sum_le_sum fun f _ => ?_
  have e0 : 0 ≤ 𝔼 z, ∏ i, spread (r.η z i) (adj A f i) ^ 2 := expect_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  have l0 := prod_lift_nonneg h0 (dir 8192) f
  rw [← mul_expect, prod_lift h0, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC l0) (hG _) e0 (mul_nonneg C0 l0)

theorem openBound : OpenBound := by
  intro Z V _ _ _ _ r A D hD hm hη hc
  rw [freqs_all]
  exact (gap_split r A 85 (by norm_num) (by norm_num)).trans (add_le_add (gap_few r A hD hm _ _)
    ((gap_split r A 128 (by norm_num) (by norm_num)).trans (add_le_add
      (gap_open r A hD hη hc _ _ (by positivity) (by norm_num) (by norm_num))
      (gap_open r A hD hη hc _ _ (by positivity) (by norm_num) (by norm_num)))))

theorem stopBound : StopBound := by
  intro Z V _ _ _ _ r A D G hD hm hI hG hc
  rw [freqs_all, stopGap, add_assoc]
  exact (gap_split r A 85 (by norm_num) (by norm_num)).trans (add_le_add (gap_few r A hD hm _ _)
    ((gap_split r A 128 (by norm_num) (by norm_num)).trans (add_le_add
      (gap_stop r A hD hI hG hc _ _ (by positivity) (by norm_num) (by norm_num))
      ((gap_split r A 160 (by norm_num) (by norm_num)).trans (add_le_add
        (gap_stop r A hD hI hG hc _ _ (by positivity) (by norm_num) (by norm_num))
        (gap_stop r A hD hI hG hc _ _ (by positivity) (by norm_num) (by norm_num)))))))
end Gyre.Band
