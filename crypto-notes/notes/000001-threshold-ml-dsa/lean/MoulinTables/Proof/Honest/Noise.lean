import MoulinTables.Proof.Honest.Tails
import MoulinTables.Statement.Rate

/-! # The sum of all noises is the nonce on its grid plus a value with small tails -/
noncomputable section
namespace MoulinTables.Rate
open Common Common.KeyOnly Common.Gauss Function Classical Real
open Finset hiding image
open MoulinCores (Chal bits ripple slight ripple_pow_le one_le_ripple)
open scoped ENNReal
variable {α : Type} {N : ℕ}

/-- Values that sum to `k` modulo `2^n` do so over the integers, up to a multiple. -/
theorem vals_sum {n : ℕ} (S : Finset (Fin N)) (a : Fin N → ZMod (2 ^ n)) (k : ℤ) (h : ∑ j ∈ S, a j = k) :
    ∃ M : ℤ, ∑ j ∈ S, (q * (a j).val / 2 ^ n : ℝ) = q * k / 2 ^ n + q * M := by
  have : (((∑ j ∈ S, ((a j).val : ℤ)) - k : ℤ) : ZMod (2 ^ n)) = 0 := by push_cast; simp [h]
  obtain ⟨M, hM⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  refine ⟨M, ?_⟩
  have e : (∑ j ∈ S, ((a j).val : ℝ)) = k + 2 ^ n * M := by
    have := congrArg (Int.cast : ℤ → ℝ) hM
    push_cast at this; linarith
  rw [← sum_div, ← mul_sum, e]; field_simp
theorem part_sub {σ : ℝ} (hσ : 3 ≤ σ) (D : Finset (Fin N)) (u : Fin N → ℝ) (μ : Fin N → PMF α) (g : α → ℤ)
    (h : ∀ j φ, mean (μ j) (fun y => φ (g y)) = mean (if j ∈ D then gauss σ (u j) else pure 0) φ) :
    Sub (each N μ) (fun y => (∑ j, g (y j) : ℤ) - ∑ j ∈ D, u j) (#D * σ ^ 2) (ripple ^ #D) := fun θ => by
  have e (y : Fin N → α) : ENNReal.ofReal (exp (θ * ((∑ j, g (y j) : ℤ) - ∑ j ∈ D, u j))) =
      ∏ j, .ofReal (exp (θ * (g (y j) - if j ∈ D then u j else 0))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum, sum_sub_distrib, sum_ite_mem, univ_inter, Int.cast_sum]
  simp only [e]
  rw [mean_each_prod μ fun j y => .ofReal (exp (θ * (g y - if j ∈ D then u j else 0)))]
  refine (prod_le_prod' (g := fun j => if j ∈ D then ripple * .ofReal (exp (θ ^ 2 * σ ^ 2 / 2)) else 1) fun j _ => ?_).trans_eq ?_
  · rw [h j fun z => .ofReal (exp (θ * (z - if j ∈ D then u j else 0)))]
    split_ifs
    · refine (mgf_le_centre (a := 3) (by norm_num) hσ _ _).trans_eq ?_
      have := delta_nonneg 3; have := delta_lt_one (a := 3) (by norm_num)
      rw [ripple, ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    · simp
  · rw [prod_ite_mem, univ_inter, prod_const, mul_pow, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    congr 3; ring
/-- The noises of both sides at one place, around the sum of the centres. -/
theorem both_sub {σ : ℝ} (hσ : 3 ≤ σ) (hN : N ≤ 256) (S C : Finset (Fin N)) (u : Fin N → ℝ) (μ μ' : Fin N → PMF α) (g : α → ℤ)
    (h : ∀ j φ, mean (μ j) (fun y => φ (g y)) = mean (if j ∈ S ∩ C then gauss σ (u j) else pure 0) φ)
    (h' : ∀ j φ, mean (μ' j) (fun y => φ (g y)) = mean (if j ∈ S \ C then gauss σ (u j) else pure 0) φ) (θ : ℝ) :
    mean (each N μ) (fun y => mean (each N μ') fun y' => .ofReal (exp (θ * ((∑ j, g (y' j) + ∑ j, g (y j) : ℤ) - ∑ j ∈ S, u j)))) ≤
      slight * .ofReal (exp (θ ^ 2 * (#S * σ ^ 2) / 2)) := by
  have := (part_sub hσ _ u μ g h).bind (fun _ => part_sub hσ _ u μ' g h') θ
  rw [← pow_add, ← add_mul, ← Nat.cast_add, card_inter_add_card_sdiff] at this
  refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_left (ripple_pow_le ((card_le_univ S).trans (by simp; omega))) _))
  simp only [← sum_inter_add_sum_sdiff S C u, Int.cast_add]
  exact mean_congr _ fun _ _ => mean_congr _ fun _ _ => by congr 3; ring

variable {p : Profile} (C : Finset p.Party) (s : Split p)
/-- The noises of the honest parties, and the sum of all noises. -/
def honest (x : Pair) : PMF (p.Party → Pair) := each p.N fun j => if j ∈ C then pure 0 else s.noise 0 x j
def whole (x : Pair) : PMF Pair := (followers C s).bind fun h => (honest C s x).map fun y => ∑ j, y j + h
theorem mean_whole (x : Pair) (φ : Pair → ℝ≥0∞) : mean (whole C s x) φ =
    mean (each p.N fun j => if j ∈ C then s.noise 0 0 j else pure 0) fun h => mean (honest C s x) fun y => φ (∑ j, y j + ∑ j, h j) := by
  simp only [whole, followers, mean_bind, mean_map, mean_map']
theorem mean_first (f g) (i) (φ : ℤ → ℝ≥0∞) : mean (indep₂ f g) (fun y => φ (y.1 i)) = mean (f i) φ := by
  simp only [mean_indep₂, mean_const]; exact mean_each_coord f i φ
theorem mean_second (f g) (i) (φ : ℤ → ℝ≥0∞) : mean (indep₂ f g) (fun y => φ (y.2 i)) = mean (g i) φ := by
  simp only [mean_indep₂, mean_each_coord g i φ, mean_const]
theorem dev_ge (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 := by
  have n (S : Finset p.Party) : (#S : ℝ) ≤ 256 := by exact_mod_cast (card_le_univ S).trans ((Fintype.card_fin _).trans_le ok.sizes.1)
  have a := n (p.wide 0 0); have b := n (p.narrow 0 0)
  rw [(ok.panels 0).1 0] at a; rw [(ok.panels 0).2 0] at b
  have a' : ((p.T₁ - p.f : ℕ) : ℝ) ≤ 256 := (Nat.cast_le.2 (Nat.sub_le ..)).trans a
  have b' : ((p.T₂ - p.f : ℕ) : ℝ) ≤ 256 := (Nat.cast_le.2 (Nat.sub_le ..)).trans b
  obtain ⟨h1, h2, h3, h4⟩ := ok.widths
  have s1 : 0 ≤ Row.three.smooth₁ := by unfold Row.smooth₁; positivity
  have s2 : 0 ≤ Row.three.smooth₂ := by unfold Row.smooth₂; positivity
  exact ⟨by by_contra c; nlinarith [mul_le_mul_of_nonneg_right a' (sq_nonneg p.dev.1)], by by_contra c; nlinarith [mul_le_mul_of_nonneg_right b' (sq_nonneg p.dev.2)]⟩

variable {C s} (ok : p.Ok) (sums : s.Sums C 0) (sh : s.Shared C)
include ok sums sh
theorem whole_wide (x : Pair) (i) : ∃ M : ℤ,
    Sub (whole C s x) (fun Y => Y.1 i - q * M - Row.three.step₁ * x.1 i) (p.T₁ * p.dev.1 ^ 2) slight := by
  let a (j : p.Party) : Short := s.unit₁ j i * Row.three.k₁ * x.1 i + s.base₁ j i
  have unit : ∑ j ∈ p.wide 0 i, s.unit₁ j i = 1 := by
    rw [← sum_inter_add_sum_sdiff _ C, sums.1, sum_eq_zero fun j hj => by rw [(sh.1 j (mem_inter.1 hj).2).1]; rfl, zero_add]
  obtain ⟨M, hM⟩ := vals_sum (p.wide 0 i) a (Row.three.k₁ * x.1 i) (by
    simp only [a, sum_add_distrib, ← sum_mul, unit, sh.2.1]; push_cast; ring)
  refine ⟨M, fun θ => ?_⟩
  have := both_sub (dev_ge ok).1 ok.sizes.1 (p.wide 0 i) C (fun j => q * (a j).val / 2 ^ 17) (fun j => if j ∈ C then s.noise 0 0 j else pure 0)
    (fun j => if j ∈ C then pure 0 else s.noise 0 x j) (·.1 i) (fun j φ => ?_) (fun j φ => ?_) θ
  · rw [hM, (ok.panels 0).1] at this
    rw [mean_whole]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_congr _ fun _ _ => ?_)) this
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Row.step₁, Row.n]
    congr 3; push_cast; ring
  · by_cases c : j ∈ C
    · simp only [c, if_true, Split.noise, mean_first, mem_inter, and_true, a, (sh.1 j c).1, sh.2.2.2.1, Pi.zero_apply, zero_mul, add_zero]
    · simp [c]
  · by_cases c : j ∈ C
    · simp [c]
    · simp only [c, if_false, Split.noise, mean_first, mem_sdiff, not_false_eq_true, and_true, a, sh.2.2.2.1, Pi.zero_apply, add_zero]
theorem whole_narrow (x : Pair) (i) : ∃ M : ℤ,
    Sub (whole C s x) (fun Y => Y.2 i - q * M - Row.three.step₂ * x.2 i) (p.T₂ * p.dev.2 ^ 2) slight := by
  let a (j : p.Party) : ZMod (2 ^ 16) := s.unit₂ j i * Row.three.k₂ * x.2 i + s.base₂ j i
  have unit : ∑ j ∈ p.narrow 0 i, s.unit₂ j i = 1 := by
    rw [← sum_inter_add_sum_sdiff _ C, sums.2, sum_eq_zero fun j hj => by rw [(sh.1 j (mem_inter.1 hj).2).2]; rfl, zero_add]
  obtain ⟨M, hM⟩ := vals_sum (p.narrow 0 i) a (Row.three.k₂ * x.2 i) (by
    simp only [a, sum_add_distrib, ← sum_mul, unit, sh.2.2.1]; push_cast; ring)
  refine ⟨M, fun θ => ?_⟩
  have := both_sub (dev_ge ok).2 ok.sizes.1 (p.narrow 0 i) C (fun j => q * (a j).val / 2 ^ 16) (fun j => if j ∈ C then s.noise 0 0 j else pure 0)
    (fun j => if j ∈ C then pure 0 else s.noise 0 x j) (·.2 i) (fun j φ => ?_) (fun j φ => ?_) θ
  · rw [hM, (ok.panels 0).2] at this
    rw [mean_whole]
    refine le_trans (le_of_eq (mean_congr _ fun _ _ => mean_congr _ fun _ _ => ?_)) this
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Row.step₂, Row.n]
    congr 3; push_cast; ring
  · by_cases c : j ∈ C
    · simp only [c, if_true, Split.noise, mean_second, mem_inter, and_true, a, (sh.1 j c).2, sh.2.2.2.2, Pi.zero_apply, zero_mul, add_zero]
    · simp [c]
  · by_cases c : j ∈ C
    · simp [c]
    · simp only [c, if_false, Split.noise, mean_second, mem_sdiff, not_false_eq_true, and_true, a, sh.2.2.2.2, Pi.zero_apply, add_zero]

end MoulinTables.Rate
