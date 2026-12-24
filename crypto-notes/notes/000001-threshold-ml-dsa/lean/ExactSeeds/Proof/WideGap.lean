import ExactSeeds.Proof.WideRun
import ExactSeeds.Proof.WideToolsCore
import Gyre.Band.Proof.Stop
/-! # A test on views that show few places has nearly the same mean in both runs -/
set_option exponentiation.threshold 3000
noncomputable section
namespace ExactSeeds.Proof.Wide
open Classical Finset Common Common.Regularity Common.Regularity.Windows
open Gyre.Band (wave density norm_window prod_lift prod_lift_nonneg)
open scoped BigOperators
attribute [local irreducible] slots adj dir shownY shownW freqs viewAt

/-- A coefficient of the nonce as a map of its second coin. -/
def yAt (v : Base) (i : Fin (5 * 256)) (a : Fin 1047552) : Fq := ((-524287 + ((pick (v.1 i) a).val : ℤ) : ℤ) : Fq)
/-- A coefficient of `w` as a map of its mask. -/
def wAt (v : Base) (k : Fin (6 * 256)) (a : Fin 1024) : Fq := v.2 k + (a.val : Fq)
/-- The places that show. -/
def shown (D : Sets) (v : Base) (m : Masks) : Finset (Fin (5 * 256)) × Finset (Fin (6 * 256)) :=
  (shownY (viewAt D v m), shownW (viewAt D v m))
/-- What the frequencies `S` add to the mean of a test. -/
def gapOn (A : Mat) (S : Finset (Vec 6 Fq)) (D : Sets) (T : Finer → ℝ) : ℝ :=
  ‖𝔼 v : Base, 𝔼 m : Masks, wave A S (fun i => yAt v i (m.1 i)) (fun k => wAt v k (m.2 k)) * (T (viewAt D v m) : ℂ)‖

theorem yAt_hidden (D : Sets) (v : Base) (m : Masks) (i) (h : i ∉ (shown D v m).1) :
    ∃ c, ∀ a : Fin 1047552, yAt v i a = c + (a.val : Fq) :=
  ⟨-524287 + 512, fun a => by rw [yAt, pick, if_pos (far_of_hidden h)]; push_cast; ring⟩
theorem wAt_hidden (D : Sets) (v : Base) (m : Masks) (k) (_ : k ∉ (shown D v m).2) :
    ∃ c, ∀ a : Fin 1024, wAt v k a = c - -(a.val : Fq) := ⟨v.2 k, fun _ => (sub_neg_eq_add _ _).symm⟩
theorem shown_eq (D : Sets) (T : Finer → ℝ) (v : Base) (m m' : Masks) (_ : ∀ i ∈ (shown D v m).1, m.1 i = m'.1 i)
    (h : ∀ k ∈ (shown D v m).2, m.2 k = m'.2 k) :
    shown D v m' = shown D v m ∧ T (viewAt D v m') = T (viewAt D v m) := by
  unfold shown
  rw [viewAt_eq D v m m' h]
  exact ⟨rfl, rfl⟩

theorem norm_window_neg {W : ℕ} (hW : W ≤ q) (x : Fq) :
    ‖𝔼 a : Fin W, (ZMod.stdAddChar (x * -(a.val : Fq)) : ℂ)‖ = dir W x := by
  rw [← norm_window hW, ← RCLike.norm_conj, map_expect]
  simp only [mul_neg, AddChar.map_neg_eq_conj, RCLike.conj_conj]
theorem norm_coef (A : Mat) (s t f) :
    ‖Gyre.Band.Core.coef ZMod.stdAddChar (adj A) (fun _ (a : Fin 1047552) => (a.val : Fq))
      (fun a : Fin 1024 => -(a.val : Fq)) s t f‖ = (∏ k ∈ tᶜ, dir 1024 (f k)) * ∏ i ∈ sᶜ, dir 1047552 (adj A f i) := by
  rw [Gyre.Band.Core.coef, norm_mul, norm_prod, norm_prod]
  simp only [norm_window (show 1047552 ≤ q by norm_num [q]), norm_window_neg (show 1024 ≤ q by norm_num [q])]

theorem prod_compl_ite {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ sᶜ, g i = ∏ i, if i ∈ s then 1 else g i := by
  rw [← prod_mul_prod_compl s, prod_congr rfl fun i hi => if_pos hi, prod_const_one, one_mul]
  exact prod_congr rfl fun i hi => (if_neg (mem_compl.1 hi)).symm
theorem pow_card_ite {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (x : ℝ) :
    x ^ #s = ∏ i, if i ∈ s then x else 1 := by
  rw [prod_ite_mem, univ_inter, prod_const]
/-- Under a cap, a weight for each member costs less where few members are likely. -/
theorem inv_pow_le {τ l : ℝ} (τ0 : 0 < τ) (l0 : 0 < l) (h : τ * l ≤ 1) {j n : ℕ} (hj : j ≤ n) :
    (τ ^ j)⁻¹ ≤ (τ * l)⁻¹ ^ n * l ^ j := by
  have e : (τ ^ j)⁻¹ = (τ * l)⁻¹ ^ j * l ^ j := by rw [← mul_pow, mul_inv, inv_mul_cancel_right₀ l0.ne', inv_pow]
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ((one_le_inv₀ (by positivity)).2 h) hj) (by positivity)

section Parts
variable (mx : Mixes) (A : Mat) {D : Sets} (hD : Small D) {T : Finer → ℝ} (h1 : ∀ v, |T v| ≤ 1)
include mx hD h1

theorem gap_few (a b : ℕ) : gapOn A (freqs a b) D T ≤ part a b envY envW A := by
  have h := gap_moduli (ψ := ZMod.stdAddChar) (adj_dot A) (yAt_hidden D) (wAt_hidden D) (shown_eq D T) (freqs a b)
    fun v m => h1 _
  simp only [norm_coef] at h
  refine le_trans h (sum_le_sum fun f _ => ?_)
  have d {W : ℕ} (hW : W ≤ q) (x : Fq) : 0 ≤ dir W x ∧ dir W x ≤ 1 := ⟨Gyre.Band.dir_nonneg W x, Gyre.Band.dir_le_one hW x⟩
  have m := mx D hD (fun _ => 1) (fun i => dir 1047552 (adj A f i)) (fun _ => 1) (fun k => dir 1024 (f k))
    (fun _ => d (by norm_num [q]) _) fun _ => d (by norm_num [q]) _
  rw [← mid_run] at m
  simp only [mul_one] at m
  simp only [prod_compl_ite, shown]
  exact m

theorem cost_le (hk : ∀ v, T v ≠ 0 → Kept v) :
    (𝔼 v, 𝔼 m, T (viewAt D v m) ^ 2 / ((1 / 2 ^ 22 : ℝ) ^ #(shown D v m).1 * (1 / 2 ^ 10 : ℝ) ^ #(shown D v m).2)) *
      ((1 + 1 / 2 ^ 10) ^ (6 * 256) * (1 + 1 / 2 ^ 22) ^ (5 * 256)) ≤ 2 ^ 2786 := by
  have m := mx D hD (fun _ => 48) (fun _ => 1) (fun _ => 5) (fun _ => 1) (fun _ => by norm_num) fun _ => by norm_num
  rw [← mid_run] at m
  simp only [← pow_card_ite, prod_const, card_univ, Fintype.card_fin] at m
  have pt (v : Finer) : T v ^ 2 / ((1 / 2 ^ 22 : ℝ) ^ #(shownY v) * (1 / 2 ^ 10 : ℝ) ^ #(shownW v)) ≤
      ((1 / 2 ^ 22 * 48 : ℝ)⁻¹ ^ 56 * (1 / 2 ^ 10 * 5 : ℝ)⁻¹ ^ 200) * (5 ^ #(shownW v) * 48 ^ #(shownY v)) := by
    by_cases h : T v = 0
    · rw [h, sq, mul_zero, zero_div]; positivity
    · obtain ⟨a, b⟩ := hk v h
      have s : T v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h1 v)
      have u := inv_pow_le (τ := 1 / 2 ^ 22) (l := 48) (by positivity) (by norm_num) (by norm_num) a
      have w := inv_pow_le (τ := 1 / 2 ^ 10) (l := 5) (by positivity) (by norm_num) (by norm_num) b
      rw [div_eq_mul_inv, mul_inv, mul_comm (5 ^ _), mul_mul_mul_comm]
      exact (mul_le_of_le_one_left (by positivity) s).trans (mul_le_mul u w (by positivity) (by positivity))
  have all := expect_le_expect (s := univ) fun v _ => expect_le_expect (s := univ) fun m _ => pt (viewAt D v m)
  simp only [← mul_expect] at all
  refine (mul_le_mul_of_nonneg_right (all.trans (mul_le_mul_of_nonneg_left m (by positivity))) (by positivity)).trans ?_
  norm_num

theorem gap_many (hk : ∀ v, T v ≠ 0 → Kept v) (a b : ℕ) : gapOn A (freqs a b) D T ≤
    √(2 ^ 2786 * part a b (lift (1 / 2 ^ 22) (dir 1047552)) (lift (1 / 2 ^ 10) (dir 1024)) A) := by
  have h := gap_squares (ψ := ZMod.stdAddChar) (adj_dot A) (yAt_hidden D) (wAt_hidden D) (shown_eq D T) (freqs a b)
    (ZMod.isPrimitive_stdAddChar q) (fun r => (1 / 2 ^ 22 : ℝ) ^ #r.1 * (1 / 2 ^ 10 : ℝ) ^ #r.2) (fun _ => by positivity)
    fun g => flat_run fun z u m => g (fun i => yAt (z, 0) i (m.1 i)) u m
  refine le_trans h (Real.sqrt_le_sqrt ?_)
  have t1 : (0 : ℝ) < 1 / 2 ^ 22 := by positivity
  have t2 : (0 : ℝ) < 1 / 2 ^ 10 := by positivity
  simp only [norm_coef, mul_pow, ← prod_pow, mul_sum]
  rw [sum_comm, Windows.part, mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_sum, sum_pairs, prod_lift t1, prod_lift t2, mul_mul_mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cost_le mx hD h1 hk)
    (mul_nonneg (prod_lift_nonneg t2 _ _) (prod_lift_nonneg t1 _ _))
end Parts

attribute [local irreducible] wave
theorem gapOn_split (A : Mat) (D : Sets) (T : Finer → ℝ) {a c : ℕ} (b : ℕ) (h1 : a ≤ b + 1) (h2 : b ≤ c) :
    gapOn A (freqs a c) D T ≤ gapOn A (freqs a b) D T + gapOn A (freqs (b + 1) c) D T := by
  simp only [gapOn, Gyre.Band.wave_split A h1 h2, add_mul, expect_add_distrib]
  exact norm_add_le _ _

theorem expect_spike {α : Type} [Fintype α] [Nonempty α] (a : α) {c : ℝ} (hc : c = Fintype.card α) (F : α → ℝ)
    [∀ u, Decidable (a = u)] : 𝔼 u, (if a = u then c else 0) * F u = F a := by
  have : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [expect_eq_sum_div_card, card_univ, sum_eq_single a (fun b _ hb => by rw [if_neg hb.symm, zero_mul]) (by simp),
    if_pos rfl, hc, mul_div_cancel_left₀ _ this]
theorem expect_density_mul (A : Mat) (y : Vec 5 Fq) (F : Vec 6 Fq → ℝ) : 𝔼 w, density A y w * F w = F (A.app y) := by
  unfold density
  generalize A.app y = a
  exact expect_spike a (Gyre.Band.card_power (n := 6 * 256)) F
theorem expect_excess {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (d : α → β → ℝ) (F : α → β → γ → ℝ) (s : α → β)
    (h : ∀ a (g : β → ℝ), 𝔼 b, d a b * g b = g (s a)) :
    𝔼 a, 𝔼 b, 𝔼 c, (d a b - 1) * F a b c = (𝔼 a, 𝔼 c, F a (s a) c) - 𝔼 a, 𝔼 b, 𝔼 c, F a b c := by
  simp only [sub_mul, one_mul, expect_sub_distrib, ← mul_expect, h]

/-- Over all nonzero frequencies, the sum is the difference of the two means. -/
theorem gapOn_all (A : Mat) (D : Sets) (T : Finer → ℝ) :
    gapOn A (univ.erase 0) D T = |realMean A D T - midMean D T| := by
  have run := expect_run fun z w m => (density A (modq (value z)) w - 1) * T (finer D (value z, w) m)
  rw [expect_excess _ _ _ fun z => expect_density_mul A (modq (value z))] at run
  rw [realMean, midMean, ← run, gapOn, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_expect]
  refine congrArg _ (expect_congr rfl fun v _ => ?_)
  rw [Complex.ofReal_expect]
  refine expect_congr rfl fun m _ => ?_
  rw [Gyre.Band.wave_erase Gyre.Band.waveAll, Complex.ofReal_mul, viewAt]
  rfl

theorem gap_of (mx : Mixes) : Gap := by
  intro A D hD T h1 hk
  rw [← gapOn_all, Gyre.Band.freqs_all]
  exact (gapOn_split A D T 128 (by norm_num) (by norm_num)).trans
    (add_le_add (gap_few mx A hD h1 _ _) (gap_many mx A hD h1 hk _ _))
end ExactSeeds.Proof.Wide
