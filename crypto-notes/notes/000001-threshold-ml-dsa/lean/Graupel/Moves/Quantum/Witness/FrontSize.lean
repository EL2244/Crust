import Graupel.Moves.Quantum.Witness.Size
import Graupel.Moves.Quantum.Witness.Spec
import Graupel.Moves.Witness.LimitSizes
/-! # With calls in superposition: the figure of the bound for few calls -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Real Finset Graupel.Proof.Two.Flood Graupel.Sizes Common
open Graupel.Adaptive.Sizes (error_le')
open Graupel.Reshare.Moves.Steady.Sizes (root under' shallow)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} {B : QuantumAdversary F S} {σ : Seeded kem}
  {q d h M u : ℕ} {n : L.Place → ℕ} {δ γ : ℝ}
set_option exponentiation.threshold 600

theorem slots_le : 0 ≤ slots n ∧ slots n ≤ 128 * (∑ r, n r : ℕ) := by
  have : ∑ s : Seat L with s.2.val < L.n s.1, n s.1 ≤ 128 * ∑ c, n c :=
    (sum_le_sum_of_subset (filter_subset ..)).trans_eq (by simp [Fintype.sum_prod_type, mul_sum])
  unfold slots
  exact ⟨by positivity, by exact_mod_cast this⟩
theorem finds_le {back} (hq : q ≤ 1) (hd : d ≤ 1) (hh : h ≤ 4) (few : ∑ r, n r ≤ 512) (adv : advSlots σ n back F S B ≤ 1 / 2 ^ 200) :
    finds F σ n back B q d h ≤ 1 / 2 ^ 198 := by
  have q' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have c : ((h + 2 ^ 10 * ∑ r, n r : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (by omega : h + 2 ^ 10 * ∑ r, n r ≤ 2 ^ 20)
  have f : ((∑ r, n r : ℕ) : ℝ) ≤ 512 := by exact_mod_cast few
  obtain ⟨s0, s1⟩ := slots_le (n := n)
  have s2 : slots n * (slots n - 1) ≤ 2 ^ 16 * 2 ^ 16 :=
    (mul_le_mul_of_nonneg_left (show slots n - 1 ≤ 2 ^ 16 by linarith) s0).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  unfold finds
  dsimp only
  generalize ((h + 2 ^ 10 * ∑ r, n r : ℕ) : ℝ) = k at c ⊢
  have η : 8 * (q + k) / 2 ^ 256 ≤ 1 / 2 ^ 232 := by linarith
  have η' : 8 * (q + k) / 2 ^ 256 * ((d : ℝ) + 1) ≤ 1 / 2 ^ 232 * 2 := mul_le_mul η (by linarith) (by positivity) (by positivity)
  rw [div_le_iff₀ (by linarith)]
  linarith
/-- The figure, where the rates of the KEM enter by three products. -/
theorem limit_le' {D table rel} (reads : Reads F B D table) (line : L.last ≤ 2 ^ 22) (hq : q ≤ 1) (hd : d ≤ 1) (hh : h ≤ 4) (hM : M ≤ 2 ^ 11)
    (few : ∑ r, n r ≤ 512) (hu : u ≤ 512) (r₁ : slots n * δ ≤ 1 / 2 ^ 158) (r₂ : (256 * (∑ r, n r : ℕ) : ℝ) ^ 2 * γ ≤ 1 / 2 ^ 200)
    (r₃ : slots n * (256 * (∑ r, n r : ℕ) : ℝ) * γ ≤ 1 / 2 ^ 200) (hash : advCollision F B.shadow ≤ 1 / 2 ^ 200)
    (adv : ∀ back, advSlots σ n back F S B ≤ 1 / 2 ^ 200) :
    limit F D table σ B rel (2 ^ (-130.91 : ℝ)) δ γ q d h M n u ≤ 2 ^ (-130.8 : ℝ) := by
  have q' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 4 := by exact_mod_cast hh
  have M' : (M : ℝ) ≤ 2 ^ 11 := by exact_mod_cast hM
  have u' : (u : ℝ) ≤ 512 := by exact_mod_cast hu
  have l' : (L.last : ℝ) ≤ 2 ^ 22 := by exact_mod_cast line
  have u0 : (0 : ℝ) ≤ u := by positivity
  have l0 : (0 : ℝ) ≤ L.last := by positivity
  have dq : (d : ℝ) * q ≤ 1 := mul_le_one₀ d' (by positivity) q'
  have m (i) : 0 ≤ meets L u i ∧ meets L u i ≤ 2 ^ 30 := by
    fin_cases i <;> simp only [meets] <;> constructor <;> simp <;> linarith
  have f (b) := finds_le hq hd hh few (adv b)
  have x₁ (i) : 4 * √(d * q * meets L u i / 2 ^ 256) ≤ 4 * (1 / 2 ^ 113) := by
    have := mul_le_mul dq (m i).2 (m i).1 zero_le_one
    exact mul_le_mul_of_nonneg_left (root (by positivity) (by linarith)) (by norm_num)
  have x₂ (b) : 2 * √(d * finds F σ n b B q d h) ≤ 2 * (1 / 2 ^ 99) := by
    have := (mul_le_mul_of_nonneg_left (f b) (Nat.cast_nonneg (α := ℝ) d)).trans (mul_le_mul_of_nonneg_right d' (by positivity))
    exact mul_le_mul_of_nonneg_left (root (by positivity) (by linarith)) (by norm_num)
  have X : beside F σ n u B q d h ≤ 1 / 2 ^ 96 := by
    refine (add_le_add (sum_le_sum fun i _ => x₁ i) (sum_le_sum fun b _ => x₂ b)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_bool]; norm_num
  have X0 : 0 ≤ beside F σ n u B q d h := by unfold beside; positivity
  have U : under F σ n u B δ γ q d h M ≤ 1 / 2 ^ 156 := by
    have a : ∑ i, meets L u i ≤ 2 ^ 32 := (sum_le_sum fun i _ => (m i).2).trans (by simp; norm_num)
    have b : ((h : ℝ) + 2 ^ 24 * (M + 1)) * ∑ i, meets L u i ≤ 2 ^ 36 * 2 ^ 32 :=
      mul_le_mul (by linarith) a (sum_nonneg fun i _ => (m i).1) (by positivity)
    have c := f true; have c' := f false
    unfold under
    simp only [Fintype.sum_bool]
    linarith
  have D₁ : 0 ≤ d * q + Adaptive.calls (q + h) M ∧ d * q + Adaptive.calls (q + h) M ≤ 1.004 * 2 ^ 104 := by
    unfold Adaptive.calls; push_cast; exact ⟨by positivity, by linarith⟩
  have e := error_le'
  have t := under' (ε := 2 ^ (-130.91 : ℝ)) (U := under F σ n u B δ γ q d h M) (y := 1.4803 / 2 ^ 66) D₁.1 (shallow D₁.2) X0 X (by norm_num)
    (by norm_num at e ⊢; linarith)
  have c := le_two (x := -130.8) (-131) 1 5 1.148 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [reads]
  simp only [bound, zero_add] at t ⊢
  refine (add_le_add hash t).trans (le_trans (by norm_num) c)
/-- The figure at the rates of the witness on sizes. -/
theorem limit_le {D table rel} (reads : Reads F B D table) (line : L.last ≤ 2 ^ 22) (hq : q ≤ 1) (hd : d ≤ 1) (hh : h ≤ 4) (hM : M ≤ 2 ^ 11)
    (few : ∑ r, n r ≤ 512) (hu : u ≤ 512) (δ₀ : δ ≤ 2 ^ (-174.8 : ℝ)) (γ₀ : γ ≤ 1 / 2 ^ 256) (hash : advCollision F B.shadow ≤ 1 / 2 ^ 200)
    (adv : ∀ back, advSlots σ n back F S B ≤ 1 / 2 ^ 200) :
    limit F D table σ B rel (2 ^ (-130.91 : ℝ)) δ γ q d h M n u ≤ 2 ^ (-130.8 : ℝ) := by
  have f : ((∑ r, n r : ℕ) : ℝ) ≤ 512 := by exact_mod_cast few
  obtain ⟨s0, s1⟩ := slots_le (n := n)
  have s : slots n ≤ 2 ^ 16 := by linarith
  have N : (256 * (∑ r, n r : ℕ) : ℝ) ≤ 2 ^ 17 := by linarith
  have N0 : (0 : ℝ) ≤ 256 * (∑ r, n r : ℕ) := by positivity
  have one {a b x y z : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (xy : x ≤ y) (y0 : 0 ≤ y) (l : b * y ≤ z) : a * x ≤ z :=
    (mul_le_mul_of_nonneg_left xy a0).trans ((mul_le_mul_of_nonneg_right ab y0).trans l)
  exact limit_le' reads line hq hd hh hM few hu (one s0 s (δ₀.trans Moves.Control.Paths.fails_le) (by positivity) (by norm_num))
    (one (by positivity) (pow_le_pow_left₀ N0 N 2) γ₀ (by positivity) (by norm_num))
    (one (by positivity) (mul_le_mul s N N0 (by positivity)) γ₀ (by positivity) (by norm_num)) hash adv
end Graupel.Reshare.Moves.Steady.Control
