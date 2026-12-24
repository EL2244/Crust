import EarnedProperties.Statement.Ledger
import RimeCapped.Proof.Counts.Holds
/-! # The trace of the charges, and the algebra of Proposition 5 (b) of proofs/rime-earned.md -/
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common RimeCapped Row

namespace Leak
variable {n : ℕ}
/-- The first unit vector. -/
def unit (n : ℕ) : Vec (n + 1) ℝ := Pi.single (finProdFinEquiv (0, 0)) 1
theorem energy_unit : energy (unit n) = 1 := by
  rw [energy, sum_eq_single (finProdFinEquiv (0, 0))] <;> simp +contextual [unit]
theorem scale_unit (c : Challenge) (k : Fin 256) : scale c (unit n) (finProdFinEquiv (0, k)) = c k := by
  simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
  rw [sum_eq_single 0] <;> simp +contextual [unit]
theorem le_energy (c : Challenge) : ∑ k, (c k : ℝ) ^ 2 ≤ energy (scale c (unit n)) := by
  rw [energy_pairs]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => ∑ k, scale c (unit n) (finProdFinEquiv (j, k)) ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0))
  simp only [scale_unit]
theorem count_le {α : Type} {l : List α} {f : α → ℝ} {x : ℝ} {Q : ℕ} (h : ∀ y ∈ l, x ≤ f y) (x0 : 0 ≤ x) (hQ : Q ≤ l.length) :
    Q * x ≤ (l.map f).sum := by
  have := List.card_nsmul_le_sum (l.map f) x fun z hz => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact h y hy
  rw [List.length_map, nsmul_eq_mul] at this
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) x0).trans this
/-- The algebra for one part. -/
theorem slight {υ σ pool V τ : ℝ} {g Q : ℕ} (h : Q * υ ^ 2 * τ / V ≤ pool) (V0 : 0 < V) (τ0 : 0 < τ) (g1 : 1 ≤ g) (Q1 : 1 ≤ Q) (σ0 : 0 < σ) :
    Slight υ σ pool V g Q τ := by
  have g0 : (0 : ℝ) < g := by exact_mod_cast g1
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast Q1
  have p0 : 0 ≤ pool := le_trans (by positivity) h
  unfold Slight
  intro hat r
  set s := σ ^ 2 with hs
  have s0 : 0 < s := by positivity
  set A := 1 / s + g * pool with hA
  have A0 : 0 < A := by positivity
  have e : r = V * A / (g * Q * τ) := by
    show V / (g * Q * τ * (1 / σ ^ 2 + g * pool)⁻¹) = _
    rw [← hs, ← hA]; field_simp
  have r0 : 0 < r := by rw [e]; positivity
  have k : υ ^ 2 * A ≤ r * (A - 1 / s) := by
    rw [e, show A - 1 / s = g * pool by rw [hA]; ring]
    rw [div_le_iff₀ V0] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc υ ^ 2 * A * (g * Q * τ) = g * A * (Q * υ ^ 2 * τ) := by ring
      _ ≤ g * A * (pool * V) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have k' : r ≤ (r - υ ^ 2) * (A * s) := by
    have := mul_le_mul_of_nonneg_right k s0.le
    have z : r * (A - 1 / s) * s = r * (A * s) - r := by field_simp
    rw [z] at this; linarith
  have lt : υ ^ 2 < r := by
    by_contra c
    have : (r - υ ^ 2) * (A * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  refine ⟨lt, ?_⟩
  show (1 - r) * (1 / σ ^ 2 + g * pool)⁻¹ ≤ _
  rw [← hs, ← hA, ← div_eq_mul_inv, div_le_iff₀ A0]
  set X := A * s
  have d : 0 < r - υ ^ 2 := by linarith
  have id1 : (1 - υ) ^ 2 * r - (1 - r) * (r - υ ^ 2) = (υ - r) ^ 2 := by ring
  have w : (1 - r) * (r - υ ^ 2) ≤ (1 - υ) ^ 2 * X * (r - υ ^ 2) := by
    have := mul_le_mul_of_nonneg_left k' (sq_nonneg (1 - υ))
    nlinarith [sq_nonneg (υ - r)]
  have := le_of_mul_le_mul_right w d
  calc 1 - r ≤ (1 - υ) ^ 2 * X := this
    _ = _ := by simp only [X]; ring
end Leak
open Leak

theorem charges : Charges := by
  intro ρ L b Q τ V1 V2 H hQ hc h1 h2 τ0
  have v1 := L.1; have vB := L.2.1; have vA := vB.trans_le L.2.2.1
  constructor
  · have := H.1 (unit 4)
    rw [energy_unit, mul_one, mul_one] at this
    refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg (by positivity) L.reserve1_nonneg)).trans this)
    rw [mul_assoc, mul_div_assoc]
    refine count_le (fun y hy => ?_) (div_nonneg (by positivity) (v1.le.trans h1)) hQ
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) (energy_nonneg _)) (mul_le_mul_of_nonneg_left ((hc y hy).trans (le_energy _)) (sq_nonneg _)) v1 h1
  · have := H.2 (unit 5)
    rw [energy_unit, mul_one, mul_one] at this
    refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg (by positivity) L.reserve2_nonneg)).trans this)
    rw [mul_assoc, mul_div_assoc]
    refine count_le (fun y hy => ?_) (div_nonneg (by positivity) (vA.le.trans h2)) hQ
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (div_le_div_of_nonneg_right ((hc y hy).trans (le_energy (n := 5) _)) (vA.le.trans h2)).trans ?_
    rw [energy, sum_div]
    refine sum_le_sum fun p _ => div_le_div_of_nonneg_left (sq_nonneg _) (vB.trans_le (L.le_var _ p)) ?_
    refine le_trans ?_ h2
    unfold var; split_ifs; exacts [L.2.2.1, le_rfl]
theorem notWorth : NotWorth := by
  intro ρ L b g Q τ V1 V2 σ1 σ2 H hQ hc h1 h2 τ0 g1 Q1 s1 s2
  obtain ⟨a, a'⟩ := charges ρ L b Q τ V1 V2 H hQ hc h1 h2 τ0.le
  exact ⟨slight a (L.1.trans_le h1) τ0 g1 Q1 s1, slight a' ((L.2.1.trans_le L.2.2.1).trans_le h2) τ0 g1 Q1 s2⟩
theorem atLength : AtLength := by
  intro x hx υ σ pool Q hQ hw h
  have q : (16518484548 : ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨h1, h2⟩ := h
  simp only [Nat.cast_one, one_mul] at h1 h2
  have k : x.1 ^ 2 / (Q * 48 * kept σ pool) ≤ 1.1e-4 ∧ 0 ≤ kept σ pool := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only at hw ⊢ <;> refine ⟨?_, le_trans (by norm_num) hw⟩ <;>
      rw [div_le_iff₀ (mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) hw))] <;>
      nlinarith [mul_le_mul q hw (by norm_num) (by linarith)]
  exact ⟨h1.trans_le k.1, (mul_le_mul_of_nonneg_right (by linarith [k.1]) k.2).trans h2⟩
end EarnedProperties
