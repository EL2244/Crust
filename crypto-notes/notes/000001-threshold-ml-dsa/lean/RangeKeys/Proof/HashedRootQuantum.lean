import RangeKeys.Proof.HashedRoot
import RangeKeys.Proof.HashedMore
/-! # The figures under a root, against quantum adversaries -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.HashedRoot
open Common Common.Hop NilasRoot ShortLived RangeKeys.Lists RangeKeys.Hashed

theorem root_step {a c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hy : 0 ≤ y) (l : y ≤ x) :
    2 * √(2 * a * c) + y ≤ 2 * √(2 * (a + x) * (c + x)) := by
  have s := Real.sqrt_nonneg (2 * a * c)
  have e := Real.sq_sqrt (show 0 ≤ 2 * a * c by positivity)
  have m : √(2 * a * c) ≤ a + c := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg a, sq_nonneg c]⟩
  have : √(2 * a * c) + y / 2 ≤ √(2 * (a + x) * (c + x)) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_le_mul_of_nonneg_left m hy, mul_le_mul_of_nonneg_right l (add_nonneg ha hc),
      mul_le_mul l l hy (hy.trans l), mul_nonneg (hy.trans l) (add_nonneg ha hc), mul_self_nonneg x]
  linarith
/-- The calls of a layer may be counted as classical calls of the adversary. -/
theorem quantum_more {I Q α : Type} {R : Q → Type} {o : Q → Bool} {A : I → Prog Q R α} {k d h a : ℕ}
    (hv : ((Rules.quantum k d h).under (max · 1) a).Bounds o A) : ((Rules.quantum k d (h + a)).under (max · 1) 0).Bounds o A := by
  have le (j n : ℕ) : ((n + j * a : ℕ) : ℝ) + (max j 1 : ℕ) * h ≤ (n + j * 0 : ℕ) + (max j 1 : ℕ) * ((h + a : ℕ) : ℝ) := by
    have : j * a ≤ max j 1 * a := Nat.mul_le_mul_right _ (le_max_left ..)
    exact_mod_cast (show n + j * a + max j 1 * h ≤ n + j * 0 + max j 1 * (h + a) by rw [Nat.mul_add]; omega)
  refine ⟨bounds_mono hv.1 (fun j _ => j) (fun _ n => n) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun j n μ hμ => ?_) fun j n M hM => ?_,
    fun j n m μ hμ => (hv.2 j n m μ hμ).mono le_rfl le_rfl le_rfl le_rfl ?_⟩
  · have l := le j n
    simp only [Rules.under, Rules.quantum, Gains.under, Gains.quantum]
    refine ⟨le_rfl, by gcongr, by gcongr, ?_, fun m => ⟨by gcongr, by gcongr⟩⟩
    have i0 : (0 : ℝ) ≤ max (2 * ((max j 1 : ℕ) : ℝ) - 1) 0 := le_max_right ..
    generalize max (2 * ((max j 1 : ℕ) : ℝ) - 1) 0 = i at i0
    have y : ((j * a : ℕ) : ℝ) ≤ (max j 1 : ℕ) * a := by exact_mod_cast Nat.mul_le_mul_right _ (le_max_left ..)
    have r := root_step (a := i * d + (max j 1 : ℕ) * h) (c := i * k + (max j 1 : ℕ) * h) (by positivity) (by positivity)
      (Nat.cast_nonneg _) y
    have e1 : i * d + (max j 1 : ℕ) * ((h + a : ℕ) : ℝ) = i * d + (max j 1 : ℕ) * h + (max j 1 : ℕ) * a := by push_cast; ring
    have e2 : i * k + (max j 1 : ℕ) * ((h + a : ℕ) : ℝ) = i * k + (max j 1 : ℕ) * h + (max j 1 : ℕ) * a := by push_cast; ring
    rw [e1, e2]
    simp only [Nat.cast_add, mul_zero, Nat.cast_zero, add_zero]
    gcongr ?_ ^ 2 * (?_ * μ) <;> linarith
  · have l := le j n
    simp only [Rules.under, Rules.quantum, Gains.under, Gains.quantum]
    gcongr
  · have l := le j n
    simp only [Rules.under, Rules.quantum]
    gcongr
theorem atRowsQuantum (H : Hops) (rc : RankCounts) (T : Tight.Together) (C : Tight.ManyCounts) (M : Many.BoundRules)
    (hR : Hashed.Reduces) (hQ : Hashed.Unforgeable) (hU : UnderRoot) : AtRowsQuantum := by
  intro G B X c E w Z₀ root holds hB hX hE nd own row hrow most J 𝒜 k d h n m w₀ t hw caps A hA hd ht A' s
  obtain ⟨-, -, g⟩ := hU G B X E w Z₀ root holds hB hE nd
  obtain ⟨mis, main, rest⟩ := g A
  obtain ⟨asks, -, bounds⟩ := rest n m w₀ hw hA
  have top : misled A ≤ J.rootTerm A + Hashed.chance A' := (mis own).trans main
  have v := quantum_more (bounds _ ((rulesMeet _ _ _ _ _).2 𝒜 k d h caps))
  have e : k + (h + (w₀ + G.D * w + 1) * (n + 2)) + B.more w n m = s := congrArg (· + _) (Nat.add_assoc ..).symm
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have := quantum_weighed H rc hR hQ G B X c E w hB hX row hrow most A' k d _ n m t v asks (e ▸ hs) hd ht
    linarith
  · have := tightQuantum_weighed H T C M hR G B X c E w hB hX row hrow most A' k d _ n m t v asks (e ▸ hs) hd ht
    linarith
end RangeKeys.HashedRoot
