import Refine.NilasRoot.Proof.Game.Rules
set_option exponentiation.threshold 1100
/-! # The bound under a root at the rows, for quantum adversaries

The step to the composition and the reduction to Nilas's game each make calls of their own. The rules of a quantum adversary
after both are at most the rules of one with these calls added to its classical ones. -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas.Code Real

section
variable (q d h m₁ m₂ : ℕ)
theorem twice_hideX : (((Rules.quantum q d h).under id m₁).under (max · 1) m₂).hideX 1 =
    (Rules.quantum q d (h + m₁ + m₂)).hideX 1 := by
  funext n μ; simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum, id]; norm_num; try simp
theorem twice_hideE : (((Rules.quantum q d h).under id m₁).under (max · 1) m₂).hideE 1 =
    (Rules.quantum q d (h + m₁ + m₂)).hideE 1 := by
  funext n μ; simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum, id, max_self]; push_cast; ring
theorem twice_factor : (((Rules.quantum q d h).under id m₁).under (max · 1) m₂).factor 1 =
    (Rules.quantum q d (h + m₁ + m₂)).factor 1 := by
  funext n M; simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum, id, max_self]; push_cast; ring
theorem twice_set (m : ℕ) : ((((Rules.quantum q d h).under id m₁).under (max · 1) m₂).under (fun k => max k 2) m).set 1 =
    ((Rules.quantum q d (h + m₁ + m₂)).under (fun k => max k 2) m).set 1 := by
  funext a b μ
  simp only [Rules.under, Rules.quantum, id]
  norm_num
  ring_nf
theorem sqrt_gap {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) : 2 * √(2 * A * B) + x ≤ 2 * √(2 * (A + x) * (B + x)) := by
  have s0 := Real.sqrt_nonneg (2 * A * B)
  have s1 := Real.sq_sqrt (show 0 ≤ 2 * A * B by positivity)
  have s2 := Real.sq_sqrt (show 0 ≤ 2 * (A + x) * (B + x) by positivity)
  have t0 := Real.sqrt_nonneg (2 * (A + x) * (B + x))
  have le : √(2 * A * B) ≤ A + B := by nlinarith [sq_nonneg (A - B)]
  nlinarith [sq_nonneg (2 * √(2 * (A + x) * (B + x)) - (2 * √(2 * A * B) + x))]
theorem twice_collide (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : (((Rules.quantum q d h).under id m₁).under (max · 1) m₂).collide 1 n μ ≤
    (Rules.quantum q d (h + m₁ + m₂)).collide 1 n μ := by
  simp only [Rules.under, Gains.under, Rules.quantum, Gains.quantum, id]
  norm_num
  have g := sqrt_gap (A := d + h) (B := q + h) (x := (m₁ + m₂ : ℝ)) (by positivity) (by positivity) (by positivity)
  have e1 : ((d : ℝ) + h + (m₁ + m₂)) = d + ((h : ℝ) + m₁ + m₂) := by ring
  have e2 : ((q : ℝ) + h + (m₁ + m₂)) = q + ((h : ℝ) + m₁ + m₂) := by ring
  rw [e1, e2] at g
  have c : (q : ℝ) + h + ((n : ℝ) + m₂ + m₁) = q + ((h : ℝ) + m₁ + m₂) + n := by ring
  rw [c]
  have p : 0 ≤ ((q : ℝ) + ((h : ℝ) + m₁ + m₂) + n) * μ := by positivity
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) p
  linarith
end
theorem rulesSide_twice {P : Nilas.Params} {I : SigScheme Bytes fun _ => Out} [Inhabited I.Sig] {W : ShortLived.Widths} {eS μ : ℝ}
    {n qS U w qI : ℕ} {B : Nilas.Adversary P I} (q d h m₁ m₂ : ℕ) :
    Nilas.rulesSide P I W eS μ n qS U w qI B (((Rules.quantum q d h).under id m₁).under (max · 1) m₂) ≤
      Nilas.rulesSide P I W eS μ n qS U w qI B (Rules.quantum q d (h + m₁ + m₂)) := by
  unfold Nilas.rulesSide
  dsimp only
  rw [twice_hideX, twice_hideE, twice_factor, twice_set]
  have := twice_collide q d h m₁ m₂ (Nilas.own P n qS w qI) (μ := 1 / 2 ^ 512) (by positivity)
  linarith

theorem secureAtRowsQuantum_of (hs : SecureRules) : SecureAtRowsQuantum := by
  intro Y Z₀ _ root F C W n N U w w₀ qI A q d h N' ok nd hA caps hI hV hw J D test B hN hd hU hN'
  have v := (Hop.rulesMeet _ _ _ _ Move.isOracle).2 A q d h caps
  obtain ⟨-, c⟩ := hs Y Z₀ root F C W n N U w w₀ qI A.shadow (Rules.quantum q d h) ok nd hA v hI hV hw
  refine c.trans (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
  have r := rulesSide_twice (P := Y.P) (I := Y.I) (W := Y.row.widths) (eS := 1 / 2 ^ 77) (μ := 16 / 2 ^ 1000) (n := n) (qS := N)
    (U := U) (w := w) (qI := qI) (B := B) q d h (test * (N + 2)) ((w₀ + test) * (N + 2))
  have b := quantum_le ok n U B (q := q) (d := d) (h := h + test * (N + 2) + (w₀ + test) * (N + 2)) (qS := N) (m := w) (qI := qI)
    (by omega) hd hU hN'
  show J.rootTerm D + Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n N U w qI B
    (((Rules.quantum q d h).under id (test * (N + 2))).under (max · 1) ((w₀ + test) * (N + 2))) ≤ _
  linarith
end Refine.NilasRoot.Code
