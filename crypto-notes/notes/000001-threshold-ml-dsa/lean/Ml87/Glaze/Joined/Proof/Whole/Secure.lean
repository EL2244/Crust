import Ml87.Glaze.Joined.Statement.Secure
import Ml87.Glaze.Joined.Proof.Whole.Over
-- A copy of `Glaze.Joined.Proof.Whole.Secure` at the constants of ML-DSA-87.
/-! # Theorem A on the engine, from its parts -/
noncomputable section
set_option exponentiation.threshold 2100
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real

attribute [local irreducible] solver in
theorem secure_of (hB : ToBoard) (hO : Ordered) (hE : ToSession) (hW : Boarded) : Secure := by
  intro Γ oneKey d r n C U j A sp sub c cap n' B
  have few := few_of sp.lines.1 sub
  obtain ⟨a₁, c₁⟩ := hB Γ _ oneKey d n C A sp.lines sp.dealer sp.rotation rfl (hO Γ C r) few c
  obtain ⟨a₂, c₂⟩ := hE Γ realTest C r n.unnamed.extracted (lowered n C A) sp.lines few
  have c₃ : n.unnamed.extracted.delayed.realized.calls ≤ n.total := by
    simp only [Numbers.delayed, Numbers.extracted, Numbers.unnamed, Numbers.realized, Numbers.calls, Numbers.total]; omega
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₂ c₁) (c₃.trans cap)
  simp only [B, n']
  refine ⟨?_, fun o k => Law.calls_mono (c₄ o k) (by rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
  have same {S : Session Γ} (n n' : Numbers) (A : Adversary (scheme₂ Γ realTest S) (Forgery (types Γ))) (e : n.Qa = n'.Qa) (e' : n.Qs = n'.Qs) :
      advantage₂ n C A = advantage₂ n' C A := by unfold advantage₂; rw [e, e']
  have mono {x y : ℝ} (h : x ≤ y) : total n.unnamed.extracted (lowered n C A) x ≤ total n.unnamed.extracted (lowered n C A) y :=
    add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by unfold Moulin.Engine.factor; positivity)) _
  exact a₁.trans ((add_comm ..).trans_le (add_le_add_right (((same n n.unnamed.extracted _ rfl rfl).trans_le a₂).trans
    (mono ((same _ n.unnamed.extracted.delayed _ rfl rfl).trans_le a₃))) _))
theorem one_le_factor (r : ℕ) : 1 ≤ Moulin.Engine.factor r := by unfold Moulin.Engine.factor; exact one_le_exp (by positivity)
theorem closed_of (h : Secure) (hT : TrialFigures) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured) (hH : Heavy.Specifies) : Closed := by
  intro ρ row L ok cut more Γ oneKey d r R Qa Qs q qM C U j A n rate sub c qa qs cap n'
  have sp := specified hL hN hF hH row ok cut more q qM rate qa qs
  have a := (h Γ oneKey d r n C U j A sp sub c cap).1
  have p := in_print hT sp cap (hardness U (solver n'.delayed C U j (reduce (lowered n C A))))
  have n₀ : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have p₀ : 0 ≤ proofLoss n.unnamed Γ.ρ.N := by unfold proofLoss argumentLoss; generalize argumentCalls _ _ _ = k; positivity
  have sum {w s m p t e f k b i : ℝ} (h₁ : w ≤ s + m + p + (t + e + f * (k + b))) (h₂ : m + p + b ≤ i) (h₃ : 1 ≤ f) (h₄ : 0 ≤ m) (h₅ : 0 ≤ p) :
      w ≤ s + (t + e + f * (k + 0) - e) + e + f * i := by nlinarith
  exact sum a p (one_le_factor r) n₀ p₀
theorem inNumbers_of (h : Closed) (hS : Small) : InNumbers := by
  intro ρ row L ok cut more Γ oneKey d r R Qa Qs q qM C U j A n rate sub c qa qs cap n' hd hr
  have := h ρ row L ok cut more oneKey d r R Qa Qs q qM C U j A rate sub c qa qs (cap.trans (by norm_num))
  have one : 1 ≤ n.R := Joins.one_le_rate rate
  have k := at_caps (n := n) (hardness U (solver n'.delayed C U j (reduce (lowered n C A)))) one ((by decide +kernel : ∀ ρ ∈ keys, ρ.N ≤ 25) _ row) hd cap qa rfl
  obtain ⟨f, e⟩ := hS r hr 0 (by norm_num)
  have f₁ := one_le_factor r
  have e' : Moulin.Engine.soundnessError r ≤ 1 / 2 ^ 66 := by
    simp only [Nat.cast_zero, zero_div, zero_add] at e
    exact (le_add_of_nonneg_right (by positivity)).trans e
  have p₃ : (1.0003 : ℝ) * 2 ^ (0.528 : ℝ) ≤ 2 ^ (0.529 : ℝ) := by
    rw [show (0.529 : ℝ) = 0.001 + 0.528 by norm_num, rpow_add two_pos]
    gcongr
    have := rpow_le_rpow_of_exponent_le one_le_two (show (1 / 2048 : ℝ) ≤ 0.001 by norm_num)
    exact (Joins.le_root (x := 1 / 2048) (y := 1.0003) 2048 1 (by norm_num) (by norm_num) (by norm_num)).trans this
  have sum {w s o e f i a g c c' R m : ℝ} (h₁ : w ≤ s + o + e + f * i) (h₂ : s ≤ a + g) (h₃ : i ≤ 0.708 / 2 ^ 64 + c * R * m) (h₄ : e ≤ 1 / 2 ^ 66)
      (h₅ : 1 ≤ f) (h₆ : f ≤ 1.0003) (h₇ : 1.0003 * c ≤ c') (c0 : 0 ≤ c) (R0 : 0 ≤ R) (m0 : 0 ≤ m) : w ≤ 1 / 2 ^ 64 + a + g + o + c' * R * m := by
    have Rm := mul_nonneg R0 m0
    have t := (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans h₅)).trans (mul_le_mul_of_nonneg_right h₆ (by positivity))
    have u := mul_le_mul_of_nonneg_right h₇ Rm
    have : (1 / 2 ^ 66 + 1.0003 * (0.708 / 2 ^ 64) : ℝ) ≤ 1 / 2 ^ 64 := by norm_num
    nlinarith
  exact sum this k.1 k.2 e' f₁ f p₃ (rpow_nonneg zero_le_two _) (zero_le_one.trans one) (le_max_of_le_left (by positivity))

end Glaze.Game.Joined.OnEngine
