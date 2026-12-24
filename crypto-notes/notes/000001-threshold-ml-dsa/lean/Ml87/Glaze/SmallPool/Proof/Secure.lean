import Ml87.Glaze.Joined.Proof.Whole.OnEngine
import Ml87.Glaze.SmallPool.Statement.Secure
import Ml87.Glaze.SmallPool.Proof.Session.Main
-- At the constants of ML-DSA-87.
/-! # Theorem S on the engine, from its parts -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
set_option exponentiation.threshold 2100
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real
open Finset hiding image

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
variable {Γ : Setting}
attribute [local irreducible] solver in
/-- On the engine, for all near draws. -/
theorem over_engine (hB : Sampled) (hO : Ordered) (hE : ToSession) (hW : Boarded) (D : Draws Γ.R) {oneKey d r} {n : Numbers} {C} {U : PieceSet Γ.ρ} (j)
    (A : Adversary (D.protocol (engine Γ C r) oneKey d) (Forgery (types Γ))) {ε a p p' y : ℝ} (sp : Γ.Specified n) (e0 : 0 ≤ ε) (ha : 1 < a) (p0 : 0 ≤ p) (near : D.Near ε a p p')
    (sub : C ⊆ U.1) (c : Moves n A) (cap : n.total ≤ 2 ^ 180) : let n' := n.unnamed.extracted; let A' := Draws.lowered n C A; let B := solver n'.delayed C U j (reduce A')
    (total n' A' (n'.delayed.boarded Γ.ρ (hardness U B)) + proofLoss n.unnamed Γ.ρ.N ≤ y →
      Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n + redrawn (n.Qa * (Γ.ρ.N - #C)) (9 * n.Qa) ε a p p' y) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa) := by
  intro n' A' B
  have few := few_of sp.lines.1 sub
  obtain ⟨a₁, c₁⟩ := hB Γ _ _ oneKey d n C A _ _ _ _ sp.lines sp.dealer sp.rotation rfl (hO Γ C r) few c e0 ha p0 near
  obtain ⟨a₂, c₂⟩ := hE Γ realTest C r n.unnamed.extracted A' sp.lines few
  obtain ⟨a₃, c₄⟩ := hW Γ n.unnamed.extracted.delayed C U j _ ⟨sp.lines, sp.rotation, sp.dealer, sp.covers, sp.figures, sp.caps⟩ sub (c₂ c₁) ((total_calls n).trans cap)
  simp only [B, n']
  have mono {x y : ℝ} (h : x ≤ y) : total n.unnamed.extracted A' x ≤ total n.unnamed.extracted A' y :=
    add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by unfold Moulin.Engine.factor; positivity)) _
  exact ⟨fun h => a₁.trans (add_le_add_right (redrawn_mono ha (add_nonneg ENNReal.toReal_nonneg (proofLoss_nonneg ..)) ((add_le_add_left
    (((same n n.unnamed.extracted _ rfl rfl).trans_le a₂).trans (mono ((same _ n.unnamed.extracted.delayed _ rfl rfl).trans_le a₃))) _).trans h)) _),
    fun o k => Law.calls_mono (c₄ o k) (by have := total_calls n; rw [show n.unnamed.extracted.delayed.Qa = n.Qa from rfl]; omega)⟩
attribute [local irreducible] solver in
theorem withSamplers_of (hB : Sampled) (hO : Ordered) (hE : ToSession) (hW : Boarded) : WithSamplers := by
  intro Γ P T e η oneKey d r n C U j A sp tabled sub c cap
  exact (over_engine hB hO hE hW _ j A sp (by positivity) (by norm_num) (price_nonneg e) (tabled.near sp.lines) sub c cap).imp_left (· le_rfl)
attribute [local irreducible] solver in
theorem withCode_of (hB : Sampled) (hO : Ordered) (hE : ToSession) (hW : Boarded) (hT : TrialFigures) (hL : ListSound) (hN : SpecNearHaar) (hF : Figured)
    (hH : Heavy.Specifies) : WithCode := by
  intro ρ row L ok cut more reciprocal root starts Γ oneKey d r R Qa Qs q qM C U j A n rate sub c qa qs cap n' A'
  have sp := specified hL hN hF hH row ok cut more q qM rate qa qs
  have p := in_print hT sp cap (hardness U (solver n'.delayed C U j (reduce A')))
  have name : 0 ≤ nameLoss n := by unfold nameLoss; positivity
  have up {m p t e f k b i : ℝ} (h₂ : m + p + b ≤ i) (h₃ : 1 ≤ f) (h₄ : 0 ≤ m) (h₅ : 0 ≤ p) : t + e + f * (k + b) + p ≤ t + e + f * (k + 0) - e + e + f * i := by nlinarith
  have a := (over_engine (Γ := Γ) hB hO hE hW _ j A sp (ε := 2⁻¹ ^ 209) (a := 16384) (by positivity) (by norm_num) (price_nonneg (2 ^ (-44.4 : ℝ)))
    ⟨fun t _ => coded_near sp.lines starts t, testPriced.1 _ (2⁻¹ ^ 94) (by positivity) testMeets⟩ sub c cap).1
    ((up p (one_le_factor r) name (proofLoss_nonneg ..)).trans (le_max_right (2⁻¹ ^ 192) _))
  refine (a.trans (add_le_add_right (samplerFigures n qa (ρ.N - #C) ((Nat.sub_le ..).trans (OnLines.narrow sp.lines).2.2) _ (le_max_left ..)).1 _)).trans_eq ?_
  rw [← add_assoc, ← add_assoc]; rfl

theorem secure : Secure := secure_of toBoard ordered toSession overBoard
theorem closed : Closed := closed_of secure trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies
theorem inNumbers : InNumbers := inNumbers_of closed small
theorem withSamplers : WithSamplers := withSamplers_of sampledBoard ordered toSession overBoard
theorem withCode : WithCode := withCode_of sampledBoard ordered toSession overBoard trialFigures listSound Pingo.Scores.Twist.specNearHaar figured Heavy.specifies

end Glaze.Game.Joined.OnEngine.Squares
