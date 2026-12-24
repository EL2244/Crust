import Ml87.Glaze.Centred.Proof.Dealt.Tools
-- A copy of `Glaze.Centred.Proof.Dealt.Join` at the constants of ML-DSA-87.
/-! # The centred row: Theorem N from its parts -/
noncomputable section
namespace Glaze.Game.Dealt
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Joins
open Finset hiding image
set_option exponentiation.threshold 600

attribute [local irreducible] Law.Calls unseeded Named.unnamed Draws.recast hardness forger realize extracting in
theorem overCoins_of (h₁ : Seeds) (h₂ : Named.Names) (h₃ : Sampled) (h₄ : Game.Printed) (h₅ : Unforgeable) : OverCoins := by
  intro Γ P e oneKey d C n Qr U j A sp e0 e1 meets sub cnt cap B
  obtain ⟨a₁, c₁⟩ := h₁ Γ _ oneKey d C n Qr A sp.row sp.dealer (few sp.row sub) cnt
  obtain ⟨a₂, c₂⟩ := h₂ Γ _ C n Qr _ c₁
  obtain ⟨a₃, c₃⟩ := h₃ Γ P e C n.unnamed Qr _ sp.row sp.sized sp.dealer e0 e1 meets c₂
  have a₄ := a₃.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg (h₄ Γ C _ Qr U j _ sp sub c₃ cap))
  exact ⟨(a₁.trans (add_le_add_left (a₂.trans (add_le_add_left a₄ _)) _)).trans_eq (by rw [add_comm, add_comm (redrawn ..), ← add_assoc]; rfl),
    fun o k => Law.calls_mono ((h₅ Γ C _ Qr U j _ sp sub c₃).2 o k) (calls_le sp.caps)⟩

theorem total_split {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (r : ℕ)
    (A : OnWire.Attacker M Φ) (m q : ℕ) (x : ℝ) : OnWire.total r A m q x = engineAdvantages r A m q +
      (128 * #(MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover / 2 ^ 294 + Moulin.Engine.soundnessError r +
        Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + MoulinUnaided.EngineWire.guesses Φ m q) + Moulin.Engine.factor r * x := by
  unfold OnWire.total engineAdvantages; dsimp only; ring

attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls forging hardness bound engineAdvantages
theorem onMessages_of (h₁ : OnWire.ToCoins) (h₂ : OverCoins) : OnMessages := by
  intro Γ P e oneKey d C R n Qr Φ r U j A m q sp e0 e1 meets sub hB hA cap B
  obtain ⟨a₁, c₁⟩ := h₁ Γ _ _ C R Φ r A m q sp.row sp.sized (few sp.row sub) hB
  obtain ⟨a₂, c₂⟩ := h₂ Γ P e oneKey d C n Qr U j _ sp e0 e1 meets sub (c₁ _ _ hA) cap
  refine ⟨a₁.trans ?_, c₂⟩
  rw [total_split, total_split]
  exact add_le_add_right (mul_le_mul_of_nonneg_left a₂ (Real.exp_pos _).le) _

theorem closed_of (h : OnMessages) (hL : Centred.ListSound) (hH : Heavy.Specifies) (hC : CodeMeets) : Closed := by
  intro reciprocal root start ρ row L _ cut R Qa Qs q₀ qM n rate a s cap oneKey d C cap' Qr Φ r U j A m q sub hB hA
  have sp := specified hL hH row L cut (q := q₀ + 2 ^ 20 * qM) (qM := 2 * qM) rate a s cap
  exact h (L.setting cut) _ _ oneKey d C cap' n Qr Φ r U j A m q sp (by positivity) (finer.trans (by norm_num)) (code_meets hC sp.sized start le_rfl) sub hB hA cap

theorem seedLoss_le {n : Numbers} {N : ℕ} (hN : N ≤ 25) (q : n.q ≤ 2 ^ 128) (one : 1 ≤ n.R) (two : n.R ≤ 2) : seedLoss n 256 N ≤ 1 / 2 ^ 120 := by
  replace q : (n.q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast q
  have N' : (2 : ℝ) ^ (N + 2) ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two (by omega)
  have h1 : 1 / n.R ≤ 1 := (div_le_one (by linarith)).2 one
  have h2 : 1 / 2 ≤ 1 / n.R := one_div_le_one_div_of_le (by linarith) two
  unfold seedLoss
  exact (add_le_add (div_le_div_of_nonneg_right (mul_le_mul two (add_le_add q (mul_le_mul_of_nonneg_left N' (by positivity))) (by positivity)
    (by norm_num)) (by positivity)) (pow_le_pow_left₀ (by linarith) (show 1 - 1 / n.R ≤ 1 / 2 by linarith) _)).trans (by norm_num)

theorem last {a w f g : ℝ} (small : w ≤ 1 / 2 ^ 66 + 1 / 2 ^ 148) (h : f ≤ 0.8 / 2 ^ 63 + g) : a + w + f ≤ 2⁻¹ ^ 63 + a + g := by
  norm_num at *
  linarith
theorem inNumbers_of (h : OnMessages) (hL : Centred.ListSound) (hH : Heavy.Specifies) (hC : CodeMeets) (s₁ : OnEngine.Small) (s₂ : OnWire.Small) :
    InNumbers := by
  intro reciprocal root start ρ row L _ cut R Qa Qs q₀ qM n rate two a s tot oneKey C cap Qr Φ r U j A m q sub hB hA qr hr hm hq tag
  have cap' : n.unnamed.total ≤ 2 ^ 180 := tot.trans (by norm_num)
  have sp := specified hL hH row L cut (q := q₀ + 2 ^ 20 * qM) (qM := 2 * qM) rate a s cap'
  have one := one_le_rate rate
  refine ((h (L.setting cut) _ _ oneKey 256 C cap n Qr Φ r U j A m q sp (by positivity) (finer.trans (by norm_num))
    (code_meets hC sp.sized start le_rfl) sub hB hA cap').1.trans_eq (total_split ..)).trans (last (s₂ _ Φ r m q hr hm hq tag) ?_)
  set x := hardness U (forging C n Qr U j (OnWire.reduce r A))
  have b₁ := seedLoss_le (n := n) ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row)
    (le_trans (by simp only [Numbers.unnamed, Numbers.total]; omega) tot) one two
  have y : 0 ≤ R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199) := mul_nonneg (by linarith) (le_max_of_le_left (by positivity))
  have b : bound (Γ := L.setting cut) C n Qr 256 (2 ^ (-44.4 : ℝ)) x ≤
      1 / 2 ^ 120 + 1 / 2 ^ 256 + (0.72 / 2 ^ 63 + 2 ^ (0.5 : ℝ) * R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)) := by
    unfold bound
    refine add_le_add (add_le_add b₁ (nameLoss_le tot)) ((redrawn_le (n := n.unnamed) x (honest_le sp.row C) tot a qr one rfl).trans (add_le_add_right ?_ _))
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) factor_le) y
  refine ((mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (s₁ r hr 0 (by norm_num)).1
    (add_nonneg (by positivity) (add_nonneg (by positivity) (by rw [mul_assoc]; positivity))))).trans ?_
  generalize _ * R * max _ _ = u
  norm_num
  linarith

end Glaze.Game.Dealt
