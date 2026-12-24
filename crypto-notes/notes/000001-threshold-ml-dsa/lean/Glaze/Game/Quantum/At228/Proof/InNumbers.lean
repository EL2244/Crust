import Glaze.Game.Quantum.At228.Statement.InNumbers
import Glaze.Game.Streams.Main
import Glaze.Game.Quantum.At228.Statement.Closed
import Glaze.Game.Quantum.At228.Statement.Fixed
import Glaze.Game.Quantum.At228.Proof.Fixed.FactorCoins
import Glaze.Game.Quantum.At228.Proof.Argument.Places
import Glaze.Game.Quantum.At228.Proof.Argument.Honest
import Glaze.Game.Quantum.At228.Statement.Seeded
import Glaze.Game.Quantum.At228.Fixed.Main
import Glaze.Game.Quantum.At228.Closed.Main
import Glaze.Game.Quantum.At228.Proof.Fixed.Top
import Glaze.Game.Quantum.At228.Proof.Fixed.Plan
import Glaze.Game.Proof.InNumbers
/-! # The bound in numbers -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Fixed root setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
set_option exponentiation.threshold 600

attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver in
theorem numbers_for : AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
    (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
    MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
    n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
    OnWire.forgery r A ≤ 2⁻¹ ^ 65 + engineAdvantages r A m q +
      1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U (solver C n Qr U j ((Draws.recast P.draws) (All.unseeded C (OnWire.reduce r A)))) + 2⁻¹ ^ 199)) := by
  intro ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag
  have main := (Closed.Main.allPrinted ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).1
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' ρ.N ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20) _ h) tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  rw [total_split] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  have e : (ρ.written L).ρ.N = ρ.N := rfl
  rw [e] at main
  simp only [mul_add] at main fig m2 ⊢
  linarith
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver in
theorem inNumbers : InNumbers := by
  intro reciprocal root start ρ h L Qa Qs q qM a s Γ n D oneKey C R Qr Φ r U j A m q' sub hB hA tot hQr hr hm hq tag B
  have cap : n.total ≤ 2 ^ 180 := tot.trans (by norm_num)
  have more : 2 ^ 22 * Qa ≤ 2 ^ 94 := (Nat.mul_le_mul_left _ a).trans (by norm_num)
  have meets := meetsMono (by positivity) finer (Fixed.Main.codeMeets ρ h reciprocal root start)
  exact ⟨numbers_for ρ h L Qa Qs q qM a s cap _ oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag, fun o k => Law.calls_mono
    ((Closed.Main.allPrinted ρ h L Qa Qs q qM a s cap _ oneKey C R Qr Φ r U j A m q' meets sub hB hA).2 o k)
    (Nat.add_le_add tot more)⟩

end Glaze.Game.At228
