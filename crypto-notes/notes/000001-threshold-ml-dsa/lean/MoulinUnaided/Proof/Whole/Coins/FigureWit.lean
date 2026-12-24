import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.PartSpec
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Top.Wit
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Whole.Coins.Figure
import MoulinUnaided.Whole.Coins.Counts
open Shared.Gauss
noncomputable section
namespace Moulin.Proof.Joint
open Shared.Games Common MoulinUnaided.Box Moulin.Proof.Chain
open Moulin.Engine
open Common (Sends)
open Shared.Gauss (Tabled selfTarget)
def Full {I Q α : Type} {R : Q → Type} (A : Quantum.Attacker I Q R α) (o : Q → Bool) (M : ℕ) : Prop :=
  A.Caps o 1 (2 ^ 180) (2 ^ 32) (2 ^ 180) ∧ Sends o A.shadow M ∧ Tabled (2 ^ 180) (2 ^ 32) (2 ^ 180)

set_option exponentiation.threshold 6000
theorem signing_small {G : Setup} (hR : G.R ≤ 2 ^ 23) {ε : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1 / 2 ^ 253) :
    signing G 0 ε ≤ 1 / 2 ^ 100 := by
  have e (n : ℕ) : (1 / 2 ^ n : ℝ) = (1 / 2) ^ (n : ℝ) := by rw [Real.rpow_natCast, one_div_pow]
  have a : (0 + ε) ^ (511 / 512 : ℝ) ≤ 1 / 2 ^ 200 := by
    rw [zero_add]
    refine (Real.rpow_le_rpow e0 e1 (by norm_num)).trans ?_
    rw [e 253, e 200, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have z : 0 ≤ (0 + ε) ^ (511 / 512 : ℝ) := Real.rpow_nonneg (by linarith) _
  have b : (1.04 * (0 + ε) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ 1 / 2 ^ 132 := by
    generalize (0 + ε) ^ (511 / 512 : ℝ) = u at a z
    refine (Real.rpow_le_rpow (by positivity) (show _ ≤ (1 / 2 ^ 133 : ℝ) by linarith) (by norm_num)).trans ?_
    rw [e 133, e 132, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have b0 : 0 ≤ (1.04 * (0 + ε) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) := by positivity
  have c : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide))
  have c0 : (0 : ℝ) ≤ 1 / 2 ^ 1000 := by positivity
  have hR : (G.R : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  unfold signing
  generalize (1.04 * (0 + ε) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) = w at b b0
  generalize (1 : ℝ) / 2 ^ 1000 = v at c c0
  exact (mul_le_mul hR (show _ ≤ (1 / 2 ^ 131 : ℝ) by linarith) (by linarith) (by positivity)).trans (by norm_num)
def quits {I Q α : Type} {R : Q → Type} (a : α) : Quantum.Attacker I Q R α := ⟨Top.one, fun _ => 1, fun _ => .ret a⟩
theorem full {I Q α : Type} {R : Q → Type} (a : α) (o : Q → Bool) (M : ℕ) : Full (quits a : Quantum.Attacker I Q R α) o M :=
  ⟨⟨Top.mass_one, fun _ => trivial⟩, fun _ => trivial, le_rfl, le_rfl, le_rfl⟩
theorem part_small {G : Setup} (hR : G.R ≤ 2 ^ 23) :
    signing G 0 (1 / 2 ^ 4900) ≤ 1 / 2 ^ 100 ∧ Part.signing G 0 ≤ 1 / 2 ^ 100 :=
  have a := signing_small hR (ε := 1 / 2 ^ 4900) (one_div_nonneg.2 (pow_nonneg zero_le_two _))
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by decide)))
  ⟨a, a⟩
end Moulin.Proof.Joint
