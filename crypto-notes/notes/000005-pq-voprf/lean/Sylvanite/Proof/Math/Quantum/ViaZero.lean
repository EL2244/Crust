import Sylvanite.Spec.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Quantum.ClaimCore
import Sylvanite.Proof.Math.Final.ZeroSuites
/-! The quantum model of a setting, its zero core, and the loss for seeds in closed form. -/
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Seeding Bridge Nizk
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (M : Reg Bytes)

theorem Setting.qpointwise : (T.qmodel M).Pointwise T.Ok :=
  T.pointwise_via (Model.Pointwise.qrom _ M)

theorem Setting.q_zeroCore {Good εx εT} (hs : (C.suite N).H.Spread εx εT) :
    (typed T.W (attempts T.W) Good).ZeroCore (T.qmodel M) (lastT T.W Good) fun qH _ n =>
      Claim.badErr (Fintype.card Digest : ℝ≥0∞)⁻¹ εx εT (qH + 6 * n + 3 + 4) := fun A _ u n hA => by
  refine (zero_le_game (T.qpointwise M) (fun H _ => T.zeroLaws H) A u n).trans ?_
  obtain ⟨B, hB, e⟩ := claim_apart T.β (zeroPick T.W Good n A) (fun _ => free_liftR _)
    (cost_zeroPick T.W Good hA)
  exact (congrArg (Pr · _) e).trans_le (Claim.zeroGame_le hs hB)

theorem rt_nat_le (a : ℕ) : rt a ≤ a := by
  refine (rt_mono (?_ : (a : ℝ≥0∞) ≤ a ^ 2)).trans (rt_of_sq _).le
  exact_mod_cast Nat.le_self_pow two_ne_zero a

theorem seedErr_le {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    seedErr (C.seeding N).Sd a b ≤ 4 * n / 2 ^ num(digestBits / 2) := by
  have h : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = (2 ^ num(digestBits / 2)) ^ 2 := by
    rw [← pow_mul]; exact KeyCfg.card_digest
  have r : rt (((2 : ℝ≥0∞) ^ num(digestBits / 2)) ^ 2)⁻¹ = (2 ^ num(digestBits / 2))⁻¹ := by rw [ENNReal.inv_pow, rt_of_sq]
  rw [seedErr, h, one_div, div_eq_mul_inv, rt_mul, r, div_eq_mul_inv]
  grw [rt_nat_le, ha, hb]
  exact le_of_eq (by ring)

/-- With 32 attempts. -/
theorem blindLoss_le (h : P.blindTries = 32) (ε : ℝ≥0∞) {qH qS n : ℕ} (hn : qH + 65 * qS + 64 ≤ n) :
    blindLoss C N ε qH qS ≤ qS * n / 2 ^ num(digestBits / 2 - 9) + 32 * qS * ε := by
  have h' : (C.suite N).P.blindTries = 32 := h
  rw [blindLoss, qBlindErr, h', h]
  grw [seedErr_le (n := n) (by omega) (by omega)]
  refine add_le_add ?_ (le_of_eq (by push_cast; ring))
  rw [show (qS : ℝ≥0∞) * (2 * (((32 + 2 : ℕ) : ℝ≥0∞) * (4 * n / 2 ^ num(digestBits / 2)))) =
    qS * n * (272 * (2 ^ num(digestBits / 2))⁻¹) by rw [div_eq_mul_inv]; push_cast; ring, div_eq_mul_inv]
  gcongr
  rw [show (2 : ℝ≥0∞) ^ num(digestBits / 2) = 2 ^ 9 * 2 ^ num(digestBits / 2 - 9) by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  refine mul_le_of_le_one_left' (ENNReal.div_le_of_le_mul (by norm_num))

end Sylvanite.Final
