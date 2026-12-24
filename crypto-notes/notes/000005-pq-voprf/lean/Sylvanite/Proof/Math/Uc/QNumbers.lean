import Sylvanite.Spec.Uc.QClaims
import Sylvanite.Proof.Math.Uc.QA
import Sylvanite.Proof.Math.Uc.ClientFull
import Sylvanite.Proof.Math.Quantum.QClients
import Sylvanite.Proof.Math.Quantum.ClaimSuites
/-! The errors of the simulation under honest keys, in closed form. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Quantum Suites Wrap

theorem bound_within {Leak α} {M : Model Bytes (Bridge.RB Bytes Block)} {free} {E : Env M free Leak α} {n g}
    (a : Within E Call.srvCalls Call.cliCalls n) (h : Calls E Call.wHash g) :
    Bound E (n.hash + g) n.key n.upkeep n.eval (n.value + n.check) n.load n.start n.finish := by
  refine ⟨(Comp.Cost.add a.hash h).mono_weight ?_, a.key.mono_weight ?_, a.upkeep.mono_weight ?_,
    a.eval.mono_weight ?_, (a.value.add a.check).mono_weight ?_, a.load.mono_weight ?_,
    a.start.mono_weight ?_, a.finish.mono_weight ?_⟩
  · rintro ((_ | _) | q)
    exacts [by simp, by simp, by cases q <;> simp [Call.wHash]]
  all_goals rintro (_ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;> exact by first | exact le_rfl | exact Nat.zero_le _

theorem frac_le {a c : ℝ≥0∞} {n m : ℕ} (j : ℕ) (e : m = n + j) (h : a ≤ 2 ^ j * c) : a / 2 ^ m ≤ c / 2 ^ n := by
  subst e
  rw [pow_add, mul_comm, ← ENNReal.mul_div_mul_left c (2 ^ n) (c := 2 ^ j) (by simp) (by simp)]
  gcongr

theorem ideal_num {n qE qV qS qF T : ℕ} (hn : n ≤ 31)
    (h : 2 ^ 7 * (qE + qV + qS + qF) + 2 ≤ T) :
    (nIdeal n qE qV qS qF : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) ≤ T ^ 2 / 2 ^ num(digestBits) := by
  rw [Nizk.KeyCfg.card_digest]
  gcongr
  norm_cast
  have a := Nat.mul_le_mul_left qS hn
  have b := Nat.mul_le_mul_left (qE + qF) hn
  have c : 2 * (qS * n * (qS * n + (2 * qE + 2 * qF) * n + qV)) ≤ T * T := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by nlinarith)
  unfold nIdeal; nlinarith

end Sylvanite.Final.Uc
