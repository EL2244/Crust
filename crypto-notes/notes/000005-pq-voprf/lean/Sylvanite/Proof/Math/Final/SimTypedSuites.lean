import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.SimTyped
import Sylvanite.Proof.Math.Protocol.Theorems
/-! Real against all-dummy typed clients, in closed form. -/
open ENNReal
namespace Sylvanite
open Privacy

theorem Suite.ClientHyp.typed_sim {S : Suite} {X : S.cl.Sim} {Good} {cp cvk zk u₁ u₂ b : ℕ}
    {w : ℝ≥0∞} (h : S.ClientHyp X Good cp cvk (epsZkCl zk) epsExt (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) w
      (64 * w)) (hw : 67 * w ≤ (2 ^ num(digestBits))⁻¹) (hK : (Fintype.card S.H.Kid : ℝ≥0∞) = 2 ^ num(digestBits))
    (hu : S.Tries (u₁ + u₂ + 1 + u₂ + 1) b) (hn : 116 ≤ zk ∧ b ≤ 116 ∧
      S.P.blindTries * cp ≤ 2 ^ 38 ∧ S.P.blindTries ≤ 2 ^ 38 ∧ cvk ≤ 2 ^ 38 ∧
      2 + S.P.nMain ≤ 2 ^ 38 ∧ 1 + 2 * S.P.nMain ≤ 64)
    (G) {α} (env : Comp S.CQ (S.CRo S.Outs) α) {qH qS qF T : ℕ} (hH : env.Cost Suite.CQ.wH qH)
    (hS : env.Cost Suite.CQ.wS qS) (hF : env.Cost Suite.CQ.wF qF)
    (hT : qH + 2 ^ 38 * qS + 64 * qF ≤ T) :
    Close (qS / 2 ^ b + T / 2 ^ num(level) + 21 * T ^ 2 / 2 ^ num(digestBits))
      (S.realClients G (env.subst Suite.upC)) ((Suite.dummyGen Good).run G env) := by
  obtain ⟨hz, hb, hs⟩ := hn
  refine (Suite.typed_sim_close hH hS hF h).mono ?_
  have k := Suite.clientErr_le (u₁ := u₁ + u₂ + 1) hw hK hz hb hu hs hT
  obtain ⟨s1, s2, -, -, s5⟩ := hs
  have t1 : qH + S.P.blindTries * cp * qS ≤ T := by nlinarith [Nat.zero_le qF]
  have t3 : qH + 2 * qS + (1 + 2 * S.P.nMain) * qF ≤ T := by nlinarith
  have t4 : qS * S.P.blindTries ≤ T := by nlinarith [Nat.zero_le qF, Nat.zero_le qH]
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ 1 / 2 ^ 116 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have c : (qS : ℝ≥0∞) * S.P.blindTries * ((4 * T + 3 : ℕ) / 2 ^ num(digestBits)) ≤ 7 * T ^ 2 / 2 ^ num(digestBits) := by
    rw [← mul_div_assoc]; gcongr ?_ / _
    have : qS * S.P.blindTries * (4 * T + 3) ≤ 7 * T ^ 2 := by
      nlinarith [Nat.le_self_pow two_ne_zero T]
    exact_mod_cast this
  have d : S.zeroErr w (64 * w) (qH + 2 * qS + (1 + 2 * S.P.nMain) * qF) ≤ 2 * T ^ 2 / 2 ^ num(digestBits) := by
    rw [Suite.zeroErr, hK]; exact collide_le hw t3
  have e : epsZkCl zk (qH + S.P.blindTries * cp * qS) ≤ 1 / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) := by
    rw [epsZkCl]; gcongr
  have hκ : S.tries (epsZkCl zk) (u₂ / 2 ^ 116) (qH + S.P.blindTries * cp * qS) ≤ S.P.blindTries :=
    geo_le _ _
  set κ := S.tries (epsZkCl zk) (u₂ / 2 ^ 116) (qH + S.P.blindTries * cp * qS) with hk
  calc _ ≤ S.clientErr cp cvk (epsZkCl zk) epsExt (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) w (64 * w) qH qS qF
        + (qS * (κ * (1 / 2 ^ 116 + (4 * T + 3 : ℕ) / 2 ^ num(digestBits) + u₂ / 2 ^ 116))
          + 2 * T ^ 2 / 2 ^ num(digestBits)) := by gcongr
    _ = S.clientErr cp cvk (epsZkCl zk) epsExt ((u₁ + u₂ + 1 : ℕ) / 2 ^ 116) (u₂ / 2 ^ 116) w
          (64 * w) qH qS qF
        + (qS * κ * ((4 * T + 3 : ℕ) / 2 ^ num(digestBits)) + 2 * T ^ 2 / 2 ^ num(digestBits)) := by
        simp only [Suite.clientErr, ← hk]
        simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv]; ring
    _ ≤ qS / 2 ^ b + T / 2 ^ num(level) + 12 * T ^ 2 / 2 ^ num(digestBits)
        + (7 * T ^ 2 / 2 ^ num(digestBits) + 2 * T ^ 2 / 2 ^ num(digestBits)) := by
        gcongr ?_ + (?_ + _)
        exact le_trans (by gcongr) c
    _ = _ := by simp only [div_eq_mul_inv]; ring

namespace Suites
open Suite

protected theorem _root_.Sylvanite.SuiteId.typed_sim (s : SuiteId) (G) {α} (env : Comp s.suite.CQ (s.suite.CRo s.suite.Outs) α)
    {qH qS qF T : ℕ} (hH : env.Cost CQ.wH qH) (hS : env.Cost CQ.wS qS) (hF : env.Cost CQ.wF qF)
    (hT : qH + 2 ^ 38 * qS + 64 * qF ≤ T) :
    Close (qS / 2 ^ s.simBits + T / 2 ^ num(level) + 21 * T ^ 2 / 2 ^ num(digestBits))
      (s.suite.realClients G (env.subst upC)) ((dummyGen s.priv.Good).run G env) :=
  ClientHyp.typed_sim (S := s.suite) s.client (wideMax_le (by cases s <;> decide +kernel))
    Nizk.KeyCfg.card_digest s.simTries (by cases s <;> decide +kernel) G env hH hS hF hT

end Suites
end Sylvanite
