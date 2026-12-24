import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.SimSpeak
import Sylvanite.Proof.Math.Final.SimTypedSuites
import Sylvanite.Proof.Math.Final.LawsCost
import Sylvanite.Proof.Math.Final.LawsKey
import Sylvanite.Proof.Math.Protocol.HeadlineNum
/-! `SimCore` in closed form for the suites. -/
open ENNReal
namespace Sylvanite
namespace Final
open Suite Seeding
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- The hash calls of all parties. -/
def simT (qH qL qS qF : ℕ) : ℕ := qH + 2 ^ 9 * qL + 2 ^ 38 * qS + 64 * qF

noncomputable def simErr (b qH qL qS qF : ℕ) : ℝ≥0∞ :=
  qS / 2 ^ b + 2 * simT qH qL qS qF / 2 ^ num(level) + (simT qH qL qS qF : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 5)

theorem Setting.simCore (T : Setting C N) (hε : T.ε = Suites.epsCoins) (hb : P.blindTries = 32)
    (hv : ∀ pk r, (T.sch.validate pk r).QBound (2 ^ 9)) {b : ℕ}
    (h : ∀ G {α : Type} (e : Comp (C.suite N).CQ ((C.suite N).CRo (C.suite N).Outs) α)
      {qH qS qF n : ℕ}, e.Cost CQ.wH qH → e.Cost CQ.wS qS → e.Cost CQ.wF qF →
      qH + 2 ^ 38 * qS + 64 * qF ≤ n → Close (qS / 2 ^ b + n / 2 ^ num(level) + 21 * n ^ 2 / 2 ^ num(digestBits))
        ((C.suite N).realClients G (e.subst upC)) ((dummyGen T.Good).run G e)) :
    T.sch.SimCore T.sim T.model (simErr b) := by
  intro α A qH qL qS qF hA hs
  refine (Final.simCore T.W T.Good T.β T.W_ok (fun _ => rfl) T.pointwise
    (fun _ _ => det_zlift (T.det_checkKey ..)) T.faithful hv
    (fun G _ e _ _ _ a b c => h G e a b c le_rfl) A qH qL qS qF hA hs).mono ?_
  have hS : (Fintype.card (C.seeding N).Sd : ℝ≥0∞) = 2 ^ num(digestBits) := Nizk.KeyCfg.card_digest
  dsimp only
  rw [hε, simErr, show qH + 2 ^ 9 * qL + 2 ^ 38 * qS + 64 * qF = simT qH qL qS qF from rfl]
  have h1 : qH + 2 ^ 9 * qL + 2 ^ 38 * qS ≤ simT qH qL qS qF := by unfold simT; omega
  generalize simT qH qL qS qF = n at h1
  grw [kidErr_le _ hS (T := n) (by omega), blindErr_le _ hS hb h1]
  simp only [div_eq_mul_inv, inv_two_pow num(level) num(digestBits - level) rfl, inv_two_pow num(digestBits - 5) 5 rfl]
  calc _ = qS * (2 ^ b)⁻¹ + 3 * 2 ^ num(digestBits - level - 1) * (n * kap) + n ^ 2 * (30 * kap) := by
        simp only [kap]; ring
    _ ≤ qS * (2 ^ b)⁻¹ + 4 * 2 ^ num(digestBits - level - 1) * (n * kap) + n ^ 2 * (2 ^ 5 * kap) := by gcongr <;> norm_num
    _ = _ := by ring

end Final

namespace Suites
open Final

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.simCore (s : SuiteId) : s.setting.sch.SimCore s.setting.sim s.setting.model (simErr s.simBits) :=
  s.setting.simCore rfl (by cases s <;> rfl) s.costs.validate s.typed_sim

end Suites
end Sylvanite
