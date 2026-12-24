import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.ClientSim
import Sylvanite.Proof.Math.Leak.ClientAttempt
import Sylvanite.Proof.Math.Leak.ClientQAttempt
import Sylvanite.Proof.Math.Leak.ClientSmall
import Sylvanite.Proof.Math.Quantum.BlindHop
import Sylvanite.Proof.Math.Quantum.ClaimSuites
import Sylvanite.Proof.Math.Quantum.QClients
/-! Simulation of the clients with the leakage of the code, against quantum adversaries. -/
open ENNReal
namespace Sylvanite.Leak
open Final Quantum Nizk Scheme Suites Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- From typed quantum queries to strings. -/
theorem simCore_apart (L : N.Shows) (W : (C.suite N).Codec) (Good)
    (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M ε}
    (h : (typed W (parties L W) Good).SimCore (clientSim L W Good) (qromI β M) ε) :
    (typed W (parties L W) Good).SimCore (clientSim L W Good) (qromT β M) ε := by
  intro α A qH qL qS qF hA hs
  have f := (free_typed W Good (parties L W)).simulated (X := clientSim L W Good)
    (free_start L W Good) (free_finish L W Good) (fun _ _ _ _ => free_liftR _) false
  have h3 := h _ qH qL qS qF (bound_apart β hA) (viaAdv_calls _ _ hs)
  simp only [withClients, Model.run_map'] at h3 ⊢
  rwa [serve_apart β ((free_typed W Good _).clients ⊤), serve_apart β (f.clients ⊤)]

theorem q_simCore (T : Setting C N) (hW : ∀ x, T.W.input x = x.1) {L : N.Shows} (hL : L.Ok) {cp}
    (hp : ∀ st K wit y r, (N.proveCl st K wit y r).QBound cp) {δ εc}
    (hS : SessionNear L T.Good (Near.qrom _ _) δ) (hc : ClaimCore C N T.Good εc) (M) :
    (typed T.W (parties L T.W) T.Good).SimCore (clientSim L T.W T.Good) (T.qmodel M)
      fun qH qL qS qF => blindHopErr C N qH qS + qS * δ (callsT P cp T.cvk qH qL qS qF + 1 + P.nMain)
        + εc (callsT P cp T.cvk qH qL qS qF) :=
  simCore_apart L _ _ _ (simCore _ _ (Model.Pointwise.qrom _ _) (Focus.qrom _) T.W_ok hW hL hp
    T.costPk (blindHop_qrom _ _ _) hS (hc.claimIn _))

/-- The bits per session that the constants of a suite give. -/
def qBits {S : Suite} {X : S.cl.Sim} {Good cp cvk δ εpk εx εT} {u₁ u₂ : ℕ}
    (_ : S.ClientHyp X Good cp cvk δ εpk (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) εx εT) : ℕ :=
  116 - Nat.clog 2 (32 * (u₁ + 4 * u₂ + 4))

theorem session_le {u₁ u₂ b zk nc qS T U : ℕ} (hb : 32 * (u₁ + 4 * u₂ + 4) ≤ 2 ^ (116 - b))
    (hb' : b ≤ 116) (hz : 116 ≤ zk) (hn : nc ≤ 2 ^ 140) (hT : qS ≠ 0 → T + 1 ≤ U)
    (hS : 2 ^ 39 * qS ≤ U) :
    (qS : ℝ≥0∞) * ((32 : ℕ) * (2 * ((2 ^ zk)⁻¹ + epsQzk T + u₂ / 2 ^ 116) + u₁ / 2 ^ 116 +
      2 * (nc * (2 ^ 256)⁻¹ + u₂ / 2 ^ 116))) ≤ qS * (2 ^ b)⁻¹ + U ^ 2 / 2 ^ num(level + 1) := by
  rcases eq_or_ne qS 0 with rfl | h0
  · simp
  have hT := hT h0
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ (2 ^ 116)⁻¹ := ENNReal.inv_le_inv.2 (by gcongr; norm_num)
  have n : (nc : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ (2 ^ 116)⁻¹ :=
    two_pow_inv_le (a := 256) (b := 116) nc 140 (by exact_mod_cast hn) rfl
  have e : epsQzk T ≤ 6 * U * (2 ^ num(level - 16))⁻¹ := by
    have : ((2 : ℝ≥0∞) ^ 1198)⁻¹ ≤ (2 ^ num(level - 16))⁻¹ := ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)
    rw [epsQzk, div_eq_mul_inv, div_eq_mul_inv]
    grw [rt_nat_le, hT, this, show T ≤ U by omega, show ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 16))⁻¹ ≤ (2 ^ num(level - 16))⁻¹ from
      ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by decide))]
    exact le_of_eq (by ring)
  have k : ((32 * (u₁ + 4 * u₂ + 4) : ℕ) : ℝ≥0∞) * (2 ^ 116)⁻¹ ≤ (2 ^ b)⁻¹ :=
    two_pow_inv_le (a := 116) (b := b) _ (116 - b) (by exact_mod_cast hb) (by omega)
  have m : ((384 * 2 ^ 17 * qS : ℕ) : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega)
  have p : ((2 : ℝ≥0∞) ^ num(level - 16))⁻¹ = 2 ^ 17 * (2 ^ num(level + 1))⁻¹ := by
    rw [show num(level + 1) = 17 + num(level - 16) from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [div_eq_mul_inv]
  grw [z, n, e, ← k]
  rw [p]
  calc _ = qS * (((32 * (u₁ + 4 * u₂ + 4) : ℕ) : ℝ≥0∞) * (2 ^ 116)⁻¹) +
        ((384 * 2 ^ 17 * qS : ℕ) : ℝ≥0∞) * U * (2 ^ num(level + 1))⁻¹ := by push_cast; ring
    _ ≤ _ := by rw [sq]; gcongr

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

/-- The form that `Setting.QClientCores.sim` asks for. -/
def QSim (T : Setting C N) (L : N.Shows) (b : ℕ) : Prop :=
  ∃ ε : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞,
    (∀ M, (typed T.W (parties L T.W) T.Good).SimCore (clientSim L T.W T.Good) (T.qmodel M) ε) ∧
    ∀ qH qL qS qF U, qH + 2 ^ 10 * qL + 2 ^ 39 * qS + 2 ^ 7 * qF + 2 ^ 10 ≤ U →
      ε qH qL qS qF ≤ qS * (2 ^ b)⁻¹ + qsimRest U

theorem qSim (T : Setting C (proofs C.hashes c k)) (hW : ∀ x, T.W.input x = x.1) {hc : c.Ok}
    {δ₀ εpk εx εT} {u₁ u₂ zk n b : ℕ}
    (h : (C.full c k).ClientHyp (hc.sim (H := C.hashes)) T.Good c.cp T.cvk δ₀ εpk (u₁ / 2 ^ 116)
      (u₂ / 2 ^ 116) εx εT)
    (hz : (C.simPlus k hc).QZK (C.codePlus k hc) (fun _ _ _ => True) c.cp
      fun T => ((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T)
    (hL : C.Long (c.nCoins * 256) n) 
    (hcl : ClaimCore C (proofs C.hashes c k) T.Good (Claim.claimBound T.cvk P.nMain))
    (hb : b ≤ qBits h)
    (hn : P.blindTries = 32 ∧ 116 ≤ zk ∧ c.nCoins ≤ 2 ^ 140 ∧ P.nMain ≤ 64 ∧ T.cvk ≤ 500 ∧
      c.cp ≤ 2 ^ 33 - 2 ^ 10 ∧ 32 * (u₁ + 4 * u₂ + 4) ≤ 2 ^ 116) :
    QSim T (shows C.hashes c k) b := by
  obtain ⟨h32, hzk, hnc, hm, hv, hcp, hu⟩ := hn
  refine ⟨_, q_simCore T hW (shows_ok ..) (cp := c.cp) (fun st _ _ _ r => qbound_prove _ st _ r)
    (sessionNear_shows hc hL (Consts.attemptNearPlus_qrom h hz) h.short) hcl,
    fun qH qL qS qF U hU => ?_⟩
  have l : Nat.clog 2 (32 * (u₁ + 4 * u₂ + 4)) ≤ 116 := (Nat.clog_le_iff_le_pow one_lt_two).2 hu
  unfold qBits at hb
  have hb' : 32 * (u₁ + 4 * u₂ + 4) ≤ 2 ^ (116 - b) :=
    (Nat.clog_le_iff_le_pow one_lt_two).1 (by omega)
  have a₁ : (T.cvk + 4) * qL ≤ 2 ^ 10 * qL := by gcongr; omega
  have a₂ : (2 + 2 * P.nMain + 32 * c.cp) * qS ≤ (2 ^ 38 - 2 ^ 10) * qS := by gcongr; omega
  have a₃ : (1 + P.nMain) * qF ≤ 2 ^ 7 * qF := by gcongr; omega
  have hop : blindHopErr C (proofs C.hashes c k) qH qS ≤ U ^ 2 / 2 ^ num(level + 1) := by
    have := blindLoss_le (C := C) (N := proofs C.hashes c k) h32 0 (qH := qH) (qS := qS) (n := U)
      (by omega)
    rw [blindLoss, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at this
    refine this.trans ((ENNReal.div_le_div_left (pow_le_pow_right₀ (m := num(level - 9)) one_le_two (by decide)) _).trans ?_)
    have m : ((2 ^ 10 * qS : ℕ) : ℝ≥0∞) ≤ U := by exact_mod_cast (by omega)
    have p : ((2 : ℝ≥0∞) ^ num(level - 9))⁻¹ = 2 ^ 10 * (2 ^ num(level + 1))⁻¹ := by
      rw [show num(level + 1) = 10 + num(level - 9) from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [div_eq_mul_inv, div_eq_mul_inv, p]
    calc _ = ((2 ^ 10 * qS : ℕ) : ℝ≥0∞) * U * (2 ^ num(level + 1))⁻¹ := by push_cast; ring
      _ ≤ _ := by rw [sq]; gcongr
  rw [callsT, h32, Claim.claimBound, Claim.keyErr]
  generalize hT : qH + ((T.cvk + 4) * qL + (2 + 2 * P.nMain + 32 * c.cp) * qS +
    (1 + P.nMain) * qF) = t
  have t₁ : t + 6 + P.nMain ≤ U := by omega
  grw [hop, session_le (U := U) hb' (by omega) hzk hnc (fun _ => by omega) (by omega),
    dl192_sq_le (U := U) (by omega), t₁]
  simp only [qsimRest, div_eq_mul_inv, inv_two_pow num(level + 1) num(digestBits - level - 1) rfl, inv_two_pow num(level) num(digestBits - level) rfl,
    inv_two_pow num(digestBits - 13) 13 rfl, inv_two_pow num(digestBits - 14) 14 rfl]
  calc _ = qS * (2 ^ b)⁻¹ + (35 * U ^ 2 * (2 ^ num(digestBits - level) * kap) + U ^ 3 * ((2 ^ 13 + 9) * kap)) := by
        simp only [kap]; ring
    _ ≤ _ := by gcongr; norm_num

end Sylvanite.Leak

namespace Sylvanite.Suites
open Final Leak Nizk

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_q_simCore (s : SuiteId) {b} (hb : b ≤ qBits s.client) :
    Leak.QSim s.setting (shows s.C.hashes s.cl s.key) b :=
  qSim s.setting (fun _ => rfl) s.client s.qzkPlus s.long s.claimCore hb
    (by cases s <;> decide +kernel)

end Sylvanite.Suites
