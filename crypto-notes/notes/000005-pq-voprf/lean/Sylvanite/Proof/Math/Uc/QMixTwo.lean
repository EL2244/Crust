import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.QMixTwoHops
import Sylvanite.Proof.Math.Uc.QMixFactor
import Sylvanite.Proof.Math.Uc.QMixUnpatch
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Protocol.Theorems
/-! Sessions under keys of the adversary may use simulated proofs. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Quantum Privacy Suite Bridge Nizk
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k)) (ok : c.Ok)
  {M : Reg Bytes} {α : Type} {Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α}

theorem twoCode_qzk {H : Hashes P} {δ} (h : c.TwoPoints H δ) :
    (simOfCode (twoCode ok H)).QZK (twoCode ok H) (fun _ _ _ => True) (c.cp + 1) δ where
  run _ _ _ _ _ := rfl
  cost _ _ _ _ := by
    classical
    exact cost_two_of _ _ _ (a := c.logN) (n := c.μ + 3) (m := 2 ^ 32) rfl rfl rfl (ClientCfg.cp.eq_1 c)
  close st ctx w m _ M T L ψ hs α D hD := h st ctx w m M T L ψ hs α D hD

variable [KeyProg T]

/-- The clients inside, before the table is added. -/
noncomputable abbrev onePlain : Inside (lS T) :=
  { one T.W T.Good T.β T.β.lower (twoCode ok C.hashes) fun _ _ => false with }

/-- The result and the flag. -/
noncomputable def seenBy {S : Scheme Bytes (RB Bytes Block) ℕ} (I : Inside S) (u : ℕ) (lim : ℕ∞)
    (Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α) : PMF (α × Bool) :=
  (real S ⊤ (I.env u lim Z)).map (Prod.map id (·.early))

theorem one_close_of {cKey cLoad cBlind cEval cFin cVal δ ε₂ εU Cl}
    (hc : (tS T).Costs Cl cKey cLoad cBlind cEval cFin cVal)
    (hZ : c.TwoPoints C.hashes δ) (hS : (C.suite (proofs C.hashes c k)).ShortWhp ε₂)
    (hcp : T.cp ≤ c.cp + 1) (hcB : 1 + (P.nMain + P.blindTries * (c.cp + 1)) ≤ 2 * cBlind)
    {qH u' qU qE qV qL qS qF} (hB : Bound Z qH u' qU qE qV qL qS qF) (u lim)
    (hU : Close εU (allLaw T (onePlain T ok).start (shell _ u lim Z))
      (patchedLaw Job.isOut (work (lS T) (onePlain T ok).start) (shell _ u lim Z) ({}, {}))) :
    Close (errAll T δ ε₂ (2 * cBlind) (tTwo cKey cLoad (2 * cBlind) cEval cFin cVal qH u qU qE qV qL qS qF) qS
      + εU) (seenBy (Inside.real (lS T)) u lim Z) (seenBy (onePlain T ok) u lim Z) := by
  have h := shell_cost (lS T) hB u lim cKey cLoad (2 * cBlind) cEval cFin cVal
  have e₁ : seenBy (Inside.real (lS T)) u lim Z = allLaw T (plainStart T (tS T).blind) (shell _ u lim Z) := by
    refine (env_eq_shell (lS T) (plainStart T (tS T).blind) u lim Z).trans
      (patchedLaw_none (fun g s H o ho => ?_) _ _ _ _)
    rw [eval_work T g s fun _ _ _ _ => rfl] at ho
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    rfl
  have e₂ : seenBy (onePlain T ok) u lim Z = _ := env_eq_shell (lS T) (onePlain T ok).start u lim Z
  rw [e₁, e₂]
  exact (all_close T (code := twoCode ok C.hashes) hc (by omega) h.1 h.2 (twoCode_qzk ok hZ) hS hcp
    hcB).trans hU

/-- The error per session after `n` queries. -/
noncomputable def perSession (u₂ n : ℕ) : ℝ≥0∞ :=
  32 * (u₂ / 2 ^ 116) + ((n + 2 ^ 39 : ℕ) / 2 ^ num(digestBits / 2 - 10) + rt (n + 2 ^ 39 : ℕ) / 2 ^ num(digestBits / 2 - 26))

theorem errAll_le (h : P.blindTries = 32) (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) {zk : ℕ} (hz : num(digestBits / 2 - 31) ≤ zk)
    (u₂ B n : ℕ) : errAll T (fun T => 2 * (((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T)) (u₂ / 2 ^ 116) (2 * 2 ^ 38) B n ≤
      n * perSession u₂ B := by
  have h' : (C.suite (proofs C.hashes c k)).P.blindTries = 32 := h
  rw [errAll, Seeding.qBlindErr, h', h, hε, ← mul_add, ← mul_add, perSession, epsQzk]
  set N := B + 2 ^ 39 with hN
  have N1 : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have r : rt ((2 * B + 2 * 2 ^ 38 + 1 : ℕ) : ℝ≥0∞) ≤ 2 * rt N := by
    rw [← rt_of_sq 2, ← rt_mul]
    exact rt_mono (by exact_mod_cast (by omega : 2 * B + 2 * 2 ^ 38 + 1 ≤ 2 ^ 2 * N))
  have a : ((2 * B + 2 * 2 ^ 38 : ℕ) : ℝ≥0∞) ≤ 2 * N := by exact_mod_cast (by omega : _ ≤ 2 * N)
  have p : ∀ a b : ℕ, ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * (2 ^ (a + b))⁻¹ := fun a b => by
    rw [pow_add, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  have z : ((2 : ℝ≥0∞) ^ zk)⁻¹ ≤ N * (2 ^ num(digestBits / 2 + 8))⁻¹ :=
    (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two hz)).trans ((p _ 39).trans_le
      (mul_le_mul_left (by exact_mod_cast (by omega : 2 ^ 39 ≤ N)) _))
  have e : ((2 ^ 16 : ℕ) : ℝ≥0∞) * (2 ^ 256)⁻¹ ≤ N * (2 ^ num(digestBits / 2 + 8))⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_left' N1)
    rw [p num(digestBits / 2 + 8) num(248 - digestBits / 2)]; gcongr; norm_num
  have y : ((2 : ℝ≥0∞) ^ 1198)⁻¹ ≤ (2 ^ num(digestBits / 2 + 8))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  refine mul_le_mul' le_rfl ?_
  grw [seedErr_le (n := N) (by omega) (by omega), r, a, z, e]
  simp only [div_eq_mul_inv]
  grw [y]
  rw [p num(digestBits / 2) 8, p num(digestBits / 2 - 10) 18, p num(digestBits / 2 - 26) 10]
  calc _ = 32 * (u₂ * (2 ^ 116)⁻¹) + ((272 * 2 ^ 8 + 32 + 64 + 128) * (N * (2 ^ num(digestBits / 2 + 8))⁻¹) +
      640 * (rt N * (2 ^ num(digestBits / 2 - 16))⁻¹)) := by push_cast; ring
    _ ≤ 32 * (u₂ * (2 ^ 116)⁻¹) + (2 ^ 18 * (N * (2 ^ num(digestBits / 2 + 8))⁻¹) + 2 ^ 10 * (rt N * (2 ^ num(digestBits / 2 - 16))⁻¹)) := by
      gcongr <;> norm_num
    _ = _ := by ring

/-- The typed queries of a run. -/
abbrev nTwo (qH u qU qE qV qL qS qF : ℕ) : ℕ :=
  tTwo (2 ^ 41) (2 ^ 9) (2 * 2 ^ 38) (2 ^ 9) 32 3 qH u qU qE qV qL qS qF

noncomputable def errTwo (u₂ n qS : ℕ) : ℝ≥0∞ :=
  qS * perSession u₂ n + 8 * (n : ℝ≥0∞) ^ 2 * ((n + (qS + 1) * 32 : ℕ) * (2 ^ num(digestBits))⁻¹)

/-- Real sessions inside against sessions with simulated proofs. -/
def OneClose (T : Final.Setting C (proofs C.hashes c k)) [KeyProg T] (ok : c.Ok) (u₂ : ℕ) : Prop :=
  ∀ (M : Reg Bytes) (α : Type) (Z : Env (qrom (RB Bytes Block) M) (None Bytes) ℕ α)
    qH u' qU qE qV qL qS qF, Bound Z qH u' qU qE qV qL qS qF → ∀ u lim,
    Close (errTwo u₂ (nTwo qH u qU qE qV qL qS qF) qS) (seenBy (Inside.real (lS T)) u lim Z)
      (seenBy (onePlain T ok) u lim Z)

theorem one_close {zk u₂ cF : ℕ} {Cl}
    (hc : (tS T).Costs Cl (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 3) (hF : cF ≤ 32)
    (hZ : c.TwoPoints C.hashes fun T => 2 * (((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T)) (hz : num(digestBits / 2 - 31) ≤ zk)
    (hS : (C.suite (proofs C.hashes c k)).ShortWhp (u₂ / 2 ^ 116)) (h : P.blindTries = 32)
    (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) (hcp : T.cp ≤ c.cp + 1)
    (hcB : 1 + (P.nMain + P.blindTries * (c.cp + 1)) ≤ 2 * 2 ^ 38) : OneClose T ok u₂ := by
  intro M α Z qH u' qU qE qV qL qS qF hB u lim
  have hc := hc.weaken le_rfl le_rfl le_rfl le_rfl hF le_rfl
  have hU := Unp.unpatch T ok T.eval_lower (fun _ => rfl) hc (cB := 2 * 2 ^ 38) (by omega)
    (by rw [mul_add] at hcB; omega) hB u lim
  refine (one_close_of T ok hc hZ hS hcp hcB hB u lim hU).mono (add_le_add (errAll_le T h hε hz ..) ?_)
  rw [h]

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Final.Uc Nizk

protected theorem _root_.Sylvanite.SuiteId.oneClose (s : SuiteId) (ht : s.tagged) : OneClose s.setting s.clOk s.encUnits :=
  one_close _ _ s.costs (by cases s <;> decide) (s.cl_two ht _) (by cases s <;> decide) s.client.short
    (by cases s <;> first | exact absurd ht (by decide) | rfl) rfl (Nat.le_succ _) (by cases s <;> decide +kernel)

end Sylvanite.Suites
