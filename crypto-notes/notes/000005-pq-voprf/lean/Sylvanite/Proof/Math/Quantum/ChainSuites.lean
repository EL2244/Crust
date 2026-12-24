import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Proof.Math.Quantum.ChainExt
import Sylvanite.Proof.Math.Quantum.ChainSound
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Proof.Math.Protocol.Final
/-! Online extraction for the client proof of each suite. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum
variable {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  (RY : Y → Type)

noncomputable def cm384 (cv T n : ℕ) : ℝ≥0∞ := cmOf Digest cv T n

namespace ClientCfg
open Client
variable {P : Params} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
  (H : Hashes P) {ψ a zk : ℕ}

theorem Ok.qext_sound (ok : c.Ok) (hn : c.Norms num(level)) (pk : c.Picks)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk) :
    (ok.qext R₂ RY H hn h.thr pk).Sound (fun st K w => w.Short K st.h st.ct)
      (dl192 (2 * (c.μ + 3) + 1) c.cv) (cm384 c.cv) := by
  classical
  have h₂ : 2 / (Fintype.card K : ℝ≥0∞) ≤ (2 ^ num(level))⁻¹ := by
    rw [NumA.card_K c.basis]; simpa only [Nat.cast_ofNat, Nat.cast_pow] using div_le_inv_of_nat h.ext
  refine Iop.toSys_qext (P := (c.tail H).iop) (TailA.rbr _ ok.wf (ok.sound hn) h.thr)
    (ok.wf (H := H)).pos (fun i _ => ?_) h.epsQuery_le _ _ (fun _ _ _ => of_decide_eq_true)
    fun _ _ _ h => decide_eq_true h
  rcases i with _ | _ | _ | i
  · rw [TailA.eps, ZMod.card]; exact h.epsDeg_le
  · exact le_rfl
  · refine le_trans ?_ h₂
    rw [TailA.eps, ← one_div]; gcongr; norm_num
  · exact h₂

theorem Ok.qext_fine (ok : c.Ok) (hn : c.Norms num(level)) (pk : c.Picks)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk) :
    (ok.qext R₂ RY H hn h.thr pk).Fine hot (2 * (c.μ + 3) + 1)
      (dlAt Digest Digest (2 ^ num(level))⁻¹ (2 * (c.μ + 3) + 1) c.cv) (cm384 c.cv) := by
  classical
  have h₂ : 2 / (Fintype.card K : ℝ≥0∞) ≤ (2 ^ num(level))⁻¹ := by
    rw [NumA.card_K c.basis]; simpa only [Nat.cast_ofNat, Nat.cast_pow] using div_le_inv_of_nat h.ext
  refine Iop.toSys_fine (P := (c.tail H).iop) (TailA.rbr _ ok.wf (ok.sound hn) h.thr)
    (ok.wf (H := H)).pos (fun i _ => ?_) h.epsQuery_le _ _ fun _ _ _ h => decide_eq_true h
  rcases i with _ | _ | _ | i
  · rw [TailA.eps, ZMod.card]; exact h.epsDeg_le
  · exact le_rfl
  · refine le_trans ?_ h₂
    rw [TailA.eps, ← one_div]; gcongr; norm_num
  · exact h₂

end ClientCfg

/-! ### Closed forms -/

theorem cm384_eq (cv T n : ℕ) : cm384 cv T n = (T + cv * n : ℕ) * (8 * rt (2 * n / 2 ^ num(digestBits))) := by
  rw [cm384, cmOf, ClientCfg.card_digest, div_eq_mul_inv]

theorem dl192_eq (cc cv T n : ℕ) : dl192 cc cv T n =
    (4 * T + cc * n : ℕ) * rt (2 * ((2 ^ num(level))⁻¹ + (3 * T + (cc + cv) * n : ℕ) / 2 ^ num(digestBits))) +
    (2 * T + cv * n : ℕ) * rt (2 * ((3 * (3 * T + (cc + cv) * n) + 2 : ℕ) / 2 ^ num(digestBits))) := by
  rw [dl192, dlOf, mC, mH, ClientCfg.card_digest]

end Sylvanite.Nizk

namespace Sylvanite.Consts
open Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {a ψ zk : ℕ} {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂]
  [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] (RY : Y → Type)

theorem qext_sound (hc : c.Ok) (hn : c.Norms num(level)) (pk : c.Picks)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk) :
    ProofSys.QExt.Sound (P := (C.full c k).cl) (hc.qext R₂ RY C.hashes hn h.thr pk) (C.full c k).RelCl
      (dl192 (2 * (c.μ + 3) + 1) c.cv) (cm384 c.cv) := hc.qext_sound R₂ RY _ hn pk h

theorem qext_fine (hc : c.Ok) (hn : c.Norms num(level)) (pk : c.Picks)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a num(level) c.e c.μ zk) :
    ProofSys.QExt.Fine (P := (C.full c k).cl) (hc.qext R₂ RY C.hashes hn h.thr pk) hot
      (2 * (c.μ + 3) + 1) (dlAt Digest Digest (2 ^ num(level))⁻¹ (2 * (c.μ + 3) + 1) c.cv) (cm384 c.cv) :=
  hc.qext_fine R₂ RY _ hn pk h

end Sylvanite.Consts

namespace Sylvanite.Suites
open Nizk
variable {Q₂ Y : Type} (R₂ : Q₂ → Type) [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  (RY : Y → Type)

protected theorem _root_.Sylvanite.SuiteId.qextSound (s : SuiteId) (pk : s.cl.Picks) :
    ProofSys.QExt.Sound (P := s.suite.cl) (s.clOk.qext R₂ RY _ s.clNorms s.numA.thr pk)
      s.suite.RelCl
      (dl192 (2 * (s.cl.μ + 3) + 1) s.cl.cv) (cm384 s.cl.cv) :=
  s.C.qext_sound R₂ RY s.clOk _ pk s.numA

end Sylvanite.Suites
