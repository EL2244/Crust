import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ZkSys
import Sylvanite.Proof.Math.Nizk.ClientSuites
import Sylvanite.Spec.Lemmas.Math.Nizk.KeySuites
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Proof.Math.PkCert.SuiteTables
/-! Quantum zero knowledge of the client and key proofs of each suite. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum Suites

/-- The part of the simulation error that depends on the number of calls. -/
noncomputable def epsQzk (T : ℕ) : ℝ≥0∞ := T / 2 ^ 1198 + 5 * rt (T + 1 : ℕ) / 2 ^ num(digestBits / 2 - 16)

theorem rt_inv_pow (k : ℕ) : rt ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ = (2 ^ k)⁻¹ := by
  rw [pow_mul', ENNReal.inv_pow, rt_of_sq]

theorem hidden_term {q m : ℕ} (h : 2 ^ 2400 ≤ q ^ m) (T : ℕ) :
    4 * T * rt ((q : ℝ≥0∞) ^ m)⁻¹ ≤ T / 2 ^ 1198 := by
  have := (rt_mono (inv_pow_le h)).trans_eq (rt_inv_pow 1200)
  refine (mul_le_mul_right this _).trans_eq ?_
  rw [show (2 : ℝ≥0∞) ^ 1200 = 4 * 2 ^ 1198 by rw [show 1200 = 2 + 1198 from rfl, pow_add]; norm_num,
    ENNReal.mul_inv (by simp) (by simp), div_eq_mul_inv, mul_comm 4, mul_assoc, ← mul_assoc 4,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem fresh_term {n : ℕ} (h : 16 * n ≤ 25 * 2 ^ 32) (T : ℕ) :
    4 * rt (n * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ * T) ≤ 5 * rt T / 2 ^ num(digestBits / 2 - 16) := by
  have h1 : 4 * rt n ≤ 5 * 2 ^ 16 := by
    rw [← rt_sq_mul]
    refine rt_le_of_le_sq ?_
    exact_mod_cast (show 4 ^ 2 * n ≤ (5 * 2 ^ 16) ^ 2 by omega)
  rw [rt_mul, rt_mul, rt_inv_pow num(digestBits / 2), ← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_left (mul_le_mul_left h1 _) _).trans_eq ?_
  rw [show (2 : ℝ≥0∞) ^ num(digestBits / 2) = 2 ^ 16 * 2 ^ num(digestBits / 2 - 16) from pow_add 2 16 num(digestBits / 2 - 16),
    ENNReal.mul_inv (by simp) (by simp), mul_assoc 5, ← mul_assoc (2 ^ 16),
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, div_eq_mul_inv]
  ring

theorem _root_.Sylvanite.ProofSys.Sim.QZK.mono {St Ctx Wit : Type} {P : ProofSys St Ctx Wit}
    {X : P.Sim} {code : X.Code} {Hon cp δ δ'} (h : X.QZK code Hon cp δ) (hδ : ∀ T, δ T ≤ δ' T) :
    X.QZK code Hon cp δ' :=
  ⟨h.run, h.cost, fun st ctx w m hw M T L ψ hψ α D hD g hg =>
    have := h.close st ctx w m hw M T L ψ hψ α D hD g hg
    ⟨this.1.trans (by gcongr; exact hδ T), this.2.trans (by gcongr; exact hδ T)⟩⟩

namespace ClientCfg
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] {c : ClientCfg P K}
  {H : Hashes P} {ψ a lam zk : ℕ}

/-- The simulator as a program. -/
noncomputable def Ok.code (ok : c.Ok) : (ok.sim (H := H)).Code := ok.hvzk.sysCode Digest _

theorem Ok.qzk_num (ok : c.Ok)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk)
    (hp : 2 ^ 2400 ≤ P.q ^ c.nr) (hn : 16 * (2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32) ≤ 25 * 2 ^ 32) :
    (ok.sim (H := H)).QZK ok.code (fun _ _ _ => True) c.cp
      fun T => ((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T := by
  refine ((ok.hvzk (H := H)).sysSim_qzk (D := Digest) (tab := fun _ _ => c.tab)
    (Hon := fun _ _ _ => True) (by change 2 ≤ c.μ + 3; omega) (ok.wf (H := H)).pos ok.l_le
    (fun _ _ _ _ _ => trivial) (pr := (2 ^ num(digestBits))⁻¹) (by rw [ZMod.card]; exact h.fresh_le)
    (by rw [KeyCfg.card_digest])).mono fun T => ?_
  rw [add_assoc, ZMod.card]
  refine add_le_add (le_trans ?_ (h.zk_le c.basis))
    (add_le_add (hidden_term hp T) (fresh_term hn _))
  gcongr
  exacts [le_rfl, Nat.sub_le _ _]

end ClientCfg

namespace KeyCfg
variable {P : Params} {c : KeyCfg P} {lam a : ℕ} (ok : c.Ok lam a) (H : Hashes P)

/-- The simulator as a program. -/
noncomputable def code : (sim ok H).Code := (TailB.hvzk (ok.wf H)).sysCode Digest _

theorem sim_qzk (hp : 2 ^ 2400 ≤ P.q ^ c.nr)
    (hn : 16 * (2 * 2 ^ c.logD + 6 + 2 ^ 32) ≤ 25 * 2 ^ 32) :
    (sim ok H).QZK (code ok H) (c.Hon H) (2 * 2 ^ c.logD + 6 + 2 ^ 32 + 1) epsQzk := by
  refine ((TailB.hvzk (ok.wf H)).sysSim_qzk (D := Digest) (tab := fun _ _ => c.table)
    (by show 2 ≤ 3; omega) (ok.wf H).pos ok.l_le (ok.hon H) (pr := (2 ^ num(digestBits))⁻¹)
    (by rw [ZMod.card]; exact ok.num.fresh_le) (by rw [card_digest])).mono fun T => ?_
  rw [zero_add, ZMod.card]
  exact add_le_add (hidden_term hp T) (fresh_term hn _)

theorem sim_zkFirst (hp : 2 ^ 2400 ≤ P.q ^ c.nr) :
    (sim ok H).ZKFirst (c.Hon H) fun T₀ T => (2 * T₀ + 2) / 2 ^ num(digestBits) + T / 2 ^ 1198 := by
  have h := (TailB.hvzk (ok.wf H)).sysSim_zkFirst (D := Digest) (tab := fun _ _ => c.table)
    (by show 2 ≤ 3; omega) (ok.wf H).pos (ok.hon H)
  refine ⟨fun st ctx w m hw T₀ T L hL M D hD => Sampler.Close.mono
    (h.close st ctx w m hw T₀ T L hL M D hD) ?_⟩
  have e := card_digest
  rw [e, ZMod.card, zero_add]
  refine add_le_add ((mul_le_mul' le_rfl (add_le_add ok.num.fresh_le le_rfl)).trans_eq ?_)
    (hidden_term hp T)
  rw [div_eq_mul_inv]; push_cast; ring

end KeyCfg

protected theorem _root_.Sylvanite.SuiteId.cl_qzk (s : SuiteId) (H : Hashes s.P) : (s.clOk.sim (H := H)).QZK s.clOk.code
    (fun _ _ _ => True) s.cl.cp fun T => ((2 : ℝ≥0∞) ^ s.zk)⁻¹ + epsQzk T :=
  s.clOk.qzk_num s.numA (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.pk_qzk (s : SuiteId) (H : Hashes s.P) : (KeyCfg.sim s.keyOk H).QZK
    (KeyCfg.code s.keyOk H) (s.key.Hon H) (2 * 2 ^ s.key.logD + 6 + 2 ^ 32 + 1) epsQzk :=
  KeyCfg.sim_qzk s.keyOk H (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)

protected theorem _root_.Sylvanite.SuiteId.pk_zkFirst (s : SuiteId) (H : Hashes s.P) : (KeyCfg.sim s.keyOk H).ZKFirst
    (s.key.Hon H) fun T₀ T => (2 * T₀ + 2) / 2 ^ num(digestBits) + T / 2 ^ 1198 :=
  KeyCfg.sim_zkFirst s.keyOk H (by cases s <;> decide +kernel)

end Sylvanite.Nizk
