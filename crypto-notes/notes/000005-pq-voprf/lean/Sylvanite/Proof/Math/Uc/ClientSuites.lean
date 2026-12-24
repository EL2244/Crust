import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Uc.ClientSuites
import Sylvanite.Proof.Math.Uc.ClientInst
import Sylvanite.Proof.Math.Final.ClientSetting
import Sylvanite.Proof.Math.Final.SimSuites
import Sylvanite.Proof.Math.Final.SimDev
import Sylvanite.Proof.Math.Final.KeyRom
/-! `SimFull` and `DevFull` for the suites, under any lowering that agrees with the bridge. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Final.Setting C N)

/-- The hash calls of all parties in the client games. -/
abbrev tClient := tCli (2 ^ 10) (2 ^ 38) (2 ^ 8)

noncomputable def simFullErr (b qH qL qS qF : ℕ) : ℝ≥0∞ :=
  qS * (2 ^ b)⁻¹ + (2 * tClient qH qL qS qF / 2 ^ num(level) + (tClient qH qL qS qF : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits - 5)) +
    2 * (2 * (tClient qH qL qS qF + 7 : ℕ) ^ 2 / 2 ^ num(digestBits))

noncomputable def devFullErr (b : ℕ) (lim : ℕ∞) (qH qL qS qF : ℕ) : ℝ≥0∞ :=
  (min lim qF).toNat * (2 ^ b)⁻¹ + 2 * (tClient qH qL qS qF + (min lim qF).toNat : ℕ) ^ 2 / 2 ^ num(digestBits)

theorem clientCores (hL : T.Lens) {cKey cE cF b : ℕ}
    (hC : T.sch.Costs T.sim cKey (2 ^ 9) (2 ^ 38) cE cF 3) (hs : T.sch.SimCore T.sim T.model (simErr b))
    (hk : T.sch.KeyCore T.model (fun _ _ => pure true)
      fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits))
    (n : cF + P.nMain * 3 ≤ 2 ^ 8 ∧ P.nMain * (2 ^ 9 + 3) ≤ 2 ^ 16) : ClientCores T b := by
  refine T.closed hL hC hs hk ⟨by norm_num, le_rfl, n.1, n.2⟩ (fun qH qL qS qF n h => ?_)
    fun qH qL n h => by gcongr
  have : simT qH qL qS qF ≤ n := by unfold simT; omega
  rw [simErr, add_assoc, div_eq_mul_inv]
  gcongr

variable {T} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}
  (hι : ∀ O, Agrees T.lst (echo T.W T.Good) ι O (T.ext O))
include hι

theorem ClientCores.simFull {b} (c : ClientCores T b) :
    SimFull (T.sch.lower ι) (T.sim.lower ι) (simFullErr b) :=
  simFull_closed (fun O => (hι O).same T) c

theorem ClientCores.devFull {b e} (c : ClientCores T b) (d : T.sch.DevCore T.sim T.model
    fun lim qH _ _ qF => lim / 2 ^ e + 2 * (lim + qH + qF : ℕ) ^ 2 / 2 ^ num(digestBits)) (lim) :
    DevFull (T.sch.lower ι) (T.sim.lower ι) lim (devFullErr e lim) :=
  devFull_closed (fd := fun n => 2 * (n : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits)) (fun O => (hι O).same T) c
    ⟨_, d, fun n qH qL qS qF m h => by
      have : n + qH + qF ≤ m := by omega
      rw [div_eq_mul_inv]; dsimp only; gcongr⟩ lim

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Final.Uc Bridge

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.ucClientCores (s : SuiteId) : ClientCores s.setting s.simBits :=
  clientCores _ s.lens s.costs s.simCore s.bindCore (by cases s <;> decide +kernel)

end Sylvanite.Suites
