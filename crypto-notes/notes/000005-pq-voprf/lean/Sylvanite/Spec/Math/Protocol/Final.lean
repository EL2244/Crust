import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Math.Oracle.Bets
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Math.Oracle.Tape
import Sylvanite.Spec.Lemmas.Math.Protocol.Client.Session
import Sylvanite.Spec.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Spec.Math.Privacy.Concrete
import Sylvanite.Spec.Math.Nizk.First
/-!
What the client theorems ask of a suite, the errors of the proof systems, and the data of the reductions for the
specification's samplers and proof systems.
-/
open ENNReal Matrix
namespace Sylvanite
open Nizk Sample

/-- What the client theorems ask of a suite. -/
structure Suite.ClientHyp (S : Suite) (X : S.cl.Sim) (Good : S.P.PkWit → Prop) (cp cvk : ℕ)
    (δ εpk : ℕ → ℝ≥0∞) (ε₁ ε₂ εx εT : ℝ≥0∞) : Prop where
  clCosts : ∃ cv, S.cl.Costs cp cv
  pkCosts : ∃ cpk, S.pk.Costs cpk cvk
  zk : X.ZK (fun _ _ _ => True) cp δ
  view : S.ViewHides X Good ε₁
  short : S.ShortWhp ε₂
  extracts : ∃ ext, S.pk.Extracts (S.RelPk Good) ext εpk
  spread : S.H.Spread εx εT

/-- Extraction error of both proof systems after `T` queries. -/
noncomputable def epsExt (T : ℕ) : ℝ≥0∞ := T * ((2 : ℝ≥0∞) ^ num(level))⁻¹ + 3 * T ^ 2 / 2 ^ num(digestBits)
/-- Simulation error of the client proof. -/
noncomputable def epsZkCl (zk T : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ zk)⁻¹ + (4 * T + 3 : ℕ) / 2 ^ num(digestBits)
namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {a : ℕ}

/-- Queries of the key proof's prover and verifier. -/
def _root_.Sylvanite.Nizk.KeyCfg.cp (k : KeyCfg P) : ℕ := 2 * 2 ^ k.logD + 6 + 2 ^ 32 + 1
def _root_.Sylvanite.Nizk.KeyCfg.cv (k : KeyCfg P) : ℕ := 6 + k.l * (k.logD + 1) + 3

/-- The simulator's law for `z`: a Gaussian of the mask's width, modulo `q`. -/
noncomputable def simZ (hk : k.Ok num(level) a) : PMF (KeyCfg.sim hk C.hashes).Z :=
  (Math.Renyi.mask (Fin k.J) (width C.ladG)).map fun z (i : Fin k.J) => (z i : ZMod P.q)

/-- The data of the reductions for adversary `A`; `DL` samples the tables left by failed attempts. -/
noncomputable def setup (_ : c.Ok) (_ : c.Norms num(level)) (hk : k.Ok num(level) a)
    (A : (C.full c k).OmuAdv) (DL : PMF (C.full c k).Logs) : (C.full c k).Setup :=
  ⟨A, c.extFirst, KeyCfg.sim hk C.hashes, C.simZ hk, C.fullResample c k, DL⟩

end Consts

end Sylvanite
