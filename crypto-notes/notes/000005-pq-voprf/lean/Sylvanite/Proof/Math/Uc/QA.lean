import Sylvanite.Proof.Math.Uc.QIdeal
import Sylvanite.Proof.Math.Uc.QCost
import Sylvanite.Proof.Math.Uc.QRealEnds
import Sylvanite.Proof.Math.Uc.QRealSwap
import Sylvanite.Proof.Math.Uc.QRealWrap
import Sylvanite.Proof.Math.Uc.QRealKeys
import Sylvanite.Proof.Math.Uc.QRealCoins
import Sylvanite.Proof.Math.Uc.QGlue
/-!
The statistical cores `Cores` for simulation under honest keys, and the error `realErr` on the real side without the
two named terms.
-/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model Quantum
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  {εS : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞} {εZ : ℕ → ℕ → ℕ → ℝ≥0∞} {εK εD : ℕ → ℕ → ℝ≥0∞} {εF ε ε' : ℝ≥0∞}

variable (S C L M εS εZ εK εD εF ε ε') in
/-- The statistical cores. -/
structure Cores : Prop where
  sim : SimFull S C M εS
  zero : S.ZeroCore M L εZ
  key : ∃ good, S.KeyCore M good εK
  kdf : S.KdfCore M εD
  fresh : S.FreshCore M εF
  entropy : EntropyCore S C ε ε'

variable (O cKey cLoad cBlind cEval cFin cVal εS εZ εK εD εF ε ε') in
/-- The error on the real side, without the two named terms. -/
noncomputable def realErr (n qH u qU qE qV qL qS qF : ℕ) : ℝ≥0∞ :=
  let t := tDummy n cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF
  2 * εS (tMid n cKey cLoad cEval cVal qH u qU qE qV qL qS qF) qL qS qF + εK t (qL + u) +
    εZ t u ((qS + qF) * n) + (εD t u + u ^ 2 * εF) + qS * ((qS + qE : ℕ) * ε + ε') +
    (qS * n * (qV + qF * n) : ℕ) / (Fintype.card O : ℝ≥0∞)

end Sylvanite.Final.Uc.Wrap
