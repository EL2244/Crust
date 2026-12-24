import Sylvanite.Spec.Math.Leak.Laws
import Sylvanite.Spec.Lemmas.Math.Final.Kdf
import Sylvanite.Spec.Leak.RedKey
import Sylvanite.Spec.Math.Quantum.QServers
/-! `Setting.qguessL`: the guessing adversary on one key, for quantum adversaries that see the leakage of the code. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

noncomputable abbrev Setting.qguessL (T : Setting C N) (L : N.Shows) (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans Leak.Shown) Forgery) : OneAdv (T.qmodel M) Leak.Shown :=
  Leak.guessOne L T.W T.Good T.β u A

end Sylvanite.Final
