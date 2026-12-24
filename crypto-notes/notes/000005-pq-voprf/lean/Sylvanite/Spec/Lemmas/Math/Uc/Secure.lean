import Sylvanite.Spec.Uc.Data
import Sylvanite.Spec.Lemmas.Math.Uc.IdealTools
import Sylvanite.Spec.Math.Uc.Ghost
import Sylvanite.Spec.Lemmas.Math.Uc.BindMain
import Sylvanite.Spec.Lemmas.Math.Uc.ClientSuites
import Sylvanite.Spec.Math.Uc.JkxSuites
import Sylvanite.Spec.Math.Final.SecureSuites
/-! The structure `Supplies`: the conditions that a suite supplies for a setting. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Scheme Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} {n : Numbers}

variable (T setup n) in
/-- What a suite supplies. -/
structure Supplies : Prop where
  std : Std T
  prime : 2 ^ num(fpBits) ≤ P.p
  main : P.nMain ≤ 32
  clients : ClientCores T n.b
  bind : BindCore (lazyAux T) Bind.bindBound
  entropy : EntropyCore (Q := Bytes) (A := Block) (T.S₀.lower (lazyRead T.β)) (T.X₀.lower (lazyRead T.β))
    (2 ^ num(digestBits - 5))⁻¹ (2 ^ 126)⁻¹
  secure : (T.data setup).LazySecure n

end Sylvanite.Final.Uc
