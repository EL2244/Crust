import Sylvanite.Spec.Lemmas.Math.Final.Core
import Sylvanite.Spec.Final.Lazy
import Sylvanite.Spec.Math.Protocol.WireTheorems
/-! `LazySizes`: bounds on the parameters that all suites meet. -/
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Suite Seeding Nizk Bridge Hash Consts

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

variable (C c k) in
/-- Bounds that all suites meet. -/
structure LazySizes : Prop where
  kB : k.B ≤ 2 ^ 27
  cB : c.B ≤ 2 ^ 18
  B : C.B ≤ 2 ^ 20
  n : P.n * P.n ≤ 81
  G : P.G ≤ 4
  main : P.nMain ≤ 31
  tries : P.blindTries ≤ 32 ∧ P.keyTries ≤ 256
  cl : 2 ^ c.logN ≤ 2 ^ 14 ∧ c.μ ≤ 9 ∧ c.l * (c.logN + 1) ≤ 500
  pk : 2 ^ k.logD ≤ 2 ^ 16 ∧ k.l * (k.logD + 1) ≤ 500

end Sylvanite.Final
