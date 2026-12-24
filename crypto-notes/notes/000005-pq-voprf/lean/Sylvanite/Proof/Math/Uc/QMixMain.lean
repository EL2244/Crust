import Sylvanite.Proof.Math.Uc.QMixNum
import Sylvanite.Proof.Math.Uc.QMixGlobal
import Sylvanite.Proof.Math.Uc.QMixFitted
import Sylvanite.Proof.Math.Uc.QMixAlt
/-! What the steps for keys of the adversary need of a suite, `MixHyp`, and a query bound for validating a public key. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge Consts Nizk Quantum Wrap Suite QF
variable {P : Params} {C : Consts P} {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F]
  {c : ClientCfg P F} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (κ : T.PrfKit) (ok : c.Ok)
  {M : Reg Bytes} {α : Type}

variable (T) in
/-- What the steps for keys of the adversary need of a suite. -/
structure MixHyp (b : ℕ) : Prop where
  first : KeysFirst T
  two : ∃ u₂, OneClose T ok u₂ ∧ 4 * u₂ * 2 ^ b ≤ 2 ^ 116
  view : ∃ ε ≤ 1 / 2 ^ b, (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) T.Good ε
  lowers : Mix.Lowers T (lazyRead T.β)
  inj : T.W.Inj
  hop : Hop (KR C c k) T.W T.Good (picks T.β)
  nums : P.blindTries = 32 ∧ T.cKey ≤ 2 ^ 41 ∧ T.cLoad + T.cEval ≤ 2 ^ 10 ∧ k.cv ≤ 500 ∧ P.e ≤ 2 ^ 10

theorem qb_validate (h : T.cvk ≤ 500) (pk) :
    ((C.seeding (proofs C.hashes c k)).wValidate T.W pk).QBound (2 ^ 9) :=
  ((Weigh.validate_cost (a := 1) (b := 1) T.W T.costPk pk).mono_weight (by
    rintro (((_ | _ | _ | _ | _ | _) | _) | _) <;> exact le_rfl)).mono (by omega)

end Sylvanite.Final.Uc
