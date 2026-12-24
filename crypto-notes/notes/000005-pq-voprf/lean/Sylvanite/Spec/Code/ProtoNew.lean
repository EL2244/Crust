import Meta.Num
import Sylvanite.Spec.Code.ProtoDefs
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
/-! What `Ctx::new` needs of a suite beyond `Agrees`: `clientSmall` for the client proof's constants, and `NewOk`. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl
open Params Suites

/-- The client proof's constants are small enough for `params_a` to return. -/
def clientSmall (s : params.Suite) : Prop :=
  s.client.k.val ≤ 2 ^ 16 ∧ s.client.ell.val ≤ 2 ^ 16 ∧ s.client.rows.val ≤ 2 ^ 16 ∧
  s.client.log_d.val ≤ 20 ∧ 1 ≤ s.e.val ∧ s.e.val ≤ 8 ∧ s.beta.val < s.q.val ∧ s.prim.val < s.q.val

instance (s : params.Suite) : Decidable (clientSmall s) := by unfold clientSmall; infer_instance

variable {s : params.Suite} {P : Params} {C : Consts P}

/-- What `Ctx::new` needs beyond `Agrees`. -/
structure NewOk (s : params.Suite) {P : Params} (C : Consts P) : Prop where
  client : clientSmall s
  q : QOk P.q
  qb : 2 ^ (C.qb - 1) ≤ P.q ∧ P.q < 2 ^ C.qb
  psi : (s.prim.val : ZMod P.q) ^ ((P.q - 1) / (2 * P.N)) = C.ψ
  pok : POk num(limbs) P.p
  p : wordsVal params_prf.PRF_P.val = P.p ∧ 2 ≤ P.p % 2 ^ 64 ∧ P.p ≤ 256 ^ num(fpBytes)
  d : P.d ≤ 256
  l1 : Neg.l1 P.t ≤ 2 ^ 14
  t : ∀ i : Fin P.d, s.t.val[i.val]!.val = Neg.coeff P.t i
  y0 : (wordsVal (if s.d = 256#usize then params_prf.Y0_256 else params_prf.Y0_64).val : P.F) = P.y0
  tp0 : (wordsVal (if s.d = 256#usize then params_prf.TP0_256 else params_prf.TP0_64).val : P.F) =
    (Neg.seq P.t' 0 : ℤ)

end Sylvanite.Impl
