import Sylvanite.Proof.Math.Uc.QMixLowers
import Sylvanite.Proof.Math.Uc.QMixRightInst
/-! The names of outputs, and key validation under oracles that agree on the queries that pass. -/
namespace Sylvanite.Final.Uc.Mix
open Quantum Bridge Nizk QF Suite Seeding
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} (T : Final.Setting C (Nz C c k)) {α : Type}
  {M : Reg Bytes} (V : Eng C c k RR M) [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] (blank : Digest)

theorem naming_nameAt (hW : T.W.Inj) (hp : P.p ≤ 256 ^ num(fpBytes)) : Naming T (nameAt T.W) := fun kid δ t x =>
  Function.partialInv_left (siteOf_inj hW hp) (kid, δ, t, x)

theorem validate_congr {G G' : ∀ q, (C.seeding (Nz C c k)).R q} (h : ∀ q, QPrf.passed C _ q → G q = G' q) (b) :
    ((C.seeding (Nz C c k)).wValidate T.W b).eval G = ((C.seeding (Nz C c k)).wValidate T.W b).eval G' := by
  classical
  exact deaf_of_cost (p := fun q => ¬ QPrf.passed C _ q) ((pass_validate T b).mono_weight fun q => by
    by_cases e : QPrf.passed C _ q <;> simp [wPass, e]) _ _ fun q e => h q (not_not.1 e)

end Sylvanite.Final.Uc.Mix
