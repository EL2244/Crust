import Sylvanite.Spec.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Proof.Math.Nizk.ClientNum
import Sylvanite.Proof.Math.Protocol.Bytes.FactsCorrect
import Sylvanite.Proof.Math.Protocol.Bytes.FactsExpand
import Sylvanite.Proof.Math.Protocol.ConcreteLaws
import Sylvanite.Proof.Math.Nizk.Key
/-!
For the full suite with the proof systems of SPEC 7 and 8: seed expansion is uniform, KeyGen's keys are accepted, and
the protocol is correct.
-/
open ENNReal PMF
namespace Sylvanite.Consts
open Nizk
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  (c : ClientCfg P K) (k : KeyCfg P)

variable {C c k} {lam a : ℕ}

theorem full_expands (hq : P.q ≤ 2 ^ C.qb) (hb : C.qb ≤ 64) (hB : P.N * 256 ≤ 17 * C.B) :
    (C.full c k).ExpandsUniformly (C.fullResample c k) := C.expandsUniformly _ hq hb hB

variable {H : ∀ q, (C.seeded c k).R q}

theorem full_checkKey (hk : k.Ok lam a) {seed i sk}
    (h : ((C.seeded c k).keyGen seed).val H = some (some (i, sk))) :
    ((C.seeded c k).lift ((C.full c k).checkKey sk.pk sk.π)).val H = some (some ⟨sk.kid, sk.full⟩) :=
  Seeding.checkKey_keyGen (C.full_supported c k) (KeyCfg.sys_complete hk C.hashes)
    (KeyCfg.sys_costs hk C.hashes).det h

theorem full_correct (hc : c.Ok) (hN : P.NoWrap) {wMax βMax : ℕ}
    (hB : (C.full c k).Bounded wMax βMax) {seed i sk}
    (hk : ((C.seeded c k).keyGen seed).val H = some (some (i, sk))) {tag inputs rnd req st}
    (hb : ((C.seeded c k).blind ⟨sk.kid, sk.full⟩ tag inputs rnd).val H = some (some (req, st)))
    (hd : ∀ j, ((C.seeded c k).lift ((C.full c k).direct sk tag (inputs j))).val H ≠ some none) :
    ∃ resp out, ((C.seeded c k).lift ((C.full c k).evaluate sk tag req)).val H = some (some resp) ∧
      ((C.seeded c k).lift ((C.full c k).finalize st resp)).val H = some (some out) ∧
      ∀ j, ((C.seeded c k).lift ((C.full c k).direct sk tag (inputs j))).val H
        = some (some (out j)) :=
  Seeding.correct (C.full_supported c k) hN hB hc.complete (hc.costs (H := C.hashes)).det hk hb hd

end Sylvanite.Consts
