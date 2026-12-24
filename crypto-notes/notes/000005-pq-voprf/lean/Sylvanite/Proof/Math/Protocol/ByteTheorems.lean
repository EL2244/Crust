import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Protocol.Theorems
import Sylvanite.Proof.Math.Protocol.Bytes.Main
import Sylvanite.Proof.Math.Protocol.Bytes.Popriv1
/-!
Correctness for each suite with one random oracle on byte strings and coins derived from seeds, and the chance
`epsCoins` that a prover's coin sampler fails.
-/
open ENNReal
namespace Sylvanite.Suites
open Nizk Suite Consts Seeding

/-- The chance that a prover's coin sampler fails. -/
noncomputable abbrev epsCoins : ℝ≥0∞ := (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹

/-- **Correctness**, for every hash function: if KeyGen and Blind return and direct evaluation is
defined on the inputs, the honest reply is accepted and gives the values of direct evaluation. -/
protected theorem _root_.Sylvanite.SuiteId.correct (s : SuiteId) {H : ∀ q, s.seeded.R q} {seed i sk}
    (hk : (s.seeded.keyGen seed).val H = some (some (i, sk))) {tag inputs rnd req st}
    (hb : (s.seeded.blind ⟨sk.kid, sk.full⟩ tag inputs rnd).val H = some (some (req, st)))
    (hd : ∀ j, (s.seeded.lift (s.suite.direct sk tag (inputs j))).val H ≠ some none) :
    (s.seeded.lift (s.suite.checkKey sk.pk sk.π)).val H = some (some ⟨sk.kid, sk.full⟩) ∧
    ∃ resp out, (s.seeded.lift (s.suite.evaluate sk tag req)).val H = some (some resp) ∧
      (s.seeded.lift (s.suite.finalize st resp)).val H = some (some out) ∧
      ∀ j, (s.seeded.lift (s.suite.direct sk tag (inputs j))).val H = some (some (out j)) :=
  ⟨full_checkKey s.keyOk hk, full_correct s.clOk s.noWrap s.bounded hk hb hd⟩

end Sylvanite.Suites
