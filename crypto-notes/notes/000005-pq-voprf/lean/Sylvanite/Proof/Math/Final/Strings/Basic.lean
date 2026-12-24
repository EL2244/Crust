import Sylvanite.Spec.Final.Scheme
import Sylvanite.Spec.Encode
import Sylvanite.Spec.Hash
import Sylvanite.Spec.Lemmas.Math.Quantum.Defs
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Proof.Math.Final.Basic
/-!
Answers `Strings.RS` of a hash function on strings, and `Scheme.CorrectAt`: correctness of a scheme under a fixed hash
function and key.
-/
namespace Sylvanite
open _root_.Sylvanite.Comp hiding pure

namespace Opt
variable {Q : Type} {R : Q → Type} {α : Type}
@[simp] theorem run_pure (a : α) : (pure a : OptionT (Comp Q R) α).run = .pure (some a) := rfl
@[simp] theorem run_mk (c : Comp Q R (Option α)) : (OptionT.mk c).run = c := rfl
end Opt

namespace Final
abbrev Strings.RS : Bytes → Type := fun _ => Block

theorem Strings.encD_len (d : Digest) : (encD d).length = num(digestBytes) := by
  simp [encD, Hash.bytes, List.ofFn_succ, Fips202.bytesOfLane]

/-- Under `H`, Blind returns only on `nOut` inputs, and if it returns and Evaluate has a value at every input,
the server answers and Finalize returns these values. -/
def Scheme.CorrectAt {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) (sk : S.SK) (ck : S.CK) : Prop :=
  ∀ t xs l req st, May H (S.blind ck t xs) (l, some (req, st)) → xs.length = S.nOut ∧
    ∀ val : Bytes → Bytes, (∀ x ∈ xs, ∃ l, Gives H (S.evaluate sk t x) (l, some (val x))) →
      ∀ o, May H (S.blindEval sk t req) o → ∃ resp, o.2 = some resp ∧
        ∀ o', May H (S.finalize st resp) o' → o'.1.2 = some (xs.map val)

end Final
end Sylvanite
