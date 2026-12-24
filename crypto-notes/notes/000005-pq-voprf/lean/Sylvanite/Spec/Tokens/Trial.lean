import Sylvanite.Spec.Tokens.Shipped
import Sylvanite.Spec.Tokens.Visit
import Sylvanite.Spec.RandomFn
/-! Correctness for the code. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Code Served

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (D : Data C N) (id : U8) (k : Kind)

/-- KeyGen, a refill, then as many visits as a request gives tokens, from empty records and a store opened on an empty disk,
in the setting `scene ref`, where `ref` is the new key's reference. -/
noncomputable def trial {O} [Hashing O] (twice : Bool) (how : Restart)
    (scene : Tok.Bytes → Visit.Scene) : PMF Bool :=
  let S := (apiCalls id twice).scheme D.spec
  S.seed.bind fun s => ((S.keyGen s).eval O).bind fun o => o.2.elim (PMF.pure false) fun x =>
    match toVec x.2, (holdPlain id twice D.spec).eval x.1, Store.empty.restart how with
    | some pk, some ek, some st =>
      Visit.visits Impl.Scheme.plain Impl.Scheme.plain (scene (S.ref x.1)) x.1 ek pk k.outputs st true fun _ => .new _
    | _, _, _ => PMF.pure false

/-- With a random hash function, honest visits fail with probability at most `ε`. At the suites the integrand lies below a
measurable function with the same bound (`Means.visits_bound`), so its own measurability plays no part. -/
def Visits (ε : ℝ≥0∞) : Prop :=
  ∀ twice (how : Restart) (scene : Tok.Bytes → Visit.Scene), how.last = [] →
    (∀ O ref, Entry.WF ⟨k.value, ref, 0, 1⟩ → letI := Hashing.oracle O; Visit.Agree (scene ref) k ref) →
    let μ := randomFn (Bridge.RB Tok.Bytes Block)
    ∫⁻ O, (letI := Hashing.oracle O; trial D id k twice how scene false) ∂μ ≤ ε

end Sylvanite.Impl.Tok
