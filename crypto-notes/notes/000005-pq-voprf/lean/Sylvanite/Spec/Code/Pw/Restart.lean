import Sylvanite.Spec.Code.Pw.Suites
import Sylvanite.Spec.Lemmas.Code.Pw.Refs
/-! The setting with the library's hash code and the shapes that refs.rs gives to references, for one suite. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code

/-- The setting with the library's hash code and the shapes of refs.rs, for a deployment with the one suite `id`. -/
noncomputable def Given.code (id : U8) (twice : Bool) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
    (short : ∀ k s y, (hard k s y).length < 2 ^ 20) : Given where
  hs := shipped
  twice := twice
  hard := hard
  short := short
  shape k := if k.head? = some id.bv then (slice k).bind fun s => (value (refs.lengths s)).join else none
  resp k x h := by
    split at h
    · obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o, e, ho, -⟩ := WP.spec_imp_exists (lengths_spec s)
      rw [e, value_ok] at h
      exact (ho x h).1
    · cases h

end Sylvanite.Impl.Pw
