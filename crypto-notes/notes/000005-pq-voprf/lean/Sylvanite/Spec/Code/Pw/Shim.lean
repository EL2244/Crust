import Sylvanite.Spec.Code.Pw.Works
import Sylvanite.Spec.Final.Correct
import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
/-! The shapes as code/sylvanite reads them. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code

/-- The library's hash code and `refs::lengths`. Only the shapes are those of
code/sylvanite, which also runs each reference's own scheme. -/
noncomputable def Given.shim (twice : Bool) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
    (short : ∀ k s y, (hard k s y).length < 2 ^ 20) : Given where
  hs := shipped
  twice := twice
  hard := hard
  short := short
  shape k := (slice k).bind fun s => (value (refs.lengths s)).join
  resp k x h := by
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, e, ho, -⟩ := WP.spec_imp_exists (lengths_spec s)
    rw [e, value_ok] at h
    exact (ho x h).1

/-- The settings of the claims. -/
def Given.Shipped (id : U8) (g : Given) : Prop :=
  g = .code id g.twice g.hard g.short ∨ g = .shim g.twice g.hard g.short

end Sylvanite.Impl.Pw
