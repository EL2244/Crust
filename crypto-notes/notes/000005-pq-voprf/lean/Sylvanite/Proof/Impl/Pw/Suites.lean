import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.Pw.Suites
import Sylvanite.Proof.Impl.Pw.PlayApi
import Sylvanite.Proof.Math.Final.SecureSuites
/-! The code games on the two tagged suites with one input. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code sylvanite_core

noncomputable def Given.on (g : Given) (s : SuiteId) : Setting :=
  { g with id := s.rust.id, S := s.D.spec, refines := fun O h => @SuiteId.code O h s _, brief := s.brief _
           seed := uniformDigest_eq }

noncomputable abbrev Given.P192T (g : Given) : Setting := g.on .P192T
noncomputable abbrev Given.V192T (g : Given) : Setting := g.on .V192T

end Sylvanite.Impl.Pw
