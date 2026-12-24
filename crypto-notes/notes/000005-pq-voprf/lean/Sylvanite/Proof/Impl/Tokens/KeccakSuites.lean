import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.Tokens.Keccak
import Sylvanite.Proof.Impl.Tokens.Matches
import Sylvanite.Proof.Math.Tokens.SuiteLaws
/-! The hypotheses of Proof/Impl/Tokens/Keccak.lean for the three types. -/
open Aeneas Aeneas.Std ENNReal sylvanite_core
namespace Sylvanite.Impl.Tok.Keccak
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Code Served Engine

theorem _root_.Sylvanite.Tok.Matches.plain {Q R Leak k} {S : Scheme Q R Leak} (m : Tok.Matches k (S.mapLeak id)) :
    Tok.Matches k S :=
  ⟨m.kind, m.outputs, m.entry, fun H sk t r l y h => m.response H sk t r l y (by
    rw [show ((S.mapLeak id).blindEval sk t r).eval H = _ from Comp.eval_map ..]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩)⟩

set_option maxRecDepth 8000
open Suites

protected theorem _root_.Sylvanite.SuiteId.tokPoints (s : SuiteId) (hv : s.verifiable) : Points s.D s.rust.id where
  holds O h := by exact @SuiteId.holds O h s hv s.D.Good
  refines O h := by exact @SuiteId.code O h s s.D.Good

protected theorem _root_.Sylvanite.SuiteId.tokOnce (s : SuiteId) (hv : s.verifiable) {k} (m : Tok.Matches k s.D.spec) : OnceAlways s.D s.rust.id k :=
  onceAlways (s.tokPoints hv) (Laws.mapLeak (show Laws s.D.spec (2 ^ 31) from
    plain_laws (T := s.setting) s.clientLaws) _) (Matches.mapLeak m _)

end Sylvanite.Impl.Tok.Keccak
