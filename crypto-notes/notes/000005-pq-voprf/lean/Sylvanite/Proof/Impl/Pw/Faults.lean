import Sylvanite.Spec.Code.Pw.Faults
import Sylvanite.Proof.Impl.Pw.Ready
import Sylvanite.Spec.Passwords.Faults
/-! A lemma relating `resV` and `failV`: if `resV v r = some e`, then `failV v r` is `e` with its error wrapped in `some`. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Faults

theorem failV_of_resV {ρ α} {v : ρ → α} {r : Res ρ} {e} (h : resV v r = some e) : failV v r = e.mapError some := by
  rcases r with a | x
  · cases h; rfl
  · obtain ⟨y, h1, rfl⟩ := Option.map_eq_some_iff.1 h; simp [failV, h1, Except.mapError]

end Sylvanite.Impl.Pw
