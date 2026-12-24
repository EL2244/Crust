import Sylvanite.Spec.Suite
import Sylvanite.Spec.Code.Pw.Restart
import Sylvanite.Proof.Impl.Pw.Suites
import Sylvanite.Proof.Impl.Pw.Refs
import Sylvanite.Proof.Math.Passwords.Reload
/-!
Clients that load a stored key: `Restarts`, that a key validated, shortened, stored, read back and loaded stands for
the same key, holds when the scheme reloads.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Suites Code

/-- A key that was validated, shortened, stored, read back and loaded stands for the same key as before. -/
def Restarts (X : Setting) : Prop := ∀ O, ∃ ρ : (X.code O).Refines (X.S.mapLeak noAttempt) O,
  ∀ pk r l a (kref short : Str) v, (l, some a) ∈ (((X.code O).validate pk r).eval O).support →
    sV kref = (X.code O).cref a → short.length < 2 ^ 30 →
    some (sV short) ∈ (((X.code O).shorten pk).eval O).support →
    refs.stored kref short = .ok (.Ok v) → refs.unstore v.deref = .ok (.Ok (kref, short)) ∧
      ∀ o ∈ (((X.code O).stored (sV short) (sV kref)).eval O).support,
        ∃ a' b, o.2 = some a' ∧ ρ.ck a b ∧ ρ.ck a' b

theorem restarts (X : Setting) (h : ∀ O, X.S.Reloads O) : Restarts X := fun O =>
  (X.refines O (X.hs O) X.twice).elim fun ρ => ⟨ρ, fun _ _ _ _ kref short v hv hk hl hs e =>
    ⟨unstore_stored kref short v hl e, fun _ ho => ρ.reload ((h O).mapLeak _) hv hs (hk ▸ ho)⟩⟩

protected theorem _root_.Sylvanite.SuiteId.reloads (s : SuiteId) (O) : s.D.spec.Reloads O := Setting.scheme_reloads (T := s.setting) O

end Sylvanite.Impl.Pw
