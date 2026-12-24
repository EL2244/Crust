import Sylvanite.Spec.Code.Pw.Verified
import Sylvanite.Spec.Passwords.Limit
import Sylvanite.Gen.Pw.T.Limit
/-! Specifications of the ledger that limit.rs calls, and of a guarded step as `guarded` does it. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α T : Type} {I : host.Host η K St SK} (H : HostSpec I)
/-- The ledger is a map, which no one else changes during the call, and storage does not fail.
limit.rs calls `read` and `write` in pairs, and the untranslated code behaves so on such calls only. -/
structure LedgerSpec (J : limit.Ledger T) where
  view : T → Ledger
  read : ∀ t (i : Usize), J.read t i ⦃ r t' => ∃ x, r = .Ok x ∧ x.val = view t i.val ∧ view t' = view t ⦄
  write : ∀ t (i : Usize) x, J.write t i x ⦃ r t' => r = .Ok () ∧ view t' = Function.update (view t) i.val x.val ⦄

variable {J : limit.Ledger T} (S : LedgerSpec J)

/-- `l'` is `l` with the ledger `L`. -/
def LedgerSpec.Now (l l' : limit.Limit T) (L : Ledger) : Prop := l'.rate = l.rate ∧ l'.now = l.now ∧ S.view l'.ledger = L

/-- How the result of a guarded step is read: a result through `v`, a refusal as its error. -/
def stepV {ρ σ} (v : ρ → α) : limit.Step (Res ρ) σ → Option (Except Err (Except Err α))
  | .Done r => (resV v r).map .ok
  | .Refused e _ => (errV e).map .error

/-- The call does what `guarded` does with `p`. -/
def Guards {ρ σ} (x : Result (limit.Step (Res ρ) σ × η × limit.Limit T)) (h : η) (l : limit.Limit T) (i : ℕ) (s : σ)
    (p : Party K St SK α) (v : ρ → α) (ok : ρ → Prop) : Prop :=
  x ⦃ r h' l' => (∃ e L, stepV v r = some e ∧ S.Now l l' L ∧
      exec H.ans (guarded (rateV l.rate) l.now.val (S.view l.ledger) i p) h = some ((e, L), h')) ∧
    (∀ a, r = .Done (.Ok a) → ok a) ∧ ∀ e s', r = .Refused e s' → s' = s ⦄

end Sylvanite.Impl.Pw
