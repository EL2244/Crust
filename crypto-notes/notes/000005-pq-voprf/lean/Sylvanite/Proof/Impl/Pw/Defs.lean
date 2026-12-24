import Sylvanite.Spec.Code.Pw.Defs
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Gen.Pw.T.Host
import Sylvanite.Gen.Pw.T.Gate
import Sylvanite.Gen.Pw.T.Quota
import Sylvanite.Gen.Pw.T.Vault
import Sylvanite.Gen.Pw.T.Session
import Sylvanite.Spec.Passwords.World
/-!
What it means that a function of code/pw computes a party of Spec/Passwords, and what is assumed
of the host and the stores.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw

abbrev bsV (v : List Buf) : List Bytes := v.map bV

variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK : Type}

/-- The call `x` from host state `h` returns, does what `p` does, and its result satisfies `ok`. -/
def HostSpec.Does {I : host.Host η K St SK} (H : HostSpec I) {ρ α : Type} (x : Result (Res ρ × η)) (h : η)
    (p : Party K St SK α) (v : ρ → α) (ok : ρ → Prop := fun _ => True) : Prop :=
  x ⦃ r h' => (∃ e, resV v r = some e ∧ exec H.ans p.run h = some (e, h')) ∧ ∀ a, r = .Ok a → ok a ⦄

/-- The same for a function that does not take the host: `p` only hashes. -/
def HostSpec.Gives {I : host.Host η K St SK} (H : HostSpec I) {ρ α : Type} (x : Result (Res ρ))
    (p : Party K St SK α) (v : ρ → α) (ok : ρ → Prop := fun _ => True) : Prop :=
  x ⦃ r => (∃ e, resV v r = some e ∧ ∀ h, exec H.ans p.run h = some (e, h)) ∧ ∀ a, r = .Ok a → ok a ⦄

/-- The budget computes `budget` on the states related by `of`. A question changes nothing. -/
def BudgetSpec {I : host.Host η K St SK} (H : HostSpec I) {B β : Type} (J : gate.Budget B) (of : B → β → Prop)
    (budget : ℕ → Bool → β → Party K St SK β) : Prop :=
  ∀ b s (n : U64) c, of b s → 0 < n.val → n.val ≤ 2 → J.take b n c ⦃ r b' => ∃ e,
    (∀ h, exec H.ans (budget n.val c s).run h = some (e, h)) ∧ resV id r = some (e.map fun _ => ()) ∧
      ∀ s', e = .ok s' → of b' (if c then s' else s) ⦄

end Sylvanite.Impl.Pw
