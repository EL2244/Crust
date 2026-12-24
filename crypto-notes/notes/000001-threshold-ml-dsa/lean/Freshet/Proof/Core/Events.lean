import Freshet.Statement.Core
/-! # The core game with an end predicate on the salted message

The core game asks its rule of consent only about the message. The proofs split the win by whether the output reuses a
binding, that is a slot bound to the same message with the same salt, so they need the core game with a predicate on the
whole output. -/
noncomputable section
namespace Freshet.Core
open Common ShortLived Classical Finset Function
variable {S : Signer}

/-- The adversary wins if the stock verifier accepts its signature for `salt ‖ msg` under the key, and `E` holds of the
slots and the output. -/
def winsE (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (a : Rho × Mat) (out : Bytes × Salt × Sig)
    (st : State S) : Prg Prop := match st.t with
  | none => pure False
  | some t => do
    let ok ← accepts call 55 (PK.of a t) (formatted out.2.1 out.1) out.2.2
    pure (ok ∧ E st.slots out)
variable (S)
/-- The core game with the end predicate `E`. -/
def gameE (E : (ℕ → Option Slot) → Bytes × Salt × Sig → Prop) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩
  winsE E a r.1 r.2
variable {S}

/-- No slot is bound to the output's message with its salt. -/
def noReuse (slots : ℕ → Option Slot) (out : Bytes × Salt × Sig) : Prop :=
  ∀ k, ∀ e ∈ slots k, ∀ b ∈ e.bound, ¬ (b.msg = out.1 ∧ b.salt = out.2.1)

/-- Slot `n` is bound to the output's message with its salt, and was not answered. -/
def reuseAt (n : ℕ) (slots : ℕ → Option Slot) (out : Bytes × Salt × Sig) : Prop :=
  ∃ e ∈ slots n, e.answered = false ∧ ∃ b ∈ e.bound, b.msg = out.1 ∧ b.salt = out.2.1

theorem game_eq_gameE (consent : (ℕ → Option Slot) → Bytes → Prop) (𝒜 : Adversary S) :
    game S consent 𝒜 = gameE S (fun sl out => consent sl out.1) 𝒜 := rfl
end Freshet.Core
