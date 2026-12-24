import MoulinHelped.Proof.LinkCoreAll
import MoulinHelped.Sealed.OnBytes.Witness.Two.Early
import MoulinHelped.Sealed.OnBytes.Witness.Two.Late
import MoulinHelped.Witness.Runs.KeyAlgLined
import MoulinHelped.Witness.Runs.RestFitsShare
open MoulinMajority
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Two.Script
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness
variable {t : Task Tri}

theorem fol_done {G : Setup} {O Q β : Type} {R : Q → Type} {ok call ans} {fin : List (Broadcast G) → ℕ → β → Prop} {p : PartySteps G O Q R β}
    {past live} (h : Fol ok call ans fin p past live) {γ : List (Got G)} {b} (e : p.after γ = .done b) : ∃ now lv, fin now lv b := by
  induction γ generalizing p past live with
  | nil => rw [PartySteps.after_nil] at e; subst e; cases h; exact ⟨_, _, ‹_›⟩
  | cons g γ ih => cases h with
    | fly _ h => exact ih (h g.1 g.2) e
    | done u => cases e; exact ⟨_, _, u⟩
    | _ => cases e
def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
theorem entry_out (k : Kind t) {T δ r N κ} {B : ℕ → Sit → Message Tri} (hB : B 1 = earlyB t T δ r 1) (long : 1 < N)
    (done : ∀ j, Witness.after t j (L t T δ r N) = .done (κ j)) (j : Sit) :
    (entryAt t T δ r [] (N - 1) j (κ j)).out = outOf t (plainOf T) (dithOf t δ) B κ j := by
  rw [out_eq k hB (done j)]
  simp only [entryAt, show N - 1 + 1 = N by omega, own_ge_two t T δ r rfl long j k.k]
  simp [passedAfter, k.side]
end MoulinHelped.ByteMove.Two.Script
