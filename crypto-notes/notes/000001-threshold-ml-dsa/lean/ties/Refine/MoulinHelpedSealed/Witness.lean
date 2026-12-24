import Refine.MoulinHelpedSealed.Statement
/-! # A witness and controls for the sealed game of helped Moulin on the code

The premises can be met with room for 2^59 steps and 2^128 calls, where all signers but one are corrupt. The code then starts a batch at the honest signer and at the honest helper, and the goals of
the attacker can be reached.

Limits. The witness chooses the tables and stops at the first message: `WitnessRun` shows a play to a signature, with no corrupt party. Shares of corrupt parties reach the attacker only through the
public value of the set-up, which is empty here, so the corrupt party holds pair keys and a hedge and no share, and no witness shows a corrupt party that takes part. The forgery takes no step: at a
constant hash H and the key 0 a signature needs no signer, so it tests the goal and not the layer. The same holds for the guesses of secrets. -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

/-- The premises hold with room for 2^59 steps, and the set-up can end with a protected key. All signers but one may be corrupt, and the committee has as many corrupt parties as it bears.
On some bytes of a task with an honest signer and an honest helper, the code of each honest party starts a batch and gives its nonce. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables) (n₀ M₀ S₀ : ℕ),
  Suits N ∧ Refine.Helped.Sized X.K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧
  ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ key ∈ y.1.1,
    (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key) ∧ 0 < G.f N.home ∧ G.f N.home + 1 = G.threshold N.home ∧
    #(G.members N.home ∩ G.corrupt) = G.f N.home ∧ ∃ task K, let t : MoulinHelped.Task G := .batch (G.members N.home) key K
      (t.signers \ G.corrupt).Nonempty ∧ ((t.holders \ t.signers) \ G.corrupt).Nonempty ∧ ∀ j ∈ G.members N.home \ G.corrupt, ∃ u d,
      step N X j (y.2.1 j).1 {} (.inr (.open 0 task 0 0)) = some ((.nonce u, none), d) ∧ ∃ s x, d.procs 0 = some s ∧ s.t = t ∧ s.stands = .batch x
/-- Under the premises and beside a corrupt party, some attacker that makes no call, so that nothing breaks, has a chance of a forgery above 0 at each level. -/
def Wins : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (n₀ M₀ S₀ : ℕ) (f : Forgery (types G Unit)),
  Suits N ∧ Refine.Helped.Sized K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ G.corrupt.Nonempty ∧
  ∀ r level, 0 < chance N K r ((model N.form).unapproved level) fun _ => pure f
/-- Under the premises and beside a corrupt party, the guess of the key 0 and both guesses of a share each have a chance above 0 for the attacker that names them at once. -/
def Falls : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (n₀ M₀ S₀ no : ℕ) (x : _) (w : _),
  Suits N ∧ Refine.Helped.Sized K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ G.corrupt.Nonempty ∧
  ∀ a ∈ [Guess.key no 0, .modP no x, .modQ no w], ∀ r, 0 < chance N K r found fun _ => pure a
end Refine.MoulinHelpedSealed
