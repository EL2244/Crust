import Refine.MoulinSealedBound.Statement
/-! # A witness and a control for the sealed game on the code

The premises can be met beside corrupt signers, the code then starts a batch at each honest party, and the goal of the attacker can be reached.

Limits. The witness chooses the tables and stops at the first message: `WitnessRun` shows a play to a signature, with no corrupt party. With a protected key the caps leave room for one
step alone. The forgery takes no step: at a constant hash H and the key 0 a signature needs no signer, so it tests the goal and not the layer. The same holds for the guess of a secret. Wide caps are met with no key alone, so no run that signs is shown inside the premises. -/
noncomputable section
namespace Refine.MoulinSealedBound
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types holding Shares Room Memory)
open Refine.Moulin (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}

/-- The premises hold with room for one step, and the set-up can end with a protected key. Its committee has as many corrupt parties as it bears.
On some bytes of a task the code of each honest party starts a batch and gives its nonce. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (X : Tables) (n₀ M₀ S₀ : ℕ),
  Suits N ∧ Refine.Moulin.Sized X.K ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 1) 1 ∧
  ∃ y ∈ (fixed (table X) (onBytes N).setup).support, ∃ key ∈ y.1.1,
    (model N.form).Protects ⟨y.1, G.corrupt.toList.map .corrupt⟩ true (holding G Unit N.level y.1.1 key) ∧ 0 < G.f N.home ∧
    #(G.members N.home ∩ G.corrupt) = G.f N.home ∧ ∃ task, ∀ j ∈ G.members N.home \ G.corrupt, ∃ u d,
      step N X j (y.2.1 j).1 {} (.inr (.open 0 task 0 0)) = some ((.nonce u, none), d) ∧
      ∃ s x, d.procs 0 = some s ∧ s.t = .batch (G.members N.home) key 4 ∧ s.stands = .batch x
/-- For some set-up that starts no batch and some attacker that makes no call, so that nothing breaks, the chance of a forgery is above 0 at each level. -/
def Wins : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (f : Forgery (types G Unit)),
  Suits N ∧ Refine.Moulin.Sized K ∧ Law.Calls Sessions.startsBatch N.form.driver 0 ∧
  ∀ r level, 0 < chance N K r ((model N.form).unapproved level) fun _ => pure f
/-- For some set-up with a corrupt party and some attacker that makes no call, the chance of a right guess of a secret is above 0. -/
def Falls : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (K : Kem) (a : Guess),
  Suits N ∧ Refine.Moulin.Sized K ∧ G.corrupt.Nonempty ∧ ∀ r, 0 < chance N K r found fun _ => pure a
/-- The premises leave room for 2^59 steps and 2^128 calls beside a corrupt party. No key is claimed, so no call of the code need run. -/
def Roomy : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (N : Setting G Unit) (n₀ M₀ S₀ : ℕ),
  Suits N ∧ G.corrupt.Nonempty ∧ Fits N.form n₀ M₀ S₀ (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59)
end Refine.MoulinSealedBound
