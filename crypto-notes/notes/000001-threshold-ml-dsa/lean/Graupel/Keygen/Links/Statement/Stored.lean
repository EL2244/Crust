import Graupel.Keygen.Links.Statement.Claim
import Graupel.Keygen.Whole.Statement.Stored
/-! # On real messages, what the parties store is true, and the echoes hold

The part of Theorem 2 of proofs/graupel-keygen.md that speaks of rounds 23 to 32, over the ideal engine and on a random function.
The name of the group key is one here because the digests agree, and not by the model. Keys passes Echoes to the PRF and the hash.
For Stores its terms have no content, since a solver would search all secrets to decide the test. True shares ask nothing while
fewer than T honest parties have stored, and the secrets are any that the engine can draw. No control breaks Stores, and no claim takes
either bound to the lattice engine. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-- The chance that the last state meets the test, in the game of wire. -/
def ending (A : Adversary Λ T N C loads F) (test : Floor Λ T N F → Prop) : ℝ :=
  Host.chance N C { wire Λ T N C loads F with last := fun _ s => pure (test s.1) } A
variable (C) in
/-- All parties that have stored hold one true table, one name of the group key and true shares, and each two hold one key. -/
def Sound (κ : Made) (s : Floor Λ T N F) : Prop :=
  let S : Finset Party := {i ∈ honest N C | (s.1 i).round = 32}; let p (i : Party) : Secrets := State.secrets (s.2.1.state i)
  TrueTable T κ s.2.1.log.pub ∧ TrueShares T κ S (fun i => (p i).share) ∧ (∃ h, ∀ i ∈ S, (p i).table = s.2.1.log.pub ∧ (p i).handle = h) ∧
    ∀ i ∈ S, ∀ j ∈ S.erase i, (p i).keys j = (p j).keys i
/-- **A party stores, and no secrets make the store sound**, with at most the chance that the checks and the guesses leave. -/
def Stores : Prop := Always fun _ T N C _ _ _ A qH q M => T ≤ N → N ≤ 128 → #C < T →
  ending A (fun s => (∃ i, (s.1 i).round = 32) ∧ ∀ κ ∈ Made.law.support, ¬ Sound C κ s) ≤ checks (qH + 4 * M) + guesses q M
/-- The party has taken the replies to rounds 23 to 28, so it has sent its list. -/
def Seat.Listed (a : Seat Λ) : Prop := 6 ≤ a.hist.2.countP (·.isRight)
/-- Two parties have sent their lists on different weights, or two parties have stored on different histories. -/
def Split (s : Floor Λ T N F) : Prop := ∃ i j, (s.1 i).Listed ∧ (s.1 j).Listed ∧ (s.1 i).view.weights ≠ (s.1 j).view.weights ∨
  (s.1 i).round = 32 ∧ (s.1 j).round = 32 ∧ (s.1 i).hist ≠ (s.1 j).hist
/-- **This takes a guess.** -/
def Echoes : Prop := Always fun _ T N _ _ _ _ A _ q M => T ≤ N → N ≤ 128 → ending A Split ≤ guesses q M
end Graupel.Keygen.Links
