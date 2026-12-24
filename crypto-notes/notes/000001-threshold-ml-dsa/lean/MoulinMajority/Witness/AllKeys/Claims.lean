import MoulinMajority.Model.AllKeys
/-! # Majority Moulin, all keys at once: witnesses and controls

The wins come by luck, on paths where H gives 255 at each byte, A = 0 and each key that lives is 0. Nothing here says
how often a caller wins. No witness covers Summed, Profile, Pooled, Combined, resharing, written cells, an accepted
attempt, or one μ under two keys. -/
open Moulin Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common (Sends)

/-- Two keys, one resharing, b blocks and n first steps of attempts. -/
def pair (b n : ℕ) : Caps := ⟨2, 1, b, n⟩
/-- A call under the key κ, which fails if the signer refuses it. -/
def stepAt (κ : ℕ) (x : IdealSigner.Step) : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) x.Value := .mk (call (IdealSigner.Call.under κ x))
/-- Makes a key, publishes it as the key κ, and runs one attempt to its release. -/
def oneAttempt (cls : Proof.Class) (κ : ℕ) (a : Both Fp) : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Unit := do
  discard (OptionT.mk (call (IdealSigner.Call.key cls))); discard (stepAt κ (.mask 0 0)); discard (stepAt κ (.seed 0))
  discard (stepAt κ .publish); discard (stepAt κ (.use (.block 0 fun _ => a))); discard (stepAt κ (.use (.commit 0 0 [] 0)))
  discard (stepAt κ (.use (.test 0 0 0))); discard (stepAt κ (.use (.release 0 0)))
/-- An attempt under each of two keys, one of each parameter set, and then the guess 0 for the second key. -/
def twoAttempts (a : Both Fp) : IdealSigner.Caller := fun _ => (·.getD ⟨none, []⟩) <$>
  (do oneAttempt .c32 0 a; oneAttempt .c128 1 a; pure ⟨none, [(1, 0)]⟩ : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output).run
/-- Goes on only if the first key died, and then runs an attempt under the next key. -/
def dies (a : Both Fp) : IdealSigner.Caller := fun _ => (·.getD ⟨none, []⟩) <$> (do
  discard (OptionT.mk (call (IdealSigner.Call.key .c32))); discard (stepAt 0 (.mask 0 0)); discard (stepAt 0 (.seed 0))
  let v ← stepAt 0 .publish
  if Lives v.1 v.2 then failure
  oneAttempt .c32 1 a; pure ⟨none, [(1, 0)]⟩ : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output).run

/-- A quantum caller wins under the second of two keys, by a forgery and by a key, in both games. -/
def Wins : Prop := ∀ forgery : Bool, ∃ (B : Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply Box.Output) (h M : ℕ),
  B.Caps IdealSigner.Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls IdealSigner.Call.isOra (B.shadow i) (h + 1)) ∧ Sends IdealSigner.Call.isOra B.shadow M ∧
  (∀ i, Leaves (fun o => if forgery then o.forgery.map (·.1) = some 1 ∧ o.guesses = []
    else o.forgery = none ∧ o.guesses.map (·.1) = [1]) (B.shadow i)) ∧
  0 < (pooled (pair 1 1)).chance B.shadow ∧ 0 < forging (pair 1 1) ((toBare (pair 1 1)).run B.shadow)
/-- Simulated attempts can be met under both parameter sets. -/
def Attempts : Prop := ∃ a, 0 < (pooled (pair 2 2)).chance (twoAttempts a) ∧ 0 < forging (pair 2 2) ((toBare (pair 2 2)).run (twoAttempts a)) ∧
  0 < (idealGame (pair 1 2)).chance (twoAttempts a) ∧ 0 < (idealGame (pair 2 1)).chance (twoAttempts a)
/-- Both games count the caps over all keys. -/
def Limits : Prop := ∀ a, ∀ C ∈ [pair 1 2, pair 2 1], (pooled C).chance (twoAttempts a) = 0 ∧ forging C ((toBare C).run (twoAttempts a)) = 0
/-- The reduction keeps its numbers of keys in step with the signer when a key dies. -/
def Dies : Prop := ∃ a, 0 < (pooled (pair 1 1)).chance (dies a) ∧ 0 < forging (pair 1 1) ((toBare (pair 1 1)).run (dies a))
/-- The caps must count over all keys: tilt is small at the pooled caps, and above 1 at caps 2^23 times as large. -/
def Compounds : Prop := ∀ C : Caps,
  (C.blocks = 2 ^ 67 → C.opens = 2 ^ 60 → tilt C Chain.law21 (1 / 2 ^ 256) < 1 / 2 ^ 138) ∧
  (C.blocks = 2 ^ 67 * 2 ^ 23 → C.opens = 2 ^ 60 * 2 ^ 23 → 1 < tilt C Chain.law21 (1 / 2 ^ 256))
/-- The terms that no advantage moves. -/
def Values : Prop := concrete (2 ^ 180) (2 ^ 32) (2 ^ 180) 0 0 0 ≤ 1 / 2 ^ 39 ∧ concrete (2 ^ 128) (2 ^ 32) (2 ^ 128) 0 0 0 ≤ 1 / 2 ^ 81
def Witnesses : Prop := Wins ∧ Attempts ∧ Limits ∧ Dies ∧ Compounds ∧ Values
end MoulinMajority.AllKeys.Witness
