import Sylvanite.Spec.Code.Pw.Restart
import Sylvanite.Spec.Code.Pw.LimitPlay
import Sylvanite.Spec.Passwords.Works
/-! Stories told by the functions of code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final Sylvanite.Pw.Login
variable {η K St SK : Type} (ans : ∀ q : Call K St SK, η → q.Ans × η)

/-- Code that may fail with an error of the protocol. -/
abbrev RunE (η : Type) := ExceptT Err (Run η)

def newKey (c : Stretch) : RunE η (Login.Both K SK) := do
  let some (sk, pk, kref) ← ExceptT.lift (Run.ask ans .gen) | throw .oprf
  let some k ← ExceptT.lift (Run.ask ans (.validate pk kref)) | throw .oprf
  pure ⟨kref, k, sk, c⟩

open Classical in
/-- `told` with the story `p` in code. -/
noncomputable def told (cs : List Stretch) (p : List (Login.Both K SK) → RunE η Prop) :
    CodeGame η Empty (fun _ => Unit) Unit where
  σ := Bool
  init := (fun r => decide (r = .ok True)) <$> ExceptT.run do p (← cs.mapM (newKey ans))
  step q := q.elim
  tick _ s := s
  judge _ s := s
  small q := q.elim
  refuse q := q.elim

/-- A story in code on two keys. -/
def ofTwo (p : (old new : Login.Both K SK) → RunE η Prop) : List (Login.Both K SK) → RunE η Prop
  | [old, new] => p old new
  | _ => pure False

/-- A story in code, for each hash function. -/
abbrev Setting.Story (X : Setting) := ∀ O, List (Login.Both (X.code O).CK (X.code O).SK) →
  RunE (Final.Bytes × List (Option Bool)) Prop

/-- For each hash function, SHAKE256 included, the story `p` in code ends as `q` does; over a random one it fails with
probability at most `ε`. A panic of code/core counts as a failed call. -/
def Setting.Works (X : Setting) (cs : List Stretch) (p : X.Story) (q : Sylvanite.Pw.Story) (ε : ℝ≥0∞) : Prop :=
  let code O := told ((X.coins O).ans X.hard) cs (p O)
  X.Same .rom code (Sylvanite.Pw.told cs q) ∧
    mean (R := H) (fun O => (code O).play (M := Model.Slices.rom.slice O) (pure ()) (some false)) ≤ ε

end Sylvanite.Impl.Pw
