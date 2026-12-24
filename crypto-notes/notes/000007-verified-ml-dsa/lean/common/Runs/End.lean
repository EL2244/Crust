import Runs.One
import Runs.Finite
import Target.SignerEnd
import OnBinary.End
/-! The end theorems, for x86-64 and AArch64. The statements take the way to run the entries as a parameter. -/
namespace MlDsa.Signer.Free
open Skel Lang Processor
open OnProgram (entry fine)
theorem carried (i : Bool) : Ends.Carries (signer entry i) entry (binShows entry i) (binHashes i) :=
  OnBinary.carried i
theorem verifier (i : Bool) : Ends.Carries (signer (fun _ : Unit => PCode.verify) i) (fun _ => PCode.verify) (binShows (fun _ => PCode.verify) i)
    (binHashes i) := OnBinary.carries OnBinary.verify_mem i
theorem shown (i : Bool) (p : Proc) (hp : p ∈ OnProgram.entries) :
    Ends.Simulated (signer (fun _ : Unit => p) i) (fun _ => p) (binShows (fun _ => p) i) (binHashes i) :=
  have c : p.entryChecked = true := List.all_eq_true.1 OnBinary.checked p hp
  Ends.simulated (OnBinary.carries (fun _ => hp) i) fun _ => c
variable {X : Callee Bool Entry} (hX : Plays (signer entry) entry X)
include hX
/-- **Unforgeability**, weak and strong, for many keys. -/
theorem secure : Secure X (unfit (signer entry) entry) (reduceM entry (binShows entry)) :=
  machine_of fine (fun i => (OnBinary.carried i).1) hX
theorem secureQ : SecureQ X (unfit (signer entry) entry) (reduceMQ entry (binShows entry)) :=
  machineQ_of fine (fun i => (OnBinary.carried i).1) hX
variable {J : Type} [FinSum.FinT J] [Nonempty J] {D : Skel.Dist (Target.Maps J)} {F : Rat} (hD : Target.Fits D F)
include hD
theorem secureStd : Std.Secure (Target.reduce D) F X (unfit (signer entry) entry) (reduceM entry (binShows entry)) :=
  Std.secure_of (Target.tight hD) (secure hX) fun A _ _ _ a b c => usesM fine _ Target.still A a b c
theorem secureStdQ : Std.SecureQ (Target.reduceQ D) F X (unfit (signer entry) entry) (reduceMQ entry (binShows entry)) :=
  Std.secureQ_of (Target.tightQ hD) (secureQ hX) fun G A _ _ _ p a b c => usesMQ fine _ G A p a b c
end MlDsa.Signer.Free
