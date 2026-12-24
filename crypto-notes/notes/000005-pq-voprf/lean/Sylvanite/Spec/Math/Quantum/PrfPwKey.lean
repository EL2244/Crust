import Sylvanite.Spec.Math.Quantum.PrfPwExp
import Sylvanite.Spec.Math.Quantum.PrfKeys
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ChainSuites
/-!
The adversaries of the witness game for each key, and the witness game on key `n` as a family of experiments indexed
by the list of keys made.
-/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {d : (C.suite N).ServerKey} {M : Reg (Q₂ C N)}
  {u : ℕ}
abbrev Advs (C : Consts P) (N : Proofs P C.hashes) (u : ℕ) (M : Reg (Q₂ C N)) (α : Type) :=
  Fin u → List (Made C N) → Suite.QPrf.Adv (C.suite N) u (RR C N) M α

open Classical in
variable (d) in
/-- The experiment on key `n`: the game of `B n ks` against servers that answer from witnesses and
symbols. It is lost unless `ks` has `u` entries and is `Distinct`. -/
noncomputable def winFam {α} (B : Advs C N u M α) (E : α → Prop) : Family C N u M := fun ks n =>
  if Distinct u ks ∧ ks.length = u then
    witExp (keysOf (sks u d ks)) (symsOf (sks u d ks)) n (B n ks) E else pure false

end Sylvanite.Final.QPrf
