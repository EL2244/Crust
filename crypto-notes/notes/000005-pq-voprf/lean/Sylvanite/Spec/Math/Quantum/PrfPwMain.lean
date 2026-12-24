import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Spec.Final.RedCache
import Sylvanite.Spec.Math.Final.LawsSim
import Sylvanite.Spec.Math.Quantum.PrfPwKey
import Sylvanite.Spec.Math.Final.TransferVia
import Sylvanite.Spec.Final.RedFocus
import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
/-! Search games against one of many keys, for slim adversaries. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg (TQ C N)} {α : Type}
abbrev Rest (M : Reg (TQ C N)) (α : Type) :=
  List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α

end Sylvanite.Final.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Model Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (X : QExtractor C N (u + 1)) {M : Reg (TQ C N)} {α : Type} (d : (C.suite N).ServerKey)

/-- The reduction: it puts its key at a uniform place `n`, makes the other keys, and runs `A n`
inside the extractor against servers that ask it for symbols. -/
noncomputable def seeker (A : Fin (u + 1) → Rest M α) (E : α → Prop) :=
  ((winFam d (fun n ks => advB T X d (A n) ks (update (secs (u + 1) ks) n []))
    fun r => X.ok r.2 ∧ E r.1).after T d).restrict

end Sylvanite.Final.QPrf
