import Sylvanite.Spec.Math.Quantum.PrfKeys
import Sylvanite.Spec.Math.Quantum.AlgCost
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
/-! The two search experiments, averaged over the keys phase. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Suite.QPrf
open Quantum Params Function
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type} {M : Reg (Q S QR)} {α : Type} [DecidableEq QR]
  [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {K : Keys S u} {G : Syms S u} {i : Fin u} {B : Adv S u RR M α}
/-- The first experiment (`false`) or the second. -/
noncomputable def expOf (two : Bool) (K : Keys S u) (G : Syms S u) (i : Fin u) (B : Adv S u RR M α)
    (n : ℕ) [NeZero n] : EProg K RR M Bool := if two then exp2 K G i B n else exp1 K G i B n

end Sylvanite.Suite.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Function Seeding Privacy Model
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (d : (C.suite N).ServerKey)

variable (X : QExtractor C N u) {M : Reg (TQ C N)} {α : Type}
  (A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α)

/-- The register of the experiments. It does not depend on the keys. -/
noncomputable abbrev expReg (d : (C.suite N).ServerKey) (M : Reg (Q₂ C N)) : Reg (Q₂ C N) :=
  (reg (keysOf fun _ : Fin u => d) M).left.withDb (RC (C.suite N) u)
    (reg (keysOf fun _ : Fin u => d) M).D.toRight

/-- The experiment on key `i` of the list `ks`. -/
noncomputable def family (two : Bool) (n : ℕ) [NeZero n] :
    Family C N u (expReg (u := u) d (X.reg (regV T M))) := fun ks i =>
  (expOf two (keysOf (sks u d ks)) (symsOf (sks u d ks)) i (advB T X d A₁ ks (secs u ks)) n).alg _

end Sylvanite.Final.QPrf

namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Seeding Model
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {d : (C.suite N).ServerKey} {X : QExtractor C N (u + 1)} {M : Reg (TQ C N)} {α : Type}
  {A₁ : List (List ℕ × Option (Bytes × Bytes)) → (qrom (TR C N) M).Adv Srv (Srv.Ans ℕ) α} (two : Bool) (n : ℕ)
  [NeZero n] [Nonempty (Fin (C.suite N).P.m)]
variable (T d X A₁) in
/-- The reductions' experiment. -/
noncomputable abbrev search := ((family T d X A₁ two n).after T d).restrict

end Sylvanite.Final.QPrf
