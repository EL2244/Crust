import Sylvanite.Spec.Final.ThinSim
import Sylvanite.Proof.Math.Quantum.PrfPwKey
import Sylvanite.Proof.Math.Quantum.PrfOuter
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Quantum.PrfIdeal
/-! Game R4 on strings: the programs of the thin simulator on fixed functions. -/
open ENNReal
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {α : Type}
  (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
  (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F) (hT : Tags T)
  (d : (C.suite N).ServerKey)

/-- H1, H2 and the check hash are single strings. -/
def Singles : Prop := ∀ q : (C.suite N).HQ, Suite.QPrf.plain (QR := QR C N) (.inl q) = false →
  Subsingleton (T.β.I (.inl (.inl q)))

/-- The outer oracle: the function `O` on strings and the outputs `Z`. -/
abbrev outAt (O : Bytes → Block) (Z : Outs (C.suite N) u) : ∀ c, OutR N u c := joinH O (some ∘ Z)

abbrev krausAt (O : Bytes → Block) (Z : Outs (C.suite N) u) :=
  krausM (β := E.Tab ⊕ Option (Tr C N u)) (R₁ := InR E u) (M := M.on (inD T u E M))
    (D₂ := outD T u M) (k := 67) (RY := OutR N u) (fun _ : Unit => outAt O Z)
    fun y t => PMF.pure (outAt O Z y, t)

open Classical in
/-- The weight of the runs that do not give up and end in `W`. -/
def valM (ks : List (Made C N)) (c : FProg C N u M α) (W : α → Prop) (Z : Outs (C.suite N) u)
    (O : Bytes → Block) : ℝ≥0∞ :=
  wp ((runM T E ρ Pt hT d ks c {}).sim (krausAt T E O Z) ([], ()))
    (Quantum.out fun o => o.1.elim 0 fun r => if W r.1 then 1 else 0) (start _ _)

open Classical in
/-- The same after the keys phase, if all keys are made and their ids differ. -/
def gameOf (mk : Comp (Q₂ C N) (R₂ C N) (Made C N)) (A : RestS T M α) (W : α → Prop) (O : Bytes → Block) : ℝ≥0∞ :=
  Ex (((iter mk u).subst (via₂ ρ)).eval O) fun ks => if Distinct u ks ∧ failed u ks = [] then
    Ex (PMF.uniformOfFintype _) fun Z => valM T E ρ Pt hT d ks (advF T d A ks (secs u ks)) W Z O
    else 0

abbrev gameM := gameOf (α := α) (M := M) T E ρ Pt hT d (mk₂ T)

end Sylvanite.Final.QPrf.TS
