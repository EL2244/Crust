import Graupel.Proof.GLawGVFMask
import Graupel.Proof.GateSpec
open Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Gate.Wit
open MeasureTheory Finset Mldsa.LawG Mldsa.LawG.Lb Mldsa.LawG.VG
open Graupel.Rejection.Abstract (Layout Move)
set_option synthInstance.maxSize 2048

abbrev Co := Mask.Pr (Fin 7) (Fin 10072) × Bool
def pairs : Signs Co := Mask.σm (β := 1 / 769 ^ 3) (by positivity) (by norm_num)
def Sized : Prop := Fintype.card Co = 20480 ∧ (∃ U : Matrix Co Co ℝ, Flat U) ∧ Nonempty (Layout Co (Fin 7)) ∧ NearUniform pairs ∧
  ∃ ε, pairs.φ ε ≠ 1
def Live : Prop := ∀ (Y : Layout Co (Fin 7)) U σ, ∃ A : Tests Y Unit Bool (Hidden Co),
  (∀ j l, normSq (A.v j ()) = (0.0611 * rho) ^ 2 ∧ A.g j () l = 0.56) ∧ Gated (source U σ) A

variable {Ξ : Type} (Y : Layout Co (Fin 7))
def fixed (t : ℝ) (pa pr : Bool → ℝ) : Tests Y Unit Bool Ξ :=
  ⟨fun j _ => Pi.single (Y.rep j) t, fun j _ i hi => Pi.single_eq_of_ne (fun e : i = Y.rep j => hi (e ▸ Y.rep_mem j)) _,
    fun _ _ _ => 1 / 2, fun _ _ _ => 1 / 2, fun _ _ l _ => pa l, fun _ _ l _ => pr l⟩
def once (t : ℕ) (_ : Past Unit Bool Co t) : Move Unit (Fin 7) Unit :=
  if t = 0 then (some ((), 0, ()) : Option _) else (none : Option _)

end Graupel.Proof.Gate.Wit
