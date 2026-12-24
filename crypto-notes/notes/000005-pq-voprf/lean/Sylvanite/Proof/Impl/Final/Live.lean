import Sylvanite.Proof.Impl.Final.Suites
import Sylvanite.Spec.RandomFn
import Sylvanite.Proof.Math.Live.EndFinal
/-! The honest run, made by the functions of api.rs. A panic shows as a call without a result. -/
open MeasureTheory
namespace Sylvanite.Impl.Code
open Final Bridge
variable {id S} (h : CodeRefines id S) (twice ok)
include h

/-- Over every hash function `O`, the API runs the honest game as `S` does. -/
theorem CodeRefines.honest (A O) :
    ((code id twice S O).honest ok A).eval O = (S.honest ok A).eval O :=
  let ⟨ρ⟩ := h twice O
  (ρ.honest ok A).trans (congrArg _ (S.mapLeak_honest ..))

omit h in
theorem lintegral_rom (G : Comp Bytes (RB Bytes Block) Bool) :
    ∫⁻ O, G.eval O false ∂randomFn (RB Bytes Block) =
      (rom Bytes (RB Bytes Block)).run (Model.hon G) false := by
  let _ : ∀ q, MeasurableSpace (RB Bytes Block q) := fun _ => ⊤
  simp only [rom_hon, ← pr_false_eq]
  refine Eq.trans (lintegral_congr fun O => ?_) (Final.lintegral_out (unif _) G _ []).symm
  congr 2
  funext q
  exact (if_pos (PMF.mem_support_uniformOfFintype _)).symm

/-- With a random function as its hash, the API fails as often as `S` does with a random oracle. -/
theorem CodeRefines.honest_rom (A) :
    ∫⁻ O, ((code id twice S O).honest ok A).eval O false ∂randomFn (RB Bytes Block) =
      (rom Bytes (RB Bytes Block)).run (Model.hon (S.honest ok A)) false := by
  simp only [h.honest, lintegral_rom]

end Sylvanite.Impl.Code
