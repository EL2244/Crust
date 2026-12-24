import Graupel.Proof.GLawGLXCap
import Graupel.Proof.GLawGLXPot2

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Lb

theorem specX {Ξ ι J V Λ : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    [Fintype Λ] (hP : Lb.SpecPot Ξ ι J V Λ) (hLin : SpecLin ι J (V × Λ)) (hPr : Lb.SpecPrim ι J (V × Λ))
    (hI : Lb.SpecIdeal Ξ ι J (V × Λ)) : Lb.SpecX Ξ ι J V Λ := by
  intro Y S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P _ nc G tc tt h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
  have C : XL.Ctx S ρ cap gb η1 m0 v0 η μ ω eb mc A W e e' c P nc G tc tt :=
    ⟨hP, hLin, hPr, hI, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27⟩
  dsimp only
  exact ⟨C.Pf_pos, C.R_bounds, C.Rg_meas, C.Rg_le, C.sim_QQ, C.sim_pos, C.simSupNeg, C.simInit,
    C.potEW, C.potClip, C.rhoInc, C.potCap⟩

end Mldsa.LawG.Lb
