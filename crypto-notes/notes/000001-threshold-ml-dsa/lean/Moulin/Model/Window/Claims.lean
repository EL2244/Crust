import Moulin.Model.Renyi.Adaptive
import Moulin.Model.Window.Defs
/-! # The constants and the shifts of the acceptance test -/
open Moulin.Proof.Renyi

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Moulin.Proof.Window
open Shared.Mldsa.WhiteoutG (run unif)

variable {τ : Ty} (P : Par τ)

/-- The constants of the analysis: the variance `α`, the smoothing ratio `r'`, the constant of the coin and the bounds of
the window. -/
structure Cst where
  α : ℝ
  r' : ℝ
  Cp : ℝ
  b : ℝ
  Smax : ℝ
  cap : ℝ
  gb : ℝ
  cb : ℝ
  ρ0 : ℝ
  σt : ℝ
  α_pos : 0 < α
  r'_pos : 0 < r'

namespace Cst
variable (k : Cst)
noncomputable def ρ : ℝ := √(k.r' / (1 + k.r'))
/-- The number of integer units in one unit of the log ratio. -/
noncomputable def nat : ℝ := 6 * k.α
noncomputable def sc : ℝ := (√(k.α * (1 + 1 / k.r')))⁻¹
end Cst

noncomputable def Par.lay (k0 : τ.κ) : Ad.Layout τ.ι τ.J where
  I j := Finset.univ.image (P.I j)
  disj j j' h := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨k', -, hk⟩ := Finset.mem_image.1 ha'
    exact P.I_disj j' j k' k (Ne.symm h) hk
  rep j := P.I j k0
  rep_mem j := Finset.mem_image_of_mem _ (Finset.mem_univ _)

noncomputable def Par.place (j : τ.J) (v : τ.κ → ℝ) : τ.ι → ℝ :=
  fun a => ∑ k, if P.I j k = a then v k else 0

noncomputable def Par.vX (s : τ.Z) (c : τ.Ch) : τ.κ → ℤ := fun k => if P.adm c then P.kap k * P.cs c s k else 0

noncomputable def Par.A (l : ZMod τ.Pm) : Finset (ZMod τ.Pm) := Finset.univ.filter fun v => P.Adm l v

noncomputable def Par.gl (k : Cst) (l : ZMod τ.Pm) : ℝ :=
  k.Cp * ∑ y ∈ P.A l, Real.exp (-(y.val : ℝ) / k.nat)

noncomputable def Par.gate (l : ZMod τ.Pm) (Yv : ℤ) : ℝ :=
  (P.y0law.toOuterMeasure {y0 | P.Adm l ((Yv + y0 : ℤ) : ZMod τ.Pm)}).toReal

noncomputable def Par.acts (k : Cst) (k0 : τ.κ) (s : τ.Z) :
    Ad.Acts (P.lay k0) (ZMod τ.Pm × τ.Ch) where
  v j a := P.place j fun kk => k.sc * (P.vX s a.2 kk : ℝ) / (1 - 1 / (τ.Pm : ℝ))
  supp j a i hi := by
    simp only [Par.place]
    refine Finset.sum_eq_zero fun kk _ => ?_
    have : P.I j kk ≠ i := fun h => hi (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simp [this]
  g j a := P.gl k a.1
  p j a x :=
    let S := Sst (k.ρ ^ 2) (P.place j fun kk => k.sc * (P.vX s a.2 kk : ℝ) / (1 - 1 / (τ.Pm : ℝ))) x
    if ¬ P.adm a.2 then P.gl k a.1
    else if ∀ i, ((⌊x i / k.sc⌋ : ℤ) : ℝ) = x i / k.sc then
      P.gate a.1 (P.Y s a.2 (P.sl j fun i => ⌊x i / k.sc⌋))
    else min (P.gl k a.1 * Real.exp S) (P.gl k a.1 * Real.exp k.Smax)

def KeyB (k : Cst) : Prop :=
  ∀ key ∈ P.Kg.support, key.ok → ∀ c, P.adm c → ∑ kk, ((P.kap kk * P.cs c key.s kk : ℤ) : ℝ) ^ 2 ≤ k.b ^ 2 * k.α

end Moulin.Proof.Window
