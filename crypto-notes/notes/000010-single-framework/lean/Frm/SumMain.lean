import Frm.SumRun
import Frm.SumFreshMain
import Frm.SumMaskMain
namespace Frm.Sum
open Skel Comp
variable {Pt Pb In Sl X X₀ U O HX HY A C A' C' : Type} {δ : Rat} (Γ : Prg Pt Pb In Sl X O HX HY) (kind : Nat → Kind) (P : Pol Pt)
  (h1 : Γ.once = true) (hL : Local Γ) (B : BoxPar Pt X O) (hc : B.cor = P.cor) (hB : Reads B)
  (Q' : GReq Pt (Lab Sl In) X O → Prop) (uY : List HY) (d : Dist O)
  {R : Res (GH Pt (Lab Sl In) X O) (BB Pb O) A' C'} {σ : Simu A' C' _ _}

noncomputable def simAll (σ : Simu A' C' ((BN Pt (Lab Sl In) X O ⊕ GN Pt (Lab Sl In) X O) ⊕ A)
    ((BD Pt (Lab Sl In) X O ⊕ GD Pt (Lab Sl In) X O) ⊕ C)) :=
  (((σ.left HX HY).right (Pt × Act Sl In O) Unit).comp (simS Γ kind P B Q' A C)).comp (simT Γ kind d A C)
include h1 hc hB in
/-- On any MPC layer for F_sum, the parties realize the ideal execution with reports. -/
theorem engine_steered {S : Src Pt Pb X A C} (h : Realizes δ R σ ((gbox B Q').on S)) :
    Realizes δ (schemeS Γ kind P uY R) (((σ.left HX HY).right _ _).comp (simS Γ kind P B Q' A C)) (steered Γ kind none P B.x0 uY S) := by
  have := (h.parL (oracle uY)).serial (runS Γ kind P) (sums_steered Γ kind P h1 B hc hB Q' uY S)
  rwa [Rat.add_zero] at this
include h1 hL hc hB in
theorem join {S : Src Pt Pb X A C} (h : Realizes δ R σ ((gbox B Q').on S))
    (k : Le 0 (steered Γ kind none P B.x0 uY S) (steered Γ kind (some d) P B.x0 uY S)) :
    Realizes δ (schemeS Γ kind P uY R) (simAll Γ kind P B Q' d σ) (ideal Γ P B.x0 uY S) := by
  have := (engine_steered Γ kind P h1 B hc hB Q' uY h).trans (k.realizes (fresh_ideal Γ kind P h1 hL d B.x0 uY S))
  rwa [Rat.add_zero, Rat.add_zero] at this
include h1 hL hc hB in
/-- **Only the first step is a plain sum**; each later step is conditional or only claimed. No echo, any source. -/
theorem gated_plain (hk : ∀ n, 2 ≤ n → kind n ≠ .sum) {S : Src Pt Pb X A C} (h : Realizes δ R σ ((gbox B Q').on S)) :
    Realizes δ (schemeS Γ kind P uY R) (simAll Γ kind P B Q' d σ) (ideal Γ P B.x0 uY S) :=
  join Γ kind P h1 hL B hc hB Q' uY d h (steered_plain S uY Γ kind P B.x0 hk d)
def first : Nat → Kind := fun n => if n = 1 then .sum else .gated
/-- Two plain sums, then conditional sums. -/
def twoSums : Nat → Kind := fun n => if n ≤ 2 then .sum else .gated
include h1 hL hc hB in
/-- **A sum in place of the echo.** A program of depth one makes one request, which is not conditional. -/
theorem sum_once {S : Src Pt Pb X A C} (h : Realizes δ R σ ((gbox B Q').on S)) :
    Realizes δ (schemeS Γ first P uY R) (simAll Γ first P B Q' (.pure Γ.o0) σ) (ideal Γ P B.x0 uY S) :=
  gated_plain Γ first P h1 hL B hc hB Q' uY _ (fun n hn => by unfold first; rw [if_neg (by omega)]; exact fun z => nomatch z) h
include h1 hL hc hB in
/-- **Conditional release.** Steps after the first may open as plain sums on reported values if they are masked. -/
theorem gated_realizes {D : Dist U} {emb : U → Nat → X₀ → X} (M : Masked Γ kind D emb B.x0 d) {S : Src Pt Pb X₀ A C}
    (h : Realizes δ R σ ((gbox B Q').on (withMask S D emb))) :
    Realizes δ (schemeS Γ kind P uY R) (simAll Γ kind P B Q' d σ) (ideal Γ P B.x0 uY (withMask S D emb)) :=
  join Γ kind P h1 hL B hc hB Q' uY d h (steered_masked M S uY P)

end Frm.Sum
