import Model.Skel.FSMain
import Model.Skel.KitEq
namespace Skel
open Dist Prog
set_option linter.unusedSectionVars false

/-- The law of d given f = r (d itself where the condition has chance zero). -/
def condOn {α β : Type} [DecidableEq β] (d : Dist α) (f : α → β) (r : β) : Dist α :=
  if h : d.Pr (fun x => decide (f x = r)) = 0 then d else
  ⟨d.atoms.map (fun p => (p.1, (d.Pr (fun x => decide (f x = r)))⁻¹ * (p.2 * ind (decide (f p.1 = r))))),
    by
      intro p hp; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
      exact Rat.mul_nonneg (inv_nonneg' (E_nonneg _ (fun _ => ind_nonneg _)))
        (Rat.mul_nonneg (d.nn s hs) (ind_nonneg _)),
    by rw [lsum_map, lsum_mul_left]; exact le_of_eq' (Rat.inv_mul_cancel _ h)⟩

theorem E_condOn {α β : Type} [DecidableEq β] (d : Dist α) (f : α → β) (r : β)
    (h : d.Pr (fun x => decide (f x = r)) ≠ 0) (g : α → Rat) :
    (condOn d f r).E g
      = (d.Pr (fun x => decide (f x = r)))⁻¹ * d.E (fun x => ind (decide (f x = r)) * g x) := by
  simp only [condOn, h, dite_false, E, lsum_map]
  rw [← lsum_mul_left]; exact lsum_congr (fun p _ => by grind)

section prod
variable {J Ev Cv : Type} [DecidableEq J]

theorem prodF_base (k : J → Dist Ev) (e₀ e₁ : J → Ev) (u : List J) (G : (J → Ev) → Rat) :
    (prodF k e₀ u).E G = (prodF k e₁ u).E (fun e => G (fun j => if j ∈ u then e j else e₀ j)) := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ (fun x => (ih _).trans (E_congr _ (fun e => ?_)))
    congr 1; funext j; unfold setAt
    by_cases a : j = i <;> simp [a]

theorem prodF_map (k : J → Dist Cv) (f : J → Cv → Ev) (c₀ : J → Cv) (u : List J)
    (G : (J → Ev) → Rat) :
    (prodF (fun j => (k j).map (f j)) (fun j => f j (c₀ j)) u).E G
      = (prodF k c₀ u).E (fun c => G (fun j => f j (c j))) := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    simp only [prodF, E_bind, E_map]
    refine E_congr _ (fun x => (ih _).trans (E_congr _ (fun e => ?_)))
    congr 1; funext j; unfold setAt
    by_cases a : j = i
    · subst a; simp
    · simp [a]

end prod

/-- The data of steps 3 to 6 (specs/moulin-signing.md, section 8) for one key.
I₀ holds x^kn, the parameter set and the void set. -/
structure Lit (I₀ Hx R1 Dt J Yb W C V Rm Z : Type) where
  /-- four nonces as one block, the noise E of each attempt, and an echo of the parameter set -/
  DX : I₀ → Dist Hx
  void : I₀ → J → Bool
  /-- the dither -/
  De : I₀ → J → Dist Dt
  /-- the mask r -/
  DR : Dist Rm
  resid : I₀ → Hx → J → Dt → R1
  lift : I₀ → Hx → J → Dt → Yb
  wOf : Yb → W
  /-- v = 6σ²θ + E + r -/
  vOf : Hx → J → C → Rm → V
  /-- b, and the response if b = 1 -/
  relE : Hx → J → Yb → C → Rm → Z
  /-- r read back from v, and the law of v -/
  rOf : Hx → J → C → V → Rm
  DV : Dist V

variable {I₀ Hx R1 Dt J Yb W Y C V Rm Z I : Type} [DecidableEq J] [DecidableEq C] [DecidableEq R1]

namespace Lit
variable (N : Lit I₀ Hx R1 Dt J Yb W C V Rm Z) (chal : Y → C) (uJ : List J)

def resLaw (i₀ : I₀) (x : Hx) (j : J) : Dist (Option R1) :=
  if N.void i₀ j then Dist.pure none else (N.De i₀ j).map (fun e => some (N.resid i₀ x j e))

def toAtt : Att I₀ (I₀ × (J → Option R1)) (I₀ × Hx × (J → Option R1)) J Yb W Y V Z where
  DH := fun i₀ => (N.DX i₀).bind (fun x =>
    (prodF (N.resLaw i₀ x) (fun _ => none) uJ).map (fun rs => (i₀, x, rs)))
  res := fun h => (h.1, h.2.2)
  void := N.void
  DY := fun h j => (condOn (N.De h.1 j) (fun e => some (N.resid h.1 h.2.1 j e)) (h.2.2 j)).map
    (N.lift h.1 h.2.1 j)
  wOf := N.wOf
  DV := N.DV
  rel := fun h j y cs v => N.relE h.2.1 j y (chal cs) (N.rOf h.2.1 j (chal cs) v)

end Lit
end Skel
