import Sylvanite.Spec.Math.Uc.QForeignDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
/-!
Pieces of a context of the foreign hop when `Z` is a fixed function: a register with an ancilla, the queries `mixQ`
and `mixT`, and the instrument `clear` that empties the ancilla.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

/-! ### A register with an ancilla -/
section Ext
variable {Q : Type} (M : Reg Q) {X : Type} [Fintype X] [DecidableEq X] (x₀ : X)
@[reducible] noncomputable def Reg.ext : Reg Q where
  W := M.W × X
  D := M.D
  init := ⟨fun b => if b.2 = x₀ then M.init.1 b.1 else 0, by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) M.init.2
    rw [Finset.sum_eq_single x₀] <;> simp +contextual⟩

variable {M} [DecidableEq Q]
variable {x₀}

/-- The instrument on the first factor. -/
noncomputable abbrev Instr.ext (I : Instr M.W) (x₀ : X) : Instr (M.ext x₀).W :=
  I.onLeft (Equiv.refl _)

end Ext

namespace Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N : Type} [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A] [DecidableEq A]
  [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N] {M : Reg (Q3 K T Z)}
  {α : Type}
variable (A M) in
/-- The register over `K`, with a place for the answer of one classical query to `T`. -/
noncomputable abbrev base : Reg K := M.left.ext (none : Option A)

/-- The input in `T`. -/
def inT : Option (Q3 K T Z) → Option T
  | some (.inr (.inl t)) => some t
  | _ => none

/-- A query of the context. -/
noncomputable def mixQ (H₀ : ∀ z, RZ z) (q : Query (R3 RK A RZ) M) :
    Mixed RK (base A M) (fun _ : T ⊕ N => A) Finset.univ where
  q H :=
    { at' b := (q.at' b.1).bind Sum.getLeft?
      σ G := Equiv.prodCongr (q.σ (joinH G (joinH (fun t => H (.inl t)) H₀))) (Equiv.refl _)
      dom b := (q.left (joinH (fun t => H (.inl t)) H₀)).dom b.1
      reads G G' b h := Prod.ext ((q.left (joinH (fun t => H (.inl t)) H₀)).reads G G' b.1 h) rfl
      keeps G b := (q.left (joinH (fun t => H (.inl t)) H₀)).keeps G b.1 }
  rgt b := (inT (q.at' b.1)).map .inl
  same _ _ := rfl
  dom _ _ _ := Finset.mem_univ _
  reads G H H' b h := Prod.ext (q.reads _ _ b.1 fun c e => by
    rcases c with c | t | z
    · rfl
    · exact h (.inl t) (by simp [e, inT])
    · rfl) rfl
  keeps G H b := by simp [q.keeps]

/-- Writes the value at `t` into the ancilla. -/
noncomputable def mixT (t : T) : Mixed RK (base A M) (fun _ : T ⊕ N => A) Finset.univ where
  q H :=
    { at' _ := none
      σ _ := Equiv.prodCongr (Equiv.refl _) (Equiv.swap none (some (H (.inl t))))
      dom _ _ h := by cases h
      reads _ _ _ _ := rfl
      keeps _ _ := rfl }
  rgt _ := some (.inl t)
  same _ _ := rfl
  dom _ _ _ := Finset.mem_univ _
  reads G H H' b h := by simp [h _ rfl]
  keeps _ _ _ := rfl

/-- The operator that finds `o` in the ancilla and clears it. -/
noncomputable def clearK {W : Type} (o : Option A) : Lin (W × Option A) where
  toFun ψ b := if b.2 = none then ψ (b.1, o) else 0
  map_add' ψ φ := by funext b; by_cases h : b.2 = none <;> simp [h]
  map_smul' c ψ := by funext b; by_cases h : b.2 = none <;> simp [h]

theorem nsq_clearK {W : Type} [Fintype W] (ψ : Vec (W × Option A)) :
    ∑ o, nsq (clearK o ψ) = nsq ψ := by
  classical
  simp only [nsq, Fintype.sum_prod_type, clearK, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => ?_
  rw [Finset.sum_eq_single none] <;> simp +contextual

variable (A M) in
noncomputable def clear : Instr (base A M).W := Instr.ofLin clearK nsq_clearK

/-- The answer that an outcome of `clear` stands for. -/
noncomputable def cleared (j : Fin (clear A M).n) : A :=
  ((Fintype.equivFin (Option A)).symm j).getD (Classical.arbitrary A)

end Foreign
end Sylvanite.Quantum
