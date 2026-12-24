import QuantumEngine.NameLayerStatement
/-! Name layers: depth of a tree, and single queries as layers of width one. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y Pt Val Pl : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [LinearOrder X]
variable {Lab : Type}
/-- On every path at most L lookups ask a place outside sh, and at most L₂ a place in sh. -/
def Tr.Dep (sh : Pl → Prop) : Tr Pl X Y Lab → ℕ → ℕ → Prop
  | .ret _, _, _ => True
  | .ask π _ k, L, L₂ => ∀ a, if sh π then 0 < L₂ ∧ (k a).Dep sh L (L₂ - 1) else 0 < L ∧ (k a).Dep sh (L - 1) L₂
theorem Tr.Dep.wt {sh : Pl → Prop} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {t : Tr Pl X Y Lab} :
    ∀ {L L₂}, t.Dep sh L L₂ → t.Wt (fun π => if sh π then b else a) (L * a + L₂ * b) := by
  induction t with
  | ret l => intro L L₂ _; show 0 ≤ _; positivity
  | ask π y k ih =>
    intro L L₂ h x
    have h := h x
    by_cases c : sh π
    · rw [if_pos c] at h
      convert ih x h.2 using 1
      simp only [if_pos c, Nat.cast_pred h.1]; ring
    · rw [if_neg c] at h
      convert ih x h.2 using 1
      simp only [if_neg c, Nat.cast_pred h.1]; ring
/-- A program with single name queries, as one with layers. -/
def Two.wide (𝒯 : Two W X Y Pt Val) : Wide W X Y Pt Val :=
  { 𝒯 with
    nad := fun t w => {𝒯.nad t w}
    wd := fun _ => 1
    wide := fun _ _ => (card_singleton _).le
    n := fun t D => qm (𝒯.nad t) (𝒯.n t) D
    keep := fun t D w w' ne => by rw [show 𝒯.nad t w = 𝒯.nad t w' by by_contra c; exact ne (if_neg c)]
    nloc := fun t D x y w w' h => by
      simp only [qm, Matrix.of_apply]
      split_ifs with c
      exacts [by rw [c, Function.update_of_ne fun e => h (mem_singleton.2 e.symm)], rfl] }
theorem Two.wide_real (𝒯 : Two W X Y Pt Val) : 𝒯.wide.real = 𝒯.real := by
  have : ∀ D g t, 𝒯.wide.vec D g t = 𝒯.vec D g t := fun D g t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Wide.vec, Two.vec, ih]; rfl
  funext H g; exact this _ _ _
/-- One lookup, with its answer as the value. -/
def oneR (pl : X → Pl) (π : Pl) (y : Y) : Reading pl Y Pt Val (WithTop X) 1 where
  rd _ _ := .ask π y .ret
  own _ _ _ := rfl
  few _ _ _ _ := by simp only [Tr.count]; split_ifs <;> simp

end QueryEngine
