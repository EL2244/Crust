import ExactSeeds.Statement.Simulator
/-! # The premises of the reduction to the online game can be met -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common

/-- Three holders, all online, of whom one may be corrupt and two approve. Kept parts are carried, and a gate is spent with the
Verdict before Low. -/
def amongThree : Profile where
  N := 3
  f := 1
  M := 3
  T := 3
  approvers := 2
  σ := design
  fixed := false
  carry := true
  fast := false
  approval := false
  late := false
  Opens O _ P := P = O
/-- Four holders, all online, of whom one may be corrupt and two approve. Runs take the short schedule, a gate is spent only in the
round of Low, and any three senders open a place of Low. -/
def amongFour : Profile where
  N := 4
  f := 1
  M := 4
  T := 4
  approvers := 2
  σ := design
  fixed := true
  carry := true
  fast := true
  approval := true
  late := true
  Opens O _ P := P = O ∨ 3 ≤ #P

theorem amongThree_valid : amongThree.Valid where
  online := by decide
  approvers := by decide
  meet := .inr (by decide)
  fast := nofun
  approval := nofun
  late := nofun
  opens O _ := ⟨rfl, fun P _ P' _ h e e' => by
    rw [show P = O from e, show P' = O from e', inter_self, h]; decide⟩
  small := by decide
theorem amongFour_valid : amongFour.Valid where
  online := by decide
  approvers := by decide
  meet := .inl rfl
  fast _ := by decide
  approval _ := rfl
  late _ := ⟨rfl, by decide⟩
  opens O _ := ⟨.inl rfl, fun P hP P' hP' h e e' => by
    have h4 : #O = 4 := h
    have big {S : Finset (Fin amongFour.N)} (e : S = O ∨ 3 ≤ #S) : 3 ≤ #S := e.elim (fun q => by rw [q, h4]; decide) id
    have u := card_le_card (union_subset hP hP')
    have := card_inter_add_card_union P P'
    have := big e
    have := big e'
    show 1 < _
    omega⟩
  small := by decide

/-- The premises of the reduction can be met at the design's slots, with one corrupt holder: among three holders with the gate
spent at the Verdict, and among four with the short schedule and the late mark of gates, where three of four senders open Low. -/
theorem profiles : ∀ late : Bool, ∃ (Γ : Profile) (C : Finset (Fin Γ.N)), Γ.Valid ∧ Γ.late = late ∧ Γ.σ = design ∧
    Γ.carry = true ∧ #C = Γ.f ∧ 0 < Γ.f
  | false => ⟨amongThree, {⟨0, by decide⟩}, amongThree_valid, rfl, rfl, rfl, rfl, by decide⟩
  | true => ⟨amongFour, {⟨0, by decide⟩}, amongFour_valid, rfl, rfl, rfl, rfl, by decide⟩
end ExactSeeds.Witness
