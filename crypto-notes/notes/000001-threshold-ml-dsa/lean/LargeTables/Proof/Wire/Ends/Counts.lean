import LargeTables.Proof.Wire.Ends.Defs
import MoulinCores.Proof.Many

/-! # Counts of calls: the caller of the board -/
noncomputable section
namespace LargeTables.Wire.Ends
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
variable {p : Profile} {R : Rings p}

theorem partCounts : PartCounts := fun p R C C' Q W ν start A g h h' m hA => by
  let c : Post R → ℕ := fun x => (counted x).toNat
  let c' : Bytes ⊕ Turn R → ℕ := fun | .inl _ => 0 | .inr _ => 1
  have hs (j l J ch) : Costs c (post (R := R) (.send j l J ch)) 0 := Costs.call le_rfl
  have h1 (x) : Costs c (post (R := R) x) 1 := Costs.call (Bool.toNat_le _)
  have all (w) : Costs c' (A w) (h' + m) := by
    have a := costs_iff.2 (hA w).2.1; have b := costs_iff.2 (hA w).2.2
    refine (a.add b).mono (fun x => ?_) le_rfl
    rcases x with z | _ | _ | _ | _ | (z | _ | _ | _ | _) <;> simp [c']
  refine costs_iff.1 ((Costs.sample _ 0).bind (fun y => Costs.bind (Costs.serve ?_ (all y.2) _) (fun r => Costs.sample _ 0) (b := 0) le_rfl) (by omega))
  rintro (z | _ | y' | y' | ⟨j, y'⟩ | x) s
  · trivial
  · exact Costs.sample _ _
  · trivial
  · exact (Costs.sample _ _).map
  · trivial
  show Costs c (outerMove g C C' Q ν y.1 x s) 1
  rcases x with z | ⟨j, a⟩ | ⟨j, n, numbers, count, π⟩ | ⟨j, n, i, k⟩ | x
  · exact (h1 _).map
  · refine Costs.le (a := 0) (Costs.ite ?_ trivial) (Nat.zero_le _)
    exact Costs.ite (hs ..).map ((Costs.sample _ 0).map.bind (b := 0) (fun _ => (hs ..).map) le_rfl)
  · simp only [outerMove]
    cases s.desk.book.next j n numbers count with
    | none => trivial
    | some o =>
      exact Costs.ite ((h1 _).bind (b := 0) (fun _ => Costs.ite (hs ..).map trivial) le_rfl) (Costs.le (a := 0) (Costs.ite (hs ..).map trivial) (Nat.zero_le _))
  · simp only [outerMove]
    cases s.desk.shown j n i with
    | none => trivial
    | some v => exact (h1 _).map
  · cases x with
    | plus => exact (Costs.sample _ _).map
    | list => exact (Costs.sample _ 0).bind (b := 0) (fun _ => Costs.ite (hs ..).map trivial) (Nat.zero_le _)
    | number =>
      refine (Costs.sample _ 0).bind (b := 0) (fun r => ?_) (Nat.zero_le _)
      cases r.1 with
      | none => trivial
      | some o => exact (hs ..).map
    | _ => trivial

end LargeTables.Wire.Ends
