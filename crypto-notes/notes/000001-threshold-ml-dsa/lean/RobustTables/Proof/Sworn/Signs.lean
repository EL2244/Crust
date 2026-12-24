import RobustTables.Proof.Sworn.Counts

/-! # The signatures of a forger, counted apart from the other moves -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal Costs costs_iff)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Counting
variable (C' : Finset p.Party) (Q : ℕ)

/-- Only the moves `prove` and `sign` ask for a signature, and each asks for one at most. -/
theorem signs_host (key : Key) {α : Type} {A : Y.Player C α} {g : ℕ} (hA : A.Signs g) (s) :
    Costs (atop Y C (fun _ => 0) 1) (A.serve (host C' Q key) s) g := by
  refine Costs.serve ?_ (costs_iff.2 hA) _
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (Costs.zero ..)).map
  have h := true_priced (Y := Y) (C := C) key s
  cases x with
  | move x =>
    refine Costs.ite trivial ?_
    cases x <;> exact (costs_port (Costs.zero ..)).map
  | ask z => exact Costs.map (costs_port (h.extra z)).map
  | pairs => exact Costs.map (costs_port h.keys).map
  | keys => exact Costs.map (costs_service _ le_rfl).map
  | secret j => exact Costs.map (Costs.ite (costs_service _ le_rfl).map trivial)
  | fix => trivial
  | prove j y => exact Costs.map (costs_proving h C' s.1 O 1 j y)
  | answer l z σ => exact Costs.map (costs_answering h C' s.1 O 1 l z σ).map
  | sign j l y mine ψ => exact Costs.map (costs_signing h 1 j l y mine ψ).map
  | point i j l y ψ ψ' σ σ' => exact Costs.map (costs_pointing h C' O 1 False i j l y ψ ψ' σ σ').map
theorem signs_tested (key : Key) {α : Type} {A : Y.Player C α} {g : ℕ} (hA : A.Signs g) (test) :
    Costs (Sum.elim (fun _ => 0) (signs Y 1)) (tested C' Q key A test) g := by
  refine (Costs.sample _ 0).bind (fun t =>
    Costs.bind (a := g) (b := 0) (Costs.via ?_ (signs_host C' Q key hA _)) (fun _ => costs_lift (Costs.zero ..)) le_rfl) (zero_add _).le
  rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
  · exact Costs.call le_rfl
  · exact Costs.ite (costs_talk S (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
  · trivial
end Counting
open Counting

/-- Each forger asks for no more signatures than the adversary makes moves `prove` or `sign`. -/
theorem signatures : SwornSigns := fun _ _ _ _ C' Q _ => ⟨fun A hA => forger_calls (by
    rw [sworn_eq]
    exact (Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => signs_tested C' Q key (hA w) _) (zero_add _).le) (zero_add _).le),
  fun key _ _ test hA => forger_calls (signs_tested C' Q key hA test)⟩

end RobustTables.Sworn
