import RobustTables.Proof.Coded.Counts

/-! # Accounts on finite data: signatures, counted apart from the other moves -/
noncomputable section
namespace RobustTables.Coded.Sworn.Counting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Costs costs_iff)
open RobustTables.Sworn.Counting (costs_lift signs forger_calls)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}

theorem signs_host (C' Q key) {α : Type} {A : Player Y C α} {g : ℕ} (hA : A.Signs g) (s) :
    Costs (atop Y C (fun _ => 0) 1 0) (A.serve (host C' Q key) s) g := by
  refine Costs.serve ?_ (costs_iff.2 hA) _
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (Costs.zero ..)).map
  have h := true_priced (Y := Y) (C := C) (c := fun _ => 0) (k := 0) (fun _ => rfl) (fun _ => le_rfl) key s
  cases x with
  | move x b =>
    refine Costs.ite trivial ?_
    cases x <;> exact (costs_port (Costs.zero ..)).map
  | ask z => exact Costs.map (costs_port (h.extra _)).map
  | known z => exact Costs.map (costs_port (h.known _)).map
  | pairs => exact Costs.map (costs_port (h.extra _)).map
  | keys => exact Costs.map (costs_service _ le_rfl).map
  | secret j => exact Costs.map (Costs.ite (costs_service _ le_rfl).map trivial)
  | fix => trivial
  | prove j y => exact Costs.map (costs_proving h C' s.1 O j y)
  | answer l z σ => exact Costs.map ((costs_answering h C' s.1 O l z σ).le (by simp)).map
  | sign j l y mine ψ => exact Costs.map (costs_signing h j l y mine ψ).map
  | point i j l y ψ ψ' σ σ' => exact Costs.map (costs_pointing h C' O False i j l y ψ ψ' σ σ').map
theorem signs_tested (C' Q key) {α : Type} {A : Player Y C α} {g : ℕ} (hA : A.Signs g) (test) :
    Costs (Sum.elim (fun _ => 0) (signs Y 1)) (tested C' Q key A test) g := by
  refine After.costs_aside _ (Costs.via (c := Sum.elim (fun _ => 0) (signs Y 1)) ?_ ?_)
  · rintro ((z | z) | z)
    · exact costs_lift (Costs.call le_rfl)
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact costs_lift (Costs.call le_rfl)
  · exact Costs.bind (a := g) (b := 0) (costs_steps (a := 0) (fun _ => rfl) (fun _ => le_rfl) (signs_host C' Q key hA _))
      (fun _ => costs_lift (Costs.zero ..)) le_rfl

end RobustTables.Coded.Sworn.Counting
namespace RobustTables
open Coded.Sworn.Counting
open MoulinCores (Costs)
open RobustTables.Sworn.Counting (forger_calls)

theorem codedSigns : CodedSigns := fun _ _ _ _ _ _ C' Q _ =>
  ⟨fun _ hA => forger_calls ((Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => signs_tested C' Q key (hA w) _) (zero_add _).le) (zero_add _).le),
    fun key _ _ test hA => forger_calls (signs_tested C' Q key hA test)⟩

end RobustTables
