import RobustTables.Proof.Joined.Game.Counts
import RobustTables.Proof.Joined.Game.Ends

/-! # The signatures of a forger, counted apart from the other moves, and the step for the whole game -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Costs costs_iff)
open RobustTables.Sworn.Counting (costs_lift costs_talk signs forger_calls)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Counting
variable (U : Sets p.Party p.f) (Q : ℕ) (key : Key)

/-- Only the moves `prove` and `sign` ask for a signature, and each asks for one at most. -/
theorem signs_host {w : (J.R.words C).Table} {t : (J.R.tallying C).Table} {α : Type} {A : J.Player C α} {g : ℕ} (hA : A.Signs g) (s) :
    Costs (atop J C (fun _ => 0) 1) (A.serve (host U w t Q key) s) g := by
  refine Costs.serve ?_ (costs_iff.2 hA) _
  rintro (z | x) ⟨s, K, O⟩
  · exact (costs_port (Costs.zero ..)).map
  have h := true_priced (J := J) (C := C) (w := w) (t := t) key s
  cases x with
  | move x => exact (costs_port (Costs.zero ..)).map
  | ask z => exact Costs.map (costs_port (h.extra z)).map
  | pairs => exact Costs.map (costs_port h.keys).map
  | keys => exact Costs.map (costs_service _ le_rfl).map
  | secret j => exact Costs.map (Costs.ite (costs_service _ le_rfl).map trivial)
  | fix => trivial
  | prove j y => exact Costs.map (costs_proving h U _ O 1 j y)
  | answer l z σ => exact Costs.map (costs_answering h U _ O 1 l z σ).map
  | sign j l y mine ψ => exact Costs.map (costs_signing h 1 j l y mine ψ).map
  | point i j l y ψ ψ' σ σ' => exact Costs.map (costs_pointing h U O 1 False i j l y ψ ψ' σ σ').map
theorem signs_tested {α : Type} {A : J.Player C α} {g : ℕ} (hA : A.Signs g) (test) :
    Costs (Sum.elim (fun _ => 0) (signs J.Y 1)) (tested U Q key A test) g := by
  refine (Costs.sample _ 0).bind (fun w => (Costs.sample _ 0).bind (fun t => (Costs.sample _ 0).bind (fun k =>
    Costs.bind (a := g) (b := 0) (Costs.via ?_ (signs_host U Q key hA _)) (fun _ => Costs.map (Costs.via ?_ (Costs.zero ..))) le_rfl)
    (zero_add _).le) (zero_add _).le) (zero_add _).le
  · rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
    · exact Costs.call le_rfl
    · exact Costs.ite (costs_talk (flat C S) (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
    · trivial
  · exact fun _ => costs_lift (Costs.zero ..)
end Counting
open Counting Ending

/-- Each forger asks for no more signatures than the adversary makes moves `prove` or `sign`. -/
theorem signatures : JoinedSigns := fun _ _ _ _ _ _ U Q _ => ⟨fun A hA => forger_calls (by
    rw [whole_eq]
    exact (Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => signs_tested U Q key (hA w) _) (zero_add _).le) (zero_add _).le),
  fun key _ _ test hA => forger_calls (signs_tested U Q key hA test)⟩

/-- The step beside logged signatures, summed over the key and its masked values. -/
theorem joinedReduces_of (logs : Logs) : JoinedReduces := by
  intro p X J _ _ C U Q ε ν A h h' m fine ok calls
  have a₁ := slack_le fine h' m (PMF.apply_ne_top _ _) (whole_le logs Q ν A fine ok calls)
  have a₂ := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C (fun _ => unif Out) ν)).1 (Knit.whole U Q A)
  refine ⟨?_, fun v => unsworn_calls U (calls v), forger_calls ?_⟩
  · rw [Run.pr_random]
    simp only [Knit.price, Env.Pr] at a₂ ⊢
    linarith
  · rw [whole_eq]
    exact (Costs.sample _ 0).bind (fun key => (Costs.sample _ 0).bind (fun w => costs_tested U Q key (calls w) _) (zero_add _).le) (zero_add _).le

attribute [local irreducible] Pr Env.Pr Firm.reduce Law.Calls Knit.price Knit.unsworn Knit.whole Course.unshown Course.shownGame Course.price forger latticeTerm floor
  factors Course.Player.Calls in
/-- That step, followed by the bound for the run in MLWE and SelfTargetMSIS, read at the counts of the simulator. -/
theorem joinedLattices_of (a : JoinedReduces) (r : ShownStep) (b : ToLattices) : JoinedLattices := by
  intro p X J _ _ d C U Q ε z A h h' m fine ok fit dev hQ calls
  obtain ⟨e, c, -⟩ := a p X J C U Q ε (MoulinTables.drawn 17 d) A h h' m fine ok calls
  obtain ⟨e₁, c₁⟩ := r p X J.R C U Q ε (MoulinTables.drawn 17 d) _ _ _ _ fine ok.course ok.least c
  obtain ⟨e₂, c₂⟩ := b p X d C U.1 Q ε z _ _ _ _ fine fit dev hQ c₁
  exact ⟨e.trans ((add_le_add le_rfl (e₁.trans (add_le_add le_rfl e₂))).trans_eq (add_assoc ..).symm), c₂⟩

end RobustTables.Knitting
