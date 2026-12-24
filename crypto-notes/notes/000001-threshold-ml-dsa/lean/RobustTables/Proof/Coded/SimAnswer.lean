import RobustTables.Proof.Coded.SimRest
import RobustTables.Proof.Coded.Shared

/-! # The simulator on finite data: answers of holders -/
noncomputable section
namespace RobustTables.Coded.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Firm Firm.Ledger
open RobustTables.Sworn (lowered logged)
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
namespace Sim
variable {T : Y.Streams C}
theorem pair_elim {α α' β β' γ : Type} {f : α → γ} {f' : α' → γ} {P : α → Prop} (o : Option β) (g : β → β') {x x' k k'} (h : o = none → Pair T x x' f f' P)
    (h' : ∀ v, o = some v → Pair T (k v) (k' (g v)) f f' P) : Pair T (o.elim x k) ((o.map g).elim x' k') f f' P := by
  cases o with
  | none => exact h rfl
  | some v => exact h' v rfl
theorem pair_answer {j sm l K y y'} (e : y' 0 = y 0) : Pair T (act (.answer j sm l K y)) (Ledger.act (.answer j sm l y')) id id fun _ => True := fun L b => by
  obtain ⟨N, a, c⟩ := high_answer L b j sm l y'
  refine ⟨.of_eq ?_, yields_true _⟩
  rw [c, low_answer, Functor.map_map, Functor.map_map]
  simp only [a, e]
end Sim
open Sim

theorem simAnswer_of (tests : CodedTests) (points : Points) : SimAnswer := by
  rintro p X _ Y _ C C' T x s O L b ok ⟨l, z, σ, rfl⟩ good
  refine call_of_pair T (of_served (go_served (.answer l z.read σ) _) (pair_deed (pair_still good ?_))) L b
  refine pair_elim O.fixed (fun n => (n.side, n.streams T)) (fun _ => pair_pure rfl trivial) fun n _ => ?_
  refine pair_ite (and_congr_right' (and_congr_right' (admits_iff tests ok z).symm)) (fun _ => ?_) fun _ => pair_pure rfl trivial
  refine pair_port (via_summary T _ _) fun sm => pair_service fun a => pair_ite Iff.rfl (fun _ => ?_) fun _ => pair_pure rfl trivial
  refine pair_port (via_world T _ _ _) fun W => pair_known (reads_masksAt _ (via_known T _) n _) (pair_known (via_veilAt T _ n _) (pair_map ?_))
  have e := points p X Y C C' z (n.streams T) W sm 0 (readOf (G := Y.accounting C) (fun y => (n.streams T).1 y.1 y.2) z.labels) 0
    fun y hy => ⟨readOf_mem _ hy, rfl⟩
  intro L b
  refine ⟨?_, yields_true _⟩
  have := (pair_answer (T := T) (j := z.prover) (sm := sm) (l := l) (K := z.labels) e L b).1.map fun r => (some r.1, r.2)
  rwa [Functor.map_map, Functor.map_map] at this

end RobustTables.Coded.Sworn
