import Graupel.Proof.Resharing.KeySends
import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.TwoSignCoreFlag
open Common.Hop
/-! # Graupel across resharing: the counts of the reduction to one capsule -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays byMark sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via costs_serve costs_drawn costs_sample)
open Graupel.Solver (Counted shaped_profile calls_closed)
variable {E : Evaluator} {L : Line} {kem : Kem} {d p : ℕ}
attribute [local irreducible] rings
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
attribute [local irreducible] Proof.Whole.Costs Law.Calls
theorem pays_toCca (s : Seat L) (j : ℕ) : Pays (toCca (kem := kem) s j) (fun _ => p) d (fun _ => p) 0 0 := by
  refine ⟨fun y => ?_, fun x t => ?_, fun _ _ => ?_⟩
  · exact costs_map (costs_each (n := 128 * 0) fun _ => costs_each (n := 0) fun _ => costs_sample _)
  · obtain ⟨y, t⟩ := t
    rcases x with e | ⟨e, c⟩ <;> simp only [toCca]
    · exact costs_ite (fun _ => costs_pure) (costs_drawn fun _ => costs_drawn fun _ => costs_pure)
    · split
      exacts [costs_pure, costs_ite (fun _ => costs_map (costs_call _ le_rfl)) costs_pure]
  · exact costs_pure
theorem toCca_asks (s : Seat L) (j : ℕ) {B : (Seat L → kem.EK) → Keys.Ask L kem} {q} (h : ∀ x, Law.Calls Keys.KemCall.isDec (B x) q) (y) :
    Law.Calls (fun _ => true) ((toCca s j).run B y) q := by
  refine Keys.calls_aside _ (calls_le (n := 0) (Law.calls_map.2 (calls_each (n := 128 * 0) fun _ => calls_each (n := 0) fun _ =>
    calls_sample _)) (fun z => calls_add (m := 0) (Graupel.Out.Mu.calls_serveBy (fun x t => ?_) (h _) _) fun _ => calls_pure _) (by omega))
  obtain ⟨y, t⟩ := t
  rcases x with e | ⟨e, c⟩ <;> simp only [toCca]
  · exact calls_ite (calls_pure _) (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (calls_sample _)
      fun _ => calls_pure _)
  · split
    exacts [calls_pure _, calls_ite (Law.calls_map.2 (calls_call _ le_rfl)) (calls_pure _)]
attribute [local irreducible] toCca
namespace Solver
theorem run_cca (A : Adversary F) (s : Seat L) (j : ℕ) :
    (cca F C moment s j).run A = (toCca s j).run ((toKem F C).run (caller F C moment A)) :=
  (composes ..).trans (composes ..)
theorem pays_cca (s j) : Pays (cca F C moment s j) (fun _ => p) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * d) (512 * (p + 2 * d) + d)) (0 + 0 + d * 3) (d * 4 + (0 + 0)) :=
  (pays_players F C (calls_verdict F moment _)).comp ((pays_toKem F C).comp (pays_toCca s j))
theorem ccaRows : CcaRows := fun E L kem F C moment s j => by
  have asks (A : Adversary F) (x) : Asks ((cca F C moment s j).run A x) (2 ^ 40) := by
    rw [run_cca]
    exact toCca_asks s j (fun y => Law.calls_mono (Keys.toKem_decs F C _ (Keys.caller_sendFrom F C moment A) y) (by norm_num)) x
  refine ⟨fun A => ⟨run_cca F C moment A s j, asks A⟩, fun B q d h M caps' sends a => ?_⟩
  have t : Graupel.Solver.Counted (cca F C moment s j) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_players F C _, rfl⟩, (pays_cca F C moment (d := 1) (p := 0) s j).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  exact t.row caps' (by omega) (asks _) a
end Solver
end Graupel.Reshare
