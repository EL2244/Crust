import Graupel.Keygen.Joins.Proof.Solvers.Forms
import Graupel.Flat.Proof.Costs.Steps
/-! # The calls of the flat form as a later game -/
noncomputable section
namespace Graupel.Flat.Tamper.Joins
open Classical Function Common Common.Threshold Graupel.Keygen.Joins.Paths
open Graupel.Keygen.Links.Counts (Full)
open Graupel.Proof.Whole (costs_call costs_map costs_add costs_le costs_ite costs_each)
open _root_.Graupel.Flat.Count (Weighs)
variable {E : Evaluator}

theorem step_full (p : Secrets) (s : State E) (r x) : Full (step (.own p) s r x) := by
  unfold step Acts.toss Acts.tell Acts.close Acts.shake Acts.own pick firstPick matrices forEach digest pad coins
  dsimp only
  repeat' first
    | with_reducible first
      | exact .pure _ | exact .call _ | exact .unif | refine .ite ?_ ?_ | refine .bind ?_ fun _ => ?_ | refine .map ?_
      | refine .each fun _ => ?_ | refine .elim ?_ fun _ => ?_ | refine .mapM (fun _ => ?_) _
    | split
/-- Only a call of an oracle weighs. -/
def oracleRate : Call E → ℕ | .oracle _ => 1 | _ => 0
theorem own_rate (p : Secrets) : Flat.Count.Rated (.own p) (oracleRate (E := E)) ⟨1, 0, 1, 0, 1, 0, 0, 0, 5⟩ := by
  have c (s u x) : Weighs (oracleRate (E := E)) (coins p s u x) 0 := costs_call _ le_rfl
  have d (S m x) : Weighs (oracleRate (E := E)) (pad p S m x) 0 :=
    costs_map (costs_each (n := 0) fun _ => costs_ite (fun _ => costs_call _ le_rfl) trivial)
  have o (z : Inner) : Weighs (oracleRate (E := E)) (call (Call.oracle (.inl (.inner z))) : Code E _) 1 := costs_call _ le_rfl
  exact ⟨fun _ => costs_call _ le_rfl, fun _ => costs_call _ le_rfl,
    fun _ _ _ => costs_le (m := 1) (c ..) (fun _ => costs_map (costs_call _ le_rfl)) le_rfl, fun _ _ _ _ => trivial,
    fun _ _ _ _ => costs_map (costs_call _ le_rfl), fun _ _ _ => costs_add (c ..) fun _ => costs_map (d ..),
    fun _ _ _ _ => costs_add (c ..) fun _ => costs_map (d ..), fun _ _ _ _ => costs_add (c ..) fun _ => costs_map (d ..),
    fun _ _ _ => costs_le (Flat.Count.matrices (d := 1) o ..) (fun _ => costs_add (c ..) fun _ =>
      costs_add (c ..) fun _ => costs_add (d ..) fun _ => costs_add (m := 0) (d ..) fun _ => trivial) le_rfl⟩
theorem step_all (F : Primitives E) (T N i r x c s) : All ((scheme F T N).step i r x c s) 1792 := by
  refine raised (elim fun y => (coded (step_full ..) ((own_rate _).step (by simp [Flat.Count.Rate.Covers]) ..) fun y => ?_).map)
  cases y; exacts [one _, trivial, trivial]
theorem route_one (z) : All (route z) 1 := by unfold route; split <;> exact one _
theorem _root_.Graupel.Keygen.Joins.flatLight : Graupel.Keygen.Joins.FlatLight := fun E F T N C D => by
  suffices h : (signing F T N C D).Moves 1794 ∧ (signing F T N C D).Ends 4 from
    ⟨over_moves (fun _ => one _) h.1, over_ends (fun _ => one _) h.2, h⟩
  refine ⟨?_, fun _ _ => (All.via ?_ route_one).map⟩
  · rintro (⟨i, r, x⟩ | z) ⟨u, g⟩
    swap; · exact (route_one z).map
    refine .ite (All.via (Prog.Calls.bind_le (a := 2) (b := 1792) ?_ (fun _ => ?_) le_rfl) route_one) trivial
    · exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
    · exact (step_calls _ Empty.elim (step_all F T N i r x) _).bind_le (b := 0) (fun _ => trivial) le_rfl
  · exact (valid_calls _ (fun _ _ _ _ => checked (fun _ => one _) ..) ..).bind_le (b := 0) (fun _ => trivial) le_rfl
end Graupel.Flat.Tamper.Joins
