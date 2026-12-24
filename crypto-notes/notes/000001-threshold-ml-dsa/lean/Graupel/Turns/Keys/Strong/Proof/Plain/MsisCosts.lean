import Graupel.Proof.Tamper.Strong.MsisCounts
import Graupel.Turns.Keys.Strong.Proof.Tokens.MsisCosts
import Graupel.Turns.Keys.Strong.Statement.Plain
/-! # After key generation, the strong forms of Graupel: the counts of the reduction to MSIS -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Common Common.Threshold Common.Hop Graupel.Proof
open Graupel.Proof.Whole (Pays costs_call costs_of_calls costs_ite)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party) (n : ℕ) {d : ℕ}

/-- The reduction never calls the hash of its problem, whatever the weight w of such a call. -/
theorem pays_msis {w : Bytes → ℕ} :
    Pays (msis F T N o C n) w d (fun x => if isOracle o x then d else 8960 * d) (d * 3) (d * (7 * 1 * n)) := by
  refine pays_toMsis (fun a z => ?_) (fun ρ => costs_of_calls (c := fun _ => true) ?_ fun _ => (mul_one d).ge)
    (Tamper.Strong.Front.costs_answer F T N) fun _ => costs_call _ le_rfl
  · cases z
    case expandA => exact costs_ite (fun _ => trivial) (costs_call _ le_rfl)
    all_goals exact costs_call _ le_rfl
  · exact fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
theorem profile_msis : (msis F T N o C n).Profile (isOracle o) (fun _ => false) fun _ => 1 := by
  refine profile_toMsis fun a z j => ?_
  cases z
  case expandA => simp only [OneMore.planted]; split_ifs; exacts [trivial, weigh_side _ le_rfl]
  all_goals exact weigh_side _ le_rfl
theorem asks_msis (A : Caller F T N o Graupel.Many) (a) : Asks ((msis F T N o C n).run A a) 0 :=
  ((Crew.costs_run (pays_msis F T N o C n (d := 0) (w := fun _ => 1)) (n := 0)
    (fun i => (Crew.Priced.free (A i)).weaken (fun x => by split_ifs <;> rfl) le_rfl) a).mono (by simp)).calls fun _ => le_rfl
end Graupel.Turns.Keys.Strong.Plain
