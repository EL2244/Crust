import Moulin.ContainsKit
import MoulinBinary.ClockQStmt
/-! Controls: as Moulin/ContainsKit, for plays that name a machine with each command. No theorem uses them. -/
namespace Threshold.Moulin.Contains
open Skel Skel.Q Classical Processor
open E2E (Y)
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc) (M : ι × Caller Entry → Machine XQ Lang.Store) (W : Num → Com)

theorem le_of {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl
def zeroedOn (c : CmdOn ι) : CmdOn ι := (zeroed c.1, c.2)
def baseOn (c : CmdOn ι) : TimedOn ι := (.base c.1, c.2)
/-- The chance of a win in the static game and in the game with a clock, on the machines M. -/
noncomputable def succOn (A : Prog (CmdOn ι) Ans Forgery) : Rat :=
  wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A
noncomputable def succOnT (C : Clock) (A : Prog (TimedOn ι) Ans Forgery) : Rat :=
  wins (fun s c => stepT (M c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A
variable {B code M W}
theorem clock_on (C : Clock) (A : Prog (CmdOn ι) Ans Forgery) (l : 0 < C.life) :
    succOn code M W (A.mapQ zeroedOn) ≤ succOnT code M W C (A.mapQ baseOn) := by
  have := fun o : Step (Table XQ Y) XQ Y => flat_le (W := W) C (get := fun c : TimedOn ι => c.1) (put := fun c x => (x, c.2))
    (sd := fun w (c : CmdOn ι) => step (M c.2) W w c.1) (fun c => M c.2) (fun _ _ _ => rfl) o
    (fin := fun r => won (codeMachine code) W r.2 Fips.verify r.1) (fin' := fun s => wonT (codeMachine code) W C Fips.verify s.1 s.2)
    (fun a w t u => won_le _ C _ o a w t u) (A.mapQ baseOn) (start _) {} 0 [] (budget_up (budget_none A)) l (Nat.le_refl _)
  rw [show ({} : Time).now = 0 from rfl, flat_base C (up := baseOn) (cmd := (·.1)) fun _ => rfl] at this
  exact this _
theorem quantum_on (R : Reg XQ Y) (x) (A : Prog (CmdOn ι) Ans Forgery) :
    succOn code M W ((QP.ofProg A : QP R _ _ _).den fun U => (asXof U).mapQ (·, x)) = succOn code M W A :=
  quantum_contains R (up := (·, x)) (fun _ _ => rfl) _ _ A
theorem both_on (R : Reg XQ Y) (x) (C : Clock) (A : Prog (CmdOn ι) Ans Forgery) (l : 0 < C.life) : succOn code M W (A.mapQ zeroedOn) ≤
    succOnT code M W C ((QP.ofProg (A.mapQ baseOn) : QP R _ _ _).den fun U => (asXof U).mapQ (.base ·, x)) :=
  Rat.le_trans (clock_on C A l) (le_of (quantum_contains R (up := (Timed.base ·, x)) (fun _ _ => rfl) _ _ _).symm)
/-- The premise on callers with a clock is the premise on the dated calls. -/
theorem off_base {A : Prog (CmdOn ι) Ans Forgery} (h : A.Budget (fun c => off B code (zeroedOn c)) 0) : (A.mapQ baseOn).Budget (offT B code) 0 :=
  budget_up ((show (fun c => off B code (zeroedOn c)) = fun c => offT B code (baseOn c) from funext fun (c, _) => by cases c <;> rfl) ▸ h)
/-- **Queries, claims, clones and ticks are within the premise on callers**, whatever machine they name. -/
theorem off_free (x : ι × Caller Entry) (q : XQ) (p : Id) (ek : Octets) (h d : Nat) (kg : Bool) :
    (off B code (.xof q, x) = 0 ∧ off B code (.claim p ek, x) = 0 ∧ off B code (.copy h kg, x) = 0) ∧
    offT B code (.base (.xof q), x) = 0 ∧ offT B code (.base (.claim p ek), x) = 0 ∧ offT B code (.base (.copy h kg), x) = 0 ∧
    offT B code (.tick d, x) = 0 := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
end Threshold.Moulin.Contains

/-- info: 'Threshold.Moulin.Contains.clock_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.clock_on
/-- info: 'Threshold.Moulin.Contains.quantum_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.quantum_on
/-- info: 'Threshold.Moulin.Contains.both_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.both_on
/-- info: 'Threshold.Moulin.Contains.off_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.off_free
/-- info: 'Threshold.Moulin.Contains.off_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Contains.off_base
