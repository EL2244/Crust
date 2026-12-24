import Graupel.Turns.Keys.Strong.Proof.Low
import Graupel.Turns.Keys.Strong.Proof.Plain.Agrees
import Graupel.Turns.Keys.Strong.Proof.Plain.Avoids
import Graupel.Turns.Keys.Strong.Proof.Plain.Costs
import Graupel.Turns.Keys.Strong.Proof.Plain.Counts
import Graupel.Turns.Keys.Strong.Proof.Plain.Five
import Graupel.Turns.Keys.Strong.Proof.Plain.Fresh
import Graupel.Turns.Keys.Strong.Proof.Plain.Hidden
import Graupel.Turns.Keys.Strong.Proof.Plain.Known
import Graupel.Turns.Keys.Strong.Proof.Plain.Mirror
import Graupel.Turns.Keys.Strong.Proof.Plain.Mus
import Graupel.Turns.Keys.Strong.Proof.Plain.Outer
import Graupel.Turns.Keys.Strong.Proof.Plain.Packed
import Graupel.Turns.Keys.Strong.Proof.Plain.Playing
import Graupel.Turns.Keys.Strong.Proof.Plain.Relay
import Graupel.Turns.Keys.Strong.Proof.Plain.Relayed
import Graupel.Turns.Keys.Strong.Proof.Plain.Split
import Graupel.Turns.Keys.Strong.Proof.Plain.Waits
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms of Graupel: all hops and counts -/
namespace Graupel.Turns.Keys.Strong.Plain
open Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Solver (Counted)
open Graupel.Tamper (Change)
theorem hops : Hops := ⟨split, counts, outer_le, mus, mirrors, waits_holds, agrees_holds, fresh_holds, avoids, relayed_holds, ranged, hop5,
  packed, known, hop10⟩
section
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {o : Origin} (C : Finset Party) {A : Caller F T N o Graupel.Many} {M n k : ℕ}
  {P : Above F T N o Graupel.Many (Given E) (Reply o (Moves F T N) Change) (Forgery types)}
  (f : Front (S := scheme F T N) P n) (sends : Sends (isOracle o) A M)
include f sends
theorem counted_keyed (l : n + 2 ^ 15 * (M + 2) ≤ k) : Counted (keyed F T N o C P) (isOracle o) (fun _ => false) A 1 k := by
  obtain ⟨_, budget⟩ := budget_toPrf F T N o C M
  have p := profile_toPrf F T N o C (Release.Marks.beyondGoal F T N)
  exact ⟨⟨_, Pass.profile_comp f.profile p, rfl⟩, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ l
    (Release.Marks.own_budget p le_rfl budget (f.own sends) (f.told sends))⟩
theorem counted_colliding (l : 3 + 23464 * M + n ≤ k) : Counted (colliding F T N o C P) (isOracle o) (fun _ => false) A 1 k :=
  ⟨⟨_, Pass.profile_comp f.profile (profile_toCollision F T N o C), rfl⟩, ((f.pays 1 (8960 * 1 + 14504 * 1) 1).comp
    (pays_toCollision F T N o C)).own sends (k := 23464) (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
omit f
theorem counted_solver (form : Form) (l : 3 + 8960 * M + 11 * n ≤ k) :
    Counted (solver F T N o C n form) (isOracle o) (fun _ => false) A 1 k ∧ ∀ a, Asks ((solver F T N o C n form).run A a) 0 := by
  cases form
  · have s : Front (S := scheme F T N) (sifts F T N o n) (4 * n) := front_sifting (ora := call) (fun _ => calls_one _) n
    refine ⟨⟨⟨_, Pass.profile_comp s.profile (profile_msis F T N o C n), rfl⟩, ((s.pays 1 (8960 * 1) 1).comp
      (pays_msis F T N o C n (w := fun _ => 0))).own sends (k := 8960) (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl)
        (by omega)⟩, fun a => ?_⟩
    rw [show (solver F T N o C n .points).run A = (msis F T N o C n).run ((sifts F T N o n).run A) from composes ..]
    exact asks_msis F T N o C n _ a
  · exact ⟨⟨⟨_, profile_msis F T N o C n, rfl⟩, (pays_msis F T N o C n (d := 1) (w := fun _ => 0)).own sends (k := 8960)
      (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩, asks_msis F T N o C n A⟩
end
theorem playing : Playing := fun form E F T N o C n A M sends => by
  intro P own
  have f := front (F := F) (T := T) (N := N) (o := o) form n
  have twice : own = 2 ^ 23 * (M + 2) + 2 * (form.calls * n) := by rw [← mul_assoc]
  have more : 11 * n ≤ 2 * (form.calls * n) := by cases form <;> simp only [Form.calls] <;> omega
  refine ⟨counted_solver C sends form (by omega), ⟨counted_keyed C f sends (by omega), ?_⟩, counted_colliding C f sends (by omega)⟩
  rw [run_keyed]
  exact asks_prf F T N o C _ (f.sent sends)
theorem unforgeable : Unforgeable := unforgeable_of hops lowHops relays
end Graupel.Turns.Keys.Strong.Plain
