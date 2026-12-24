import Graupel.Turns.Keys.Proof.Tokens.All
import Graupel.Turns.Keys.Strong.Proof.Low
import Graupel.Turns.Keys.Strong.Proof.Tokens.Agrees
import Graupel.Turns.Keys.Strong.Proof.Tokens.Avoids
import Graupel.Turns.Keys.Strong.Proof.Tokens.Carried
import Graupel.Turns.Keys.Strong.Proof.Tokens.Costs
import Graupel.Turns.Keys.Strong.Proof.Tokens.Counts
import Graupel.Turns.Keys.Strong.Proof.Tokens.Five
import Graupel.Turns.Keys.Strong.Proof.Tokens.Fresh
import Graupel.Turns.Keys.Strong.Proof.Tokens.Hidden
import Graupel.Turns.Keys.Strong.Proof.Tokens.Known
import Graupel.Turns.Keys.Strong.Proof.Tokens.Masked
import Graupel.Turns.Keys.Strong.Proof.Tokens.Mirror
import Graupel.Turns.Keys.Strong.Proof.Tokens.Mus
import Graupel.Turns.Keys.Strong.Proof.Tokens.Outer
import Graupel.Turns.Keys.Strong.Proof.Tokens.Packed
import Graupel.Turns.Keys.Strong.Proof.Tokens.Playing
import Graupel.Turns.Keys.Strong.Proof.Tokens.Raised
import Graupel.Turns.Keys.Strong.Proof.Tokens.Relayed
import Graupel.Turns.Keys.Strong.Proof.Tokens.Split
import Graupel.Turns.Keys.Strong.Proof.Tokens.Upward
import Graupel.Turns.Keys.Strong.Proof.Tokens.Waits
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: all hops and counts -/
namespace Graupel.Turns.Keys.Strong.Tokens
open Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Solver (Counted)
theorem hops : Hops := ⟨split, counts, outer_le, mus, mirrors, waits_holds, agrees_holds, fresh_holds, avoids, relays, hop5, packed, known,
  masked, carries, raises, Tokens.hidden⟩
theorem tallies : Tallies := ⟨fun _ F Z o C => counts_listing F Z o C, fun _ F Z o C => counts_shares F Z o C, blocks_asks⟩
section
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {o : Origin} (C : Finset Party) {A : Caller F Z o Listed} {M n k : ℕ}
  {P : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) Listed (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types)}
  (f : Front (S := Whole.scheme F Z) P n) (sends : Sends (isOracle o) A M)
include f sends
theorem counted_keyed (l : n + 2 ^ 15 * (M + 2) ≤ k) : Counted (keyed F Z o C P) (isOracle o) (fun _ => false) A 1 k := by
  obtain ⟨_, budget⟩ := budget_toPairPrf F Z o C M
  have p : (WithTokens.toPairPrf F Z o C (beyond F Z)).Profile (isOracle o) (fun _ => false) fun _ => 1 := profile_toPairPrf _
  exact ⟨⟨_, Pass.profile_comp f.profile p, rfl⟩, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ l
    (Release.Marks.own_budget p le_rfl budget (f.own sends) (f.told sends))⟩
theorem counted_colliding (l : 3 + 16424 * M + n ≤ k) : Counted (colliding F Z o C P) (isOracle o) (fun _ => false) A 1 k :=
  ⟨⟨_, Pass.profile_comp f.profile profile_toCollision, rfl⟩, ((f.pays 1 16424 1).comp pays_toCollision).own sends
    (k := 16424) (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
omit f
theorem counted_solver (form : Form) (l : 3 + 8960 * M + 11 * n ≤ k) :
    Counted (form.solver F Z o C n) (isOracle o) (fun _ => false) A 1 k ∧ ∀ a, Asks ((form.solver F Z o C n).run A a) 0 := by
  cases form
  · have s : Front (S := Whole.scheme F Z) (sifts F Z o n) (4 * n) := front_sifting (ora := ora) (fun _ => calls_one _) n
    refine ⟨⟨⟨_, Pass.profile_comp s.profile (profile_msis F Z o C n), rfl⟩, ((s.pays 1 (8960 * 1) 1).comp
      (pays_msis F Z o C n (w := fun _ => 0))).own sends (k := 8960) (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl)
        (by omega)⟩, fun a => ?_⟩
    rw [show (Form.solver F Z o C n .points).run A = (msis F Z o C n).run ((sifts F Z o n).run A) from composes ..]
    exact asks_msis F Z o C n _ a
  · exact ⟨⟨⟨_, profile_msis F Z o C n, rfl⟩, (pays_msis F Z o C n (d := 1) (w := fun _ => 0)).own sends (k := 8960)
      (fun x hx => (if_neg hx).le) (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩, asks_msis F Z o C n A⟩
end
theorem playing : Playing := fun form E F Z o C n A M sends => by
  intro P own
  have f := front (F := F) (Z := Z) (o := o) form n
  have twice : own = 2 ^ 24 * (M + 2) + 2 * (form.calls * n) := by rw [← mul_assoc]
  have more : 11 * n ≤ 2 * (form.calls * n) := by cases form <;> simp only [Form.calls] <;> omega
  refine ⟨counted_solver C sends form (by omega), ⟨counted_keyed C f sends (by omega), ?_⟩, counted_colliding C f sends (by omega)⟩
  rw [run_keyed]
  exact asks_pairs _ (f.sent sends)
end Graupel.Turns.Keys.Strong.Tokens
