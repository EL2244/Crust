import Graupel.Moves.Quantum.Proof.GateBox
import Graupel.Moves.Quantum.Proof.GateEntry
import Graupel.Moves.Quantum.Proof.ToolSteady
/-! # Across resharing: the gate's keys are drawn late, against calls in superposition -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Entry
open Common (Gains Sends onBelow)
open Graupel.Falls.Wide.Steady (weigh_cell)
open Graupel.Proof.Whole (sided costs_map costs_call)
variable {E : Evaluator} {L : Line} (S : Source) (F : Primitives E) (rel : Bool)

theorem gated_profile {o : Gates.Call → Bool} (h : ∀ d i κ a, o (.inl (.ask d i κ a))) :
    (gated L S F rel).Profile (steady S) o (max · 1) :=
  vault_profile S F rel (fun _ => ⟨fun _ _ => weigh_cell (le_max_right ..), fun _ _ _ _ => weigh_cell (le_max_right ..),
    fun _ _ _ _ => weigh_cell (le_max_right ..), fun _ _ _ _ _ _ => weigh_below (h ..) (le_max_left ..),
    fun _ _ => weigh_cell (le_max_right ..)⟩) fun _ _ => weigh_cell (le_max_right ..)
theorem gated_own (c : Gates.Call → Bool) (b : ℕ) (edge : ∀ e, c (.inl (.edge e)) = false) (free : ∀ d i a o, c (.inl (.free d i a o)) = false)
    (send : ∀ d i P I r, (c (.inl (.send d i P I r))).toNat ≤ b) (given : ∀ y, c (.inr y) = false) {B : Asker L S E} {m : ℕ}
    (h : Sends (steady S) B m) : (gated L S F rel).Own (steady S) (onBelow c) B (11 * 0 + b * m) := by
  refine vault_pays S F rel (w := sided (fun x => (c x).toNat) 0) (by rintro (_ | _) <;> exact le_rfl) 0 b (fun k _ _ n => k ≤ n)
    (fun _ _ _ _ _ => le_trans) (fun _ _ _ => still_of (costs_table _)) (fun _ _ _ => still_of (costs_table _)) (fun κ x k m U n hx l => ?_)
    (fun _ _ _ _ _ => id) (fun _ => le_rfl) h
  rw [message_plain _ _ _ rfl fun _ _ => rfl]
  by_cases o : Both.isOra (.inl x)
  · refine spent_of (c := 0) ?_ (leaves_true _) zero_le fun _ _ _ _ => by omega
    cases x <;> try cases o
    · exact absurd rfl hx
    rename_i r x
    rcases x with _ | ⟨_, _, _, _⟩ | _
    exacts [costs_map (costs_map (costs_given ..)), costs_map (costs_map (costs_call _ (congrArg Bool.toNat (edge _)).le)), absurd rfl hx]
  · have f := follows (P := setting F κ.1) (v := fun x => (c x).toNat) κ (o := 1) (fun _ _ _ _ => Bool.toNat_le _)
      (fun e => congrArg Bool.toNat (edge e)) (fun d i a o => congrArg Bool.toNat (free d i a o)) send fun y => congrArg Bool.toNat (given y)
    exact Spent.mono (f.serve x m k U U n (by rw [Rates.of, if_neg o]; simpa using l)) fun _ _ ⟨_, e⟩ => e.2.2
/-- The gate's keys are drawn late, and commitments become a box. -/
theorem gates : Gated := fun L S _ F rel B n v m pos gains sends => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ (gated L S F rel) _ _ _ (gated_profile S F rel (o := onBelow Gate.Call.isAsk) fun _ _ _ _ => rfl)).1
    ⟨.inl (false, (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, (.start, .start 0 0), .start,
      fun _ => none)⟩ B v _
    (gated_own S F rel _ 0 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) (fun _ => rfl) sends) gains
  have own := gated_own S F rel (fun x => !!onBelow Gate.Call.isSend x) 1 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl)
    (fun _ => rfl) sends
  have c := Pass.sends_layer (gated_profile S F rel (o := fun x => !onBelow Gate.Call.isSend x) fun _ _ _ _ => rfl) own ()
  simp only [Bool.not_not, one_mul, mul_zero, zero_mul, zero_add] at c g
  have near := gateBox _ _ m pos.under g c
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  exact near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (gate_entry S F rel (fun c => (n c).1) B) _)) _)
end Graupel.Reshare.Moves.Wide.Steady
