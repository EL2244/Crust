import Common.Threshold.Statement.Rounds.Keys
import Common.Tools.Calls
/-! # The toy of keys: rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Common.Threshold.Rounds.Keys
open Classical Finset Function Common Common.Threshold.Witness
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {N : ℕ}
variable {Φ : Setting F G N} {φ : Flaw}
open Prog.Calls in
theorem calls_ask (P run x) : (ask (Φ := Φ) (φ := φ) P run x).Calls Act.isRound 1 := call_one _
theorem calls_flush (b : Bool) : (flush (Φ := Φ) (φ := φ) b).Calls Act.isRound 0 :=
  Prog.Calls.ite (Prog.Calls.map (Prog.Calls.call_zero rfl 0)) trivial
theorem calls_move (b run y D c check) : (move (Φ := Φ) (φ := φ) b run y D c check).Calls Act.isRound 3 :=
  (calls_ask ..).bind_le (b := 2) (fun _ => Prog.Calls.ite trivial ((calls_flush b).bind_le (b := 2) (fun _ =>
    (calls_ask ..).bind_le (b := 1) (fun _ => Prog.Calls.ite trivial ((calls_flush b).bind_le (b := 1) (fun _ =>
      (calls_ask ..).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl) le_rfl)) le_rfl
theorem net_ask (P run x) : (ask (Φ := Φ) (φ := φ) P run x).Calls (delivers Φ φ) 0 := Prog.Calls.call_zero rfl 0
theorem net_flush (b : Bool) : (flush (Φ := Φ) (φ := φ) b).Calls (delivers Φ φ) 1 :=
  Prog.Calls.ite (Prog.Calls.map (Prog.Calls.call_one _)) trivial
theorem net_move (b run y D c check) : (move (Φ := Φ) (φ := φ) b run y D c check).Calls (delivers Φ φ) 2 :=
  (net_ask ..).bind_le (b := 2) (fun _ => Prog.Calls.ite trivial ((net_flush b).bind_le (b := 1) (fun _ =>
    (net_ask ..).bind_le (b := 1) (fun _ => Prog.Calls.ite trivial ((net_flush b).bind_le (b := 0) (fun _ =>
      (net_ask ..).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl) le_rfl)) le_rfl
theorem deliveries (s t k) : ((coordinator Φ φ).lead () s t k).Calls (delivers Φ φ)
    (match t with | .keygen .. => 2 | .reshare .. => 3 | _ => 0) := by
  cases t with
  | keygen c Q => exact Prog.Calls.ite trivial ((net_move ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial trivial) le_rfl)
  | reshare h P c Q =>
    exact Prog.Calls.ite (Prog.Calls.ite trivial ((net_move ..).bind_le (b := 1) (fun _ => Prog.Calls.ite trivial
      ((net_flush _).bind_le (b := 0) (fun _ => (net_ask ..).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl)) trivial
  | adopt h P x => exact Prog.Calls.ite trivial ((net_ask ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial trivial) le_rfl)
  | prepare => trivial
  | sign h P m =>
    exact Prog.Calls.ite ((net_ask ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial ((net_ask ..).bind_le (b := 0)
      (fun _ => (Prog.Calls.call_zero rfl 0).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl) trivial
theorem counts : Counts := by
  intro F G _ _ _ N Φ φ s t k
  refine ⟨?_, deliveries s t k⟩
  cases t with
  | keygen c Q => exact Prog.Calls.ite trivial ((calls_move ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial trivial) le_rfl)
  | reshare h P c Q =>
    exact Prog.Calls.ite (Prog.Calls.ite trivial ((calls_move ..).bind_le (b := 1) (fun _ => Prog.Calls.ite trivial
      ((calls_flush _).bind_le (b := 1) (fun _ => (calls_ask ..).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl)) trivial
  | adopt h P x => exact Prog.Calls.ite trivial ((calls_ask ..).bind_le (b := 0) (fun _ => Prog.Calls.ite trivial trivial) le_rfl)
  | prepare => trivial
  | sign h P m =>
    exact Prog.Calls.ite ((calls_ask ..).bind_le (b := 1) (fun _ => Prog.Calls.ite trivial ((calls_ask ..).bind_le (b := 0)
      (fun _ => (Prog.Calls.call_zero rfl 0).bind_le (b := 0) (fun _ => trivial) le_rfl) le_rfl)) le_rfl) trivial
end Common.Threshold.Rounds.Keys
