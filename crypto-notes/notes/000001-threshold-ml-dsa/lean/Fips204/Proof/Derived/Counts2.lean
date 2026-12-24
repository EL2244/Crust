import Fips204.Statement.Derived
import Common.Tools.Calls
/-! # The reductions' calls

toReal answers each call of the ideal forger by one call of its own: a call of H or of the tail oracle by one call of H,
a request by one request. toIdeal answers a call of H by two calls (H and the tail) and a request by one. -/
noncomputable section
namespace Fips204
open Common

variable {full : Bool} {L : ℕ} {G : Bytes → ℕ → Fin 256} {b : Bound} {qH qS : ℕ}

theorem toReal_calls (B : ((world G b).mldsa full Stock.key L 55).Forger (Bytes × Sig))
    (hB : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) (k : Bytes × Vector R 6) :
    (toReal full L G b B k).Calls (·.isLeft) qH ∧ (toReal full L G b B k).Calls (·.isRight) qS := by
  refine ⟨Prog.Calls.map (Prog.Calls.mono (Prog.Calls.via (k := 1) (fun x => ?_) (hB _).1) (by omega)),
    Prog.Calls.map (Prog.Calls.mono (Prog.Calls.via (k := 1) (fun x => ?_) (hB _).2) (by omega))⟩
  · rcases x with (y | y) | m
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
  · rcases x with (y | y) | m
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩

theorem toIdeal_calls (B' : RealForger) (hB : ∀ k, (B' k).Calls (·.isLeft) qH ∧ (B' k).Calls (·.isRight) qS)
    (k : (Rho × Mat) × Vec 6 Fq) :
    (toIdeal full L G b B' k).Calls (·.isLeft) (2 * qH) ∧ (toIdeal full L G b B' k).Calls (·.isRight) qS := by
  refine ⟨Prog.Calls.map (Prog.Calls.via (k := 2) (fun x => ?_) (hB _).1),
    Prog.Calls.map (Prog.Calls.mono (Prog.Calls.via (k := 1) (fun x => ?_) (hB _).2) (by omega))⟩
  · rcases x with y | m
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩
  · rcases x with y | m
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩

end Fips204
