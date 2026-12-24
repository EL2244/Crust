import Sylvanite.Proof.Math.Ind.Compose
/-! The calls of one session, under a fixed key that need not validate, meet the hypotheses of `Blinding`: they stay within
their counts, and they meet `Stops` at one error but not at none. -/
namespace Sylvanite.Ind.Witness
open Final Final.Model Final.Scheme
variable {Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)}

def session (pk x r : Bytes) : Env M Leak Bool := do
  let _ ← call (RG := Cli.Ans Leak) (Cli.load (I := List Bytes) (.full pk none))
  let _ ← call (RG := Cli.Ans Leak) (.start 0 [] [x])
  (·.2.isSome) <$> call (RG := Cli.Ans Leak) (Cli.finish (I := List Bytes) 0 r)

theorem session_within (pk x r) : AtClients (session (M := M) (Leak := Leak) pk x r) ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1⟩ := by
  have c : ∀ w n, w (.load (.full pk none)) + (w (.start 0 [] [x]) + w (.finish 0 r)) ≤ n →
      Calls (session (M := M) (Leak := Leak) pk x r) w n := fun w n h =>
    ((Calls.call w _).bind fun _ => (Calls.call w _).bind fun _ => (Calls.call w _).map _).mono h
  refine ⟨(Hashes.call _).bind (m := 0) fun _ => (Hashes.call _).bind (m := 0) fun _ => (Hashes.call _).map _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact c _ _ le_rfl

theorem session_stops (pk x r) : Stops (session (M := M) (Leak := Leak) pk x r) 1 :=
  fun _ _ => ⟨Nat.one_pos, fun _ => trivial⟩

theorem session_goes_on (pk x r) : ¬ Stops (session (M := M) (Leak := Leak) pk x r) 0 :=
  fun h => Nat.lt_irrefl 0 (h ([], none) ([], none)).1

end Sylvanite.Ind.Witness
