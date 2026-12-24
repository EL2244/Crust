import Rep3.Spec.KeyGenLaw
import Rep3.EndToEnd.KeysLaw
import Faest.Proof.KeyLoop
/-! The theorem of `Rep3/Spec/KeyGenLaw.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind

theorem generated_law (D : Scenario) (pk share n) (f : (Party → Option (Holding D.C)) → Rat) :
    ((D.generated (S := Sig.empty) pk share n).expect fun o => f fun i => readKey D.C (o.to i)) =
      1 / 4 ^ n * f (fun _ => none) + (1 - 1 / 4 ^ n) * f fun i => some (pk, share i) := by
  induction n with
  | zero => show f (fun _ => none) = _; grind
  | succ n ih =>
    rw [Keys.generated_succ, ← quarter_step, ← ih]
    simp only [Output.to, Keys.readKey_accept]
    rfl

theorem keyGenLaw : KeyGenLaw := by
  intro s T sk retries hl C P ε input f
  let D : Scenario :=
    { C, retries, H := fun _ => 0, seedLabel := fun _ => [], pairLabel := fun _ => [], counter := fun _ => 0, dealt := false
      prf := ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩
      helper := none, protocol := fun _ _ _ _ _ _ _ => .stop, corrupt := none, qp := 0 }
  have hx : D.C.P.nx ≤ D.C.P.lam := by
    show s.params.nx ≤ s.params.lam
    clear D f input P C T; cases s <;> decide
  have h := Keys.keyGen_law D hl hx ⟨0, 0⟩ (fun _ => []) fun o => f fun i => readKey C (o.to i)
  rw [Scenario.runProgram, expect_bind] at h
  refine Eq.trans h ?_
  have e (pk share) : (D.generated (S := Sig.empty) pk share (D.retries + 1)).expect
      ((fun o => f fun i => readKey C (o.to i)) ∘ withhold D.helper) = _ := generated_law D pk share (retries + 1) f
  simp only [e, expect_add, expect_mul_left, expect_const]
  rfl

end Faest.Rep3.E2E
