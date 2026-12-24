import Shamir.Spec.KeyGenLaw
import Shamir.EndToEnd.KeysLaw
import Faest.Proof.KeyLoop
/-! The theorem of Shamir/Spec/KeyGenLaw.lean. -/
namespace Faest.Shamir.E2E
open Prog hiding pure bind
open Rep3.E2E (Holding)

theorem generated_law (D : Scenario) (hl : D.C.P.lam = 128) (pk share n) (g : (D.G.Party → Option (Holding D.C)) → Rat) :
    ((D.generated (S := Sig.empty) pk share n).expect fun o => g fun i => readKey i ((D.roles .keyGen).only (· = i) o)) =
      1 / 4 ^ n * g (fun _ => none) + (1 - 1 / 4 ^ n) * g fun i => some (pk, share i) := by
  induction n with
  | zero => show g (fun _ => none) = _; grind
  | succ n ih =>
    rw [Keys.generated_succ, ← quarter_step, ← ih]
    simp only [Keys.readKey_accept D hl]
    rfl

theorem keyGenLaw : KeyGenLaw := by
  intro s T sk n t f records retries hl G P ε z input g
  let D : Scenario :=
    { G, retries, someone := z, H := fun _ => 0, seedLabel := fun _ => [], pairLabel := fun _ => [], counter := fun _ => 0, dealt := false
      prf := ⟨fun _ _ => ⟨default, default, default, default⟩, fun _ _ => default⟩
      d := 0, ids := [], length := fun _ => 0, hash := fun _ => (0, 0), protocol := fun _ _ _ _ _ _ => .stop, corrupt := [], qp := 0 }
  have hx : D.C.P.nx ≤ D.C.P.lam := by
    show s.params.nx ≤ s.params.lam
    clear D g input z P G T; cases s <;> decide
  have h := Keys.keyGen_law D hl hx ⟨0, 0⟩ (fun _ _ => []) fun o => g fun i => readKey i ((keyGenRoles z).only (· = i) o)
  rw [Scenario.runProgram, expect_bind] at h
  refine Eq.trans h ?_
  have e (pk share) : (D.generated (S := Sig.empty) pk share (D.retries + 1)).expect
      (fun o => g fun i => readKey i ((keyGenRoles z).only (· = i) o)) = _ := generated_law D hl pk share (retries + 1) g
  simp only [e, expect_add, expect_mul_left, expect_const]
  rfl

end Faest.Shamir.E2E
