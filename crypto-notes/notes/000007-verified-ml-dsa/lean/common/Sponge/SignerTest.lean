import Runs.PermCalls
import Signer.Test
/-! Controls of the theorem on the signer in the model of the permutation. No theorem uses them. -/
namespace MlDsa.OnBinary.OnPerm
open Skel Skel.Q Skel.Dist Lang Processor Sponge Signer Signer.Join
open OnProgram (entry fine)

/-- Leftovers that hold a value of π are admitted. -/
def leave (π : Sponge.St → Sponge.St) (H : Shell Signer.Entry) : Shell Signer.Entry :=
  { H with junk _ _ s := { s with mem := fun _ => .ofNat 8 (π Weak.ones 0).val } }
theorem leave_ok (π i H) (h : Shell.Ok (signer entry i) entry H) : (leave π H).Ok (signer entry i) entry ∧ (leave π H).place = H.place :=
  ⟨fun e ins a b => { h e ins a b with }, rfl⟩

/-! For 2^10 keys, n signing calls on messages of 64 bytes and q calls of the permutation: the added term, and the terms for a key. -/
def added (q n : Nat) : Rat := term (q + Params.permCalls * (2 ^ 10 + n + 1) + (64 * n + 64) / 136)
def each (q n : Nat) : Rat := let c : Rat := all (4 * q) (2 ^ 10) n; c / 2 ^ 255 + c ^ 2 / 2 ^ 510
theorem numbers : added (2 ^ 64) (2 ^ 30) ≤ 1 / 2 ^ 189 ∧ added (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 174 ∧ added (2 ^ 128) (2 ^ 64) ≤ 1 / 2 ^ 125 ∧
    added (2 ^ 192) (2 ^ 64) ≤ 1 / 2 ^ 61 ∧ added (2 ^ 240) (2 ^ 64) ≤ 1 / 2 ^ 13 ∧ 1 ≤ added (2 ^ 254) 0 ∧
    each (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 171 ∧ 2 ^ 10 * each (2 ^ 64) (2 ^ 64) + added (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 161 := by decide +kernel
end MlDsa.OnBinary.OnPerm
