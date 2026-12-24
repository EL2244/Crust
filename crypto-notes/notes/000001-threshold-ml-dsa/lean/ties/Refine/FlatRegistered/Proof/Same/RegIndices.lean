-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Statement.Registration
import Refine.Flat.Proof.Loops
import Rust.FlatVerifyRegistered.Funs.Registered
/-! # The count of index bits of a list -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_flat_verify_registered

theorem claim_n (x : Aggregate.Registered.Claim) : x.n = if x.keys.length ≤ 64 then 6 else if x.keys.length ≤ 256 then 8
    else if x.keys.length ≤ 1024 then 10 else if x.keys.length ≤ 4096 then 12 else 14 := by
  simp only [Aggregate.Registered.Claim.n, List.find?_cons, List.find?_nil]
  split_ifs <;> simp [*] <;> simp_all
theorem log_indices_spec (k : Usize) (x : Aggregate.Registered.Claim) (hx : x.keys.length = k.val) :
    registered.log_indices k ⦃ o => match o with
      | none => k.val = 0 ∨ 2 ^ 14 < k.val
      | some n => 1 ≤ k.val ∧ k.val ≤ 2 ^ 14 ∧ n.val = x.n ∧ 6 ≤ n.val ∧ n.val ≤ 14 ∧ k.val ≤ 2 ^ n.val ⦄ := by
  have sh (i : I32) (m : ℕ) (e : i.val = m) (h : m ≤ 14) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ m ⦄ := by
    have h2 : 2 ^ m ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) h
    step as ⟨r, hr⟩
    · cases System.Platform.numBits_eq <;> scalar_tac
    · rw [hr, show i.val.toNat = m by omega, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *] <;> omega
  rw [claim_n, hx]
  unfold registered.log_indices registered.MAX_KEYS
  split
  · exact (spec_ok _).2 (.inl (by scalar_tac))
  step with sh 14#i32 14 rfl le_rfl as ⟨a, ha⟩
  split
  · exact (spec_ok _).2 (.inr (by scalar_tac))
  step with sh 6#i32 6 rfl (by omega) as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 (by dsimp only; rw [if_pos (by scalar_tac)]; scalar_tac)
  step with sh 8#i32 8 rfl (by omega) as ⟨c, hc⟩
  split
  · exact (spec_ok _).2 (by dsimp only; rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]; scalar_tac)
  step with sh 10#i32 10 rfl (by omega) as ⟨d, hd⟩
  split
  · exact (spec_ok _).2 (by dsimp only; rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]; scalar_tac)
  step with sh 12#i32 12 rfl (by omega) as ⟨e, he⟩
  split
  · exact (spec_ok _).2 (by
      dsimp only; rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_pos (by scalar_tac)]; scalar_tac)
  · exact (spec_ok _).2 (by
      dsimp only; rw [if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac), if_neg (by scalar_tac)]; scalar_tac)

end Refine.FlatRegistered.Code
