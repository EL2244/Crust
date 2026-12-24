import LowerBounds.Rounds.Witness.OneOracle
/-! # A key and a signing protocol with no premise -/
namespace LowerBounds.Rounds.Witness
open Fips204

theorem foldl_still {α : Type} (f : ℕ → α → ℕ) (a : α) (h : f 0 a = 0) (n : ℕ) : (Vector.replicate n a).foldl f 0 = 0 := by
  rw [← Vector.foldl_toList, Vector.toList_replicate]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, h, ih]
theorem zero_short (k : ℕ) : norm (zeroR k) ≤ 4 := (foldl_still _ _ (foldl_still _ _ rfl 256) k).trans_le (Nat.zero_le 4)
/-- Some key has a matrix that expands at the least bounds, with zeros in place of SHAKE128. -/
theorem key_built : ∃ k : Key, expandA ml65 ⟨fun _ _ => 0, fun _ _ => 0⟩ Bound.least k.rho = some k.A :=
  (keys_exist _ _ (zero_short 5) (zero_short 6)).2.imp fun _ h => h.2.2
/-- The protocol `shares` exists for inputs of 1,952 bytes and answers of each length. -/
theorem signer_built (nb : ℕ) : Nonempty (Signer 3 1952 nb (Fin 5 → Fin 256 → Common.Fq) (Vector Rq 5 × Option (Str 48 × Bytes)) (Str 48 × Vector Rq 5)) :=
  have ⟨⟨c⟩, k, _⟩ := keys_exist _ _ (zero_short 5) (zero_short 6)
  ⟨shares le_rfl k ⟨fun _ _ => 0, fun _ _ => 0⟩ Bound.least c nb⟩

end LowerBounds.Rounds.Witness
