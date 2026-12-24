import Refine.Gyre.Witness.Keys
/-! # The same keys sign the two texts of a resharing, as a check for the kernel -/
namespace Refine.Gyre.Witness
open Fips204 Fips204.Witness Fips204.Twin

def moveContexts : List Bytes := [unhex "677972652f676976656e", unhex "677972652f73746f726564"]
noncomputable def moveCheck (n : ℕ) : Bool := now zetasN fun Z => keyT ml87 Z (seed n) fun A _ sk => signsAll Z A sk moveContexts
theorem moveCheck_spec {n : ℕ} (h : moveCheck n = true) : ∃ pk sk, keyGenInternal ml87 real bnd (seed n) = some (pk, sk) ∧
    ∀ c ∈ moveContexts, (signInternal ml87 real bnd sk (0 :: integerToBytes c.length 1 ++ c ++ .replicate 64 0) (.replicate 32 0)).isSome := by
  rw [moveCheck, now_eq] at h
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec (.inr (.inr rfl)) h
  exact ⟨pk, sk, e, signsAll_spec hA _ h⟩
/-- The key from seed n starts with the byte b and signs the texts of l. Two such checks cover the four texts of keyCheck. -/
noncomputable def partCheck (n b : ℕ) (l : List Bytes) : Bool := now zetasN fun Z => keyT ml87 Z (seed n) fun A pk sk =>
  Nat.beq (pk.getD 0 0).val b && signsAll Z A sk l
theorem halves_spec {n b : ℕ} (h : partCheck n b (contexts.take 2) = true) (h' : partCheck n b (contexts.drop 2) = true) :
    ∃ pk sk, keyGenInternal ml87 real bnd (seed n) = some (pk, sk) ∧ (pk.getD 0 0).val = b ∧ ∀ c ∈ contexts,
      (signInternal ml87 real bnd sk (0 :: integerToBytes c.length 1 ++ c ++ .replicate 64 0) (.replicate 32 0)).isSome := by
  rw [partCheck, now_eq] at h h'
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec (.inr (.inr rfl)) h
  obtain ⟨A', pk', sk', e', hA', h'⟩ := key_spec (.inr (.inr rfl)) h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
  rw [Bool.and_eq_true] at h h'
  refine ⟨pk, sk, e, Nat.eq_of_beq_eq_true h.1, fun c hc => ?_⟩
  rw [← List.take_append_drop 2 contexts, List.mem_append] at hc
  exact hc.elim (signsAll_spec hA _ h.2 c) (signsAll_spec hA' _ h'.2 c)
end Refine.Gyre.Witness
