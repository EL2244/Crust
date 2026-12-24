import Fips204.Witness.Check
/-! # Keys of ML-DSA-87 that sign the four texts of the witnesses, as a check for the kernel -/
namespace Refine.Gyre.Witness
open Fips204 Fips204.Witness Fips204.Twin

/-- The context strings of the four texts, as bytes. -/
def contexts : List Bytes := [unhex "677972652f6c696e6b", unhex "677972652f68656c6c6f", unhex "677972652f686561646572",
  unhex "677972652f6365727469666963617465"]
/-- The seed with the number `n` in its first two bytes. -/
def seed (n : ℕ) : Bytes := integerToBytes n 32
noncomputable def signsAll (Z : ℕ) (A : ℕ → ℕ) (sk : Bytes) : List Bytes → Bool
  | [] => true
  | c :: l => (hash (part sk 64 64 ++ (0 :: integerToBytes c.length 1 ++ c ++ .replicate 64 0)) 64 fun mu =>
      signT ml87 Z A sk mu (.replicate 32 0) fun _ => true) && signsAll Z A sk l
/-- The key from seed `n` starts with the byte `b` and signs each text. -/
noncomputable def keyCheck (n b : ℕ) : Bool := now zetasN fun Z => keyT ml87 Z (seed n) fun A pk sk =>
  Nat.beq (pk.getD 0 0).val b && signsAll Z A sk contexts
theorem signsAll_spec {A sk} (hA : expandA ml87 real bnd (part sk 0 32) = some (M ml87.k ml87.l A)) :
    ∀ l, signsAll zetasN A sk l = true → ∀ c ∈ l,
      (signInternal ml87 real bnd sk (0 :: integerToBytes c.length 1 ++ c ++ .replicate 64 0) (.replicate 32 0)).isSome
  | [], _, _, hc => nomatch hc
  | c :: l, h, d, hd => by
    rw [signsAll, Bool.and_eq_true, hash_eq] at h
    rcases List.mem_cons.1 hd with rfl | hd
    · obtain ⟨s, e, -⟩ := sign_spec (.inr (.inr rfl)) hA h.1
      have tr (p) (b) : (skDecode p b).tr = part b 64 64 := by rw [skDecode_form]
      rewrite [signInternal, tr]
      exact Option.isSome_iff_exists.2 ⟨s, e⟩
    · exact signsAll_spec hA l h.2 d hd
theorem keyCheck_spec {n b : ℕ} (h : keyCheck n b = true) : ∃ pk sk, keyGenInternal ml87 real bnd (seed n) = some (pk, sk) ∧
    (pk.getD 0 0).val = b ∧ ∀ c ∈ contexts,
      (signInternal ml87 real bnd sk (0 :: integerToBytes c.length 1 ++ c ++ .replicate 64 0) (.replicate 32 0)).isSome := by
  rw [keyCheck, now_eq] at h
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec (.inr (.inr rfl)) h
  rw [Bool.and_eq_true] at h
  exact ⟨pk, sk, e, Nat.eq_of_beq_eq_true h.1, signsAll_spec hA _ h.2⟩
end Refine.Gyre.Witness
