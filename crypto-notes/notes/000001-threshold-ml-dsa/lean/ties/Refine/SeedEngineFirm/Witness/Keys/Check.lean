import Fips204.Witness.Check
/-! # Keys of ML-DSA-87 that sign two texts each, as a check for the kernel -/
namespace Refine.SeedEngineFirm.Met.Keys
open Fips204 Fips204.Witness Fips204.Twin

/-- The context of claims, the digest of the spot, the hedge of the first use of a signer, and 64 zeros. -/
def context : Bytes := unhex "736565642d656e67696e652f6669726d2d636c61696d"
def spotHash : Bytes := unhex ("96363f6701baf47031785c786e5faf15fff538a2d7b546b39952b93653a9f1b7" ++
  "116351d6da875f07bbb8bd7c4bed1172655e7417f04f031904b2d6af22c7e905")
def hedge : Bytes := unhex "e3e9af1f677a10317bef44c08eaec805f611cc794222fc0a90f9ce719c73e2e7"
def nil : Bytes := .replicate 64 0
/-- What holder j signs on the account of holder 0 and in the dispute on a key, and the coins of these signatures. -/
def onAccount (j : Fin 256) : Bytes := if j = 0 then nil ++ [0, 0] ++ nil else nil ++ [1, j] ++ nil ++ 1 :: integerToBytes 1 32
def onKey (j : Fin 256) : Bytes := if j = 0 then nil ++ [2, 0] ++ spotHash ++ [2] else nil ++ [3, j] ++ spotHash ++ integerToBytes 0 32
noncomputable def signsOne (Z : ℕ) (A : ℕ → ℕ) (sk x r : Bytes) : Bool :=
  hash (part sk 64 64 ++ (integerToBytes 0 1 ++ integerToBytes 22 1 ++ context ++ x)) 64 fun mu => signT ml87 Z A sk mu r fun _ => true
/-- The key from seed j starts with the byte b and signs the text x on the coins r. -/
noncomputable def check (j : Fin 256) (b : ℕ) (x r : Bytes) : Bool := now zetasN fun Z => keyT ml87 Z (integerToBytes j.val 32) fun A pk sk =>
  Nat.beq (pk.getD 0 0).val b && signsOne Z A sk x r
/-- The key from seed j starts with b and signs both texts, under each bound on loops from that of the check on. -/
def Checked (j : Fin 256) (b : ℕ) (r s : Bytes) : Prop := ∀ u, bnd.Le u → ∃ pk sk σ τ, keyGen ml87 real u (integerToBytes j.val 32) = some (pk, sk) ∧
  (pk.getD 0 0).val = b ∧ sign ml87 real u sk (onAccount j) context r = some (some σ) ∧ sign ml87 real u sk (onKey j) context s = some (some τ)
theorem signsOne_spec {A sk x r u} (le : bnd.Le u) (hA : expandA ml87 real bnd (part sk 0 32) = some (M ml87.k ml87.l A))
    (h : signsOne zetasN A sk x r = true) : ∃ σ, sign ml87 real u sk x context r = some (some σ) := by
  rw [signsOne, hash_eq] at h
  obtain ⟨σ, e, -⟩ := sign_spec (.inr (.inr rfl)) hA h
  refine ⟨σ, ?_⟩
  rw [sign, show context.length = 22 by decide, if_neg (by decide)]
  exact congrArg (some <$> ·) (signInternal_keeps _ _ _ _ _ le _
    (by beta_reduce; rw [signInternal, skDecode_form]; exact e))
theorem check_spec {j b r s} (h : check j b (onAccount j) r = true) (h' : check j b (onKey j) s = true) : Checked j b r s := fun u le => by
  rw [check, now_eq] at h h'
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec (.inr (.inr rfl)) h
  obtain ⟨A', pk', sk', e', hA', h'⟩ := key_spec (.inr (.inr rfl)) h'
  cases e.symm.trans e'
  simp only [Bool.and_eq_true] at h h'
  obtain ⟨σ, a⟩ := signsOne_spec le hA h.2
  obtain ⟨τ, c⟩ := signsOne_spec le hA' h'.2
  exact ⟨pk, sk, σ, τ, keyGenInternal_keeps _ _ _ le _ e, Nat.eq_of_beq_eq_true h.1, a, c⟩

end Refine.SeedEngineFirm.Met.Keys
