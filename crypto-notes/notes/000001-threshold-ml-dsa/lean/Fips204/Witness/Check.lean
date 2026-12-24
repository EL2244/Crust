import Fips204.Witness.Twin
import Fips204.Witness.Statement
/-! # From a run of the twins to a claim on a published case -/
namespace Fips204.Witness
open Twin Keccak
variable {p : Params}

theorem le_least : bnd.Le .least := by unfold Bound.Le; decide
noncomputable def sums (x d : Bytes) : Bool := now (stream 136 0x06 x 1) fun N => decide (integerToBytes N 32 = d)
theorem sums_spec {x d : Bytes} (h : sums x d = true) : sha3 32 x = d := by
  rw [sums, now_eq, ← sha3_eq] at h; exact of_decide_eq_true h
noncomputable def KeyCase.check (c : KeyCase) (p : Params) : Bool :=
  now zetasN fun Z => keyT p Z c.seed fun _ pk sk => sums pk c.pkSum && sums sk c.skSum
theorem KeyCase.holds {c : KeyCase} (hp : Stock p) (h : c.check p = true) : c.Holds p := by
  rw [check, now_eq] at h
  obtain ⟨_, pk, sk, e, -, h⟩ := key_spec hp h
  rw [Bool.and_eq_true] at h
  exact ⟨pk, sk, keyGenInternal_keeps _ _ _ le_least _ e, sums_spec h.1, sums_spec h.2⟩
noncomputable def signs (p : Params) (Z : ℕ) (A : ℕ → ℕ) (sk M rnd d : Bytes) : Bool :=
  hash (part sk 64 64 ++ M) 64 fun mu => signT p Z A sk mu rnd (sums · d)
theorem signs_spec (hp : Stock p) {A sk m rnd d} (hA : expandA p real bnd (part sk 0 32) = some (M p.k p.l A))
    (h : signs p zetasN A sk m rnd d = true) : ∃ s, signInternal p real bnd sk m rnd = some s ∧ sha3 32 s = d := by
  rw [signs, hash_eq] at h
  obtain ⟨s, e, h⟩ := sign_spec hp hA h
  exact ⟨s, by rw [signInternal, skDecode]; exact e, sums_spec h⟩
noncomputable def SignCase.check (c : SignCase) (p : Params) : Bool := now zetasN fun Z => keyT p Z c.seed fun A _ sk =>
  Nat.beq (len sk) p.skLen && signs p Z A sk (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ c.msg) (.replicate 32 0) c.sigSum
theorem SignCase.holds {c : SignCase} (hp : Stock p) (h : c.check p = true) : c.Holds p := by
  rw [check, now_eq] at h
  obtain ⟨A, pk, sk, e, hA, h⟩ := key_spec hp h
  rw [Bool.and_eq_true, len_eq] at h
  obtain ⟨s, es, d⟩ := signs_spec hp hA h.2
  have v : verifyInternal p real bnd pk (integerToBytes 0 1 ++ integerToBytes 0 1 ++ [] ++ c.msg) s = some true := by
    obtain ⟨-, -, -, -, -, -, t⟩ := paired hp e
    rw [signInternal, t] at es
    rw [verifyInternal]
    exact accepts hp (Nat.eq_of_beq_eq_true h.1) (paired hp e) es
  refine ⟨pk, sk, s, keyGenInternal_keeps _ _ _ le_least _ e, ?_, d, ?_⟩
  · rw [sign, if_neg (by simp)]; exact congrArg (some <$> ·) (signInternal_keeps _ _ _ _ _ le_least _ es)
  · rw [verify, if_neg (by simp)]; exact congrArg (some <$> ·) (verifyInternal_keeps _ _ _ _ _ le_least _ v)
noncomputable def HashCase.check (c : HashCase) (p : Params) : Bool := now zetasN fun Z => forceB c.sk fun sk =>
  Nat.ble c.ctx.length 255 && matrix p (part sk 0 32) fun A =>
    signs p Z A sk (integerToBytes 1 1 ++ integerToBytes c.ctx.length 1 ++ c.ctx ++ hashOid c.n ++ c.digest) c.rnd c.sigSum
theorem HashCase.holds {c : HashCase} (hp : Stock p) (h : c.check p = true) : c.Holds p := by
  rw [check, now_eq, forceB_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨A, hA, h'⟩ := matrix_spec h.2
  obtain ⟨s, es, d⟩ := signs_spec hp hA h'
  exact ⟨s, by rw [hashSign, if_neg (by omega)]; exact congrArg (some <$> ·) (signInternal_keeps _ _ _ _ _ le_least _ es), d⟩
noncomputable def verifies (p : Params) (pk M sig ctx : Bytes) (v : Bool) : Bool := now zetasN fun Z =>
  forceB pk fun pk => forceB sig fun sig => Nat.ble ctx.length 255 && hash pk 64 fun tr =>
    hash (tr ++ (integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M)) 64 fun mu => verifyT p Z pk mu sig v
theorem verifies_spec (hp : Stock p) {pk M sig ctx v} (h : verifies p pk M sig ctx v = true) :
    verify p real .least pk M sig ctx = some (some v) := by
  rw [verifies, now_eq, forceB_eq, forceB_eq, Bool.and_eq_true, Nat.ble_eq, hash_eq, hash_eq] at h
  rw [verify, if_neg (by omega)]
  exact congrArg (some <$> ·) (verifyInternal_keeps _ _ _ _ _ le_least _ (verify_spec hp h.2))

end Fips204.Witness
