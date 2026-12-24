import Refine.Rime.Statement.Game
import Refine.Rime.Proof.CombineModel
import Refine.Rime.Proof.GameDraws
/-! # What FIPS 204's Verify accepts, the model's judge reads -/
noncomputable section
namespace Rime.Tie
open Classical Common Fips204 Refine.Mldsa Shared.Games

theorem number_drop : ∀ (y : Bytes) (a : ℕ), Pack.number (y.drop a) = Pack.number y / 2 ^ (8 * a)
  | _, 0 => by simp
  | [], _ + 1 => by simp
  | x :: y, a + 1 => by
    rw [List.drop_succ_cons, number_drop y a, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]
    congr 1; have := x.isLt; omega
theorem number_take : ∀ (y : Bytes) (n : ℕ), Pack.number (y.take n) = Pack.number y % 2 ^ (8 * n)
  | _, 0 => by simp [Nat.mod_one]
  | [], _ + 1 => by simp
  | x :: y, n + 1 => by
    rw [List.take_succ_cons, Pack.number_cons, number_take y n, Pack.number_cons, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ _), Nat.mod_mul]
    have := x.isLt
    congr 1
    · omega
    · congr 2; omega
theorem cut_field (M a n c : ℕ) (h : a + c ≤ n) : M % 2 ^ n / 2 ^ a % 2 ^ c = M / 2 ^ a % 2 ^ c := Nat.eq_of_testBit_eq fun i => by
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases l : i < c <;> simp [l]; omega
theorem strong_decode {sig ct z h} (l : sig.length = 3309) (e : sigDecode ml65 sig = (ct, z, some h)) :
    Strong.sigDecode sig = some (toSig ct z h) := by
  simp only [sigDecode, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have m : 32 * (1 + bitlen (ml65.gamma1 - 1)) = 640 := by decide +kernel
  have p : Fips204.part sig (ml65.lambda / 4 + 32 * (1 + bitlen (ml65.gamma1 - 1)) * ml65.l) (ml65.omega + ml65.k) = sig.drop 3248 := by
    rw [m]; exact List.take_of_length_le (by show (sig.drop 3248).length ≤ 61; simp [l])
  rw [p] at e3
  obtain ⟨H, t⟩ := (hintBitUnpack_eq_some _ h).1 e3
  have u : Strong.unpackH true true (sig.drop 3248) = some (toVec h) := by
    refine (if_pos ⟨H.1, fun _ => H.2.1, fun _ => H.2.2⟩).trans (congrArg some (funext fun c => ?_))
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    refine Iff.trans ?_ (t c.divNat c.modNat).symm
    exact exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => Fin.ext_iff.symm
  rw [Strong.sigDecode_form, if_pos l, u, Option.map_some, toSig, ← e1, ← e2]
  refine congrArg some (congrArg₂ (Sig.mk · · _) rfl (funext fun i => ?_))
  have g : bitlen (ml65.gamma1 - 1 + ml65.gamma1) = 20 := by decide +kernel
  have k := i.modNat.isLt
  have d := i.divNat.isLt
  have v : i.val = 256 * i.divNat.val + i.modNat.val := by simp [Nat.div_add_mod]
  show _ = (((Vector.ofFn _)[i.divNat][i.modNat] : ℤ) : Fq)
  rw [Fin.getElem_fin (Vector.ofFn _), Vector.getElem_ofFn, bitUnpack_get, g, m, Fips204.part, number_take, number_drop, cut_field _ _ _ _ (by omega),
    Nat.div_div_eq_div_mul, ← pow_add]
  show (524288 : Fq) - ((Pack.number ((sig.drop 48).take 3200) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ) : Fq) = _
  rw [number_take, number_drop, cut_field _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
    show 8 * 48 + 20 * i.val = 8 * (ml65.lambda / 4 + 640 * i.divNat.val) + 20 * i.modNat.val by
      show _ = 8 * (48 + _) + _; omega]
  push_cast; rfl
variable [Form]
theorem judged : Judged := by
  intro φ ρ κ O g ctx msg sig hA acc
  rw [Fips204.verify] at acc
  split at acc
  · cases acc
  rename_i hc
  rw [show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg by simp [integerToBytes, format]] at acc
  have acc : verifyInternal ml65 (xof O) used g.pk.encode (format ctx msg) sig = some true := by simpa using acc
  obtain ⟨B, hB⟩ : ∃ B, Fips204.expandA ml65 (xof O) used (pkDecode ml65 g.pk.encode).1 = some B := by
    by_contra n
    have := Option.eq_none_iff_forall_ne_some.2 (not_exists.1 n)
    unfold verifyInternal verifyMu at acc; simp only [this] at acc; revert acc; split_ifs <;> (try split) <;> simp
  have hs : (Fips204.sampleInBall ml65 (xof O) used (sigDecode ml65 sig).1).isSome := by
    by_contra n
    have := Option.not_isSome_iff_eq_none.1 n
    unfold verifyInternal verifyMu at acc; simp only [this, hB] at acc; revert acc; split_ifs <;> (try split) <;> simp
  obtain ⟨l, ct, z, h, e, a⟩ := (Fips204.agrees (xof O) used _ _ sig B le_rfl g.pk.length_encode hB hs).1 acc
  have rho : (pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
    have := (PK.encode_inj (encode_toPK g.pk.length_encode B)).1
    rw [← rho_toPK g.pk.length_encode B]; exact congrArg (fun x : Key => x.bytes) this
  rw [Combine.toPK_encode g.pk ((Combine.matrix_out O _ (rho ▸ hB)).trans hA.symm), still_law (xof O).out () _ (by
    simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)] at a
  have a := (PMF.mem_support_pure_iff ..).1 (a ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨by omega, ?_⟩
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call] at a
  simp only [pointOf, strong_decode l e, Option.elim_some, Common.verify, recompute, digest, value_bind, value_pure, Combine.value_hash]
  rw [if_pos (of_eq_true a).1]; rfl
end Rime.Tie
