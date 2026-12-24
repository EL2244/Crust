import Meta.Num
import Sylvanite.Spec.Tokens.Base64
import Sylvanite.Proof.Math.Hash
/-! Facts about `be`, `decimal` and `macWith`. -/
namespace Sylvanite.Tok

@[simp] theorem length_be (n x : ℕ) : (be n x).length = n := by simp [be]

theorem be_succ (n x : ℕ) : be (n + 1) x = BitVec.ofNat 8 (x / 256 ^ n) :: be n x := by
  simp [be, List.range_succ]

theorem be_mod (n x : ℕ) : be n (x % 256 ^ n) = be n x := by
  simp only [be, List.map_inj_left, List.mem_reverse, List.mem_range]
  intro i hi
  apply BitVec.eq_of_toNat_eq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  simp only [BitVec.toNat_ofNat]
  rw [show 256 ^ (i + k + 1) = 256 ^ i * (256 * 256 ^ k) by ring, Nat.mod_mul_right_div_self]
  exact Nat.mod_mul_right_mod _ 256 _

theorem be_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : be n x = be n y) : x = y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    rw [be_succ, be_succ, List.cons.injEq, ← be_mod n x, ← be_mod n y] at h
    have p : 0 < 256 ^ n := by positivity
    have h2 := ih (Nat.mod_lt _ p) (Nat.mod_lt _ p) h.2
    have h1 := congrArg BitVec.toNat h.1
    have a : x / 256 ^ n < 256 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have b : y / 256 ^ n < 256 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    simp only [BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at h1
    rw [← Nat.div_add_mod x (256 ^ n), ← Nat.div_add_mod y (256 ^ n), h1, h2]

@[simp] theorem length_lower (s : Bytes) : (lower s).length = s.length := by simp [lower]

@[simp] theorem length_hex (s : Bytes) : (hex s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons a s ih => simp only [hex, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; simp at ih ⊢; omega

theorem decimal_step (x : ℕ) : decimal x =
    (if x < 10 then [] else decimal (x / 10)) ++ [BitVec.ofNat 8 (48 + x % 10)] := by
  unfold decimal
  by_cases h0 : x = 0
  · subst h0; rfl
  rw [if_neg h0, Nat.digits_def' (by decide) (by omega)]
  by_cases h : x < 10
  · simp [h, Nat.div_eq_of_lt h]
  · have : x / 10 ≠ 0 := by omega
    simp [h, this]

theorem decimal_spec (x : ℕ) : decimal x ≠ [] ∧ (∀ c ∈ decimal x, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
    (decimal x).foldl (fun x c => 10 * x + (c.toNat - 48)) 0 = x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [decimal_step]
    have e : (BitVec.ofNat 8 (48 + x % 10)).toNat = 48 + x % 10 := by
      simp only [BitVec.toNat_ofNat]; omega
    refine ⟨by simp, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.1 hc with h | h
      · split_ifs at h with g
        · cases h
        · exact (ih (x / 10) (by omega)).2.1 c h
      · rw [List.mem_singleton.1 h, e]; omega
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, e]
      split_ifs with g
      · simp; omega
      · rw [(ih (x / 10) (by omega)).2.2]; omega

theorem parseDecimal_decimal {x : ℕ} (h : x < 2 ^ 64) : parseDecimal (decimal x) = some x := by
  obtain ⟨a, b, c⟩ := decimal_spec x
  unfold parseDecimal
  simp only [c]
  rw [if_pos ⟨a, b, h⟩]

theorem length_decimal_le {k x : ℕ} (h : x < 10 ^ (k + 1)) : (decimal x).length ≤ k + 1 := by
  induction k generalizing x with
  | zero => rw [decimal_step, if_pos (by omega)]; simp
  | succ k ih =>
    rw [decimal_step]
    split_ifs
    · simp
    · have := ih (x := x / 10) (Nat.div_lt_of_lt_mul (by rw [pow_succ] at h; omega))
      simp; omega

theorem length_decimal {x : ℕ} (h : x < 2 ^ 64) : (decimal x).length ≤ 20 :=
  length_decimal_le (k := 19) (by omega)

theorem length_macWith (O : Bytes → Block) (key m : Bytes) : (macWith O key m).length = num(digestBytes) := by
  simp [macWith, Hash.length_bytes]

theorem macWith_shake (key m : Bytes) : macWith Hash.shakeBlock key m = mac key m := by
  rw [macWith, Hash.bytes_shakeBlock, mac, Fips202.shake256_eq, Fips202.shake256_eq]
  exact Fips202.take_sponge (by omega) (by omega) _ _ num(digestBytes) num(136 - digestBytes)

end Sylvanite.Tok
