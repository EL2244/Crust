import Mathlib

/-! # The two moduli `Q` are prime

Each number is shown prime by Lucas's test, on the primes that divide it less one. -/

namespace Glaze.Lasting.Witness

/-- `f x`, with `x` evaluated first. -/
def strict (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun n _ => f n.succ) x

theorem strict_eq (x : ℕ) (f : ℕ → ℕ) : strict x f = f x := by cases x <;> rfl

/-- `acc · a^e` modulo `n` by repeated squaring, for `e < 2^k`. -/
def powMod (n k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ acc => acc) (fun _ go a e acc => strict (a * a % n) fun a' => strict (e / 2) fun e' =>
    strict (bif Nat.beq (e % 2) 1 then acc * a % n else acc) fun acc' => go a' e' acc') k

theorem powMod_succ (n k a e acc : ℕ) :
    powMod n (k + 1) a e acc = powMod n k (a * a % n) (e / 2) (if e % 2 = 1 then acc * a % n else acc) := by
  change strict (a * a % n) (fun a' => strict (e / 2) fun e' =>
    strict (bif Nat.beq (e % 2) 1 then acc * a % n else acc) fun acc' => powMod n k a' e' acc') = _
  simp only [strict_eq, Bool.cond_eq_ite, Nat.beq_eq]

theorem powMod_eq (n k a e acc : ℕ) (he : e < 2 ^ k) : (powMod n k a e acc : ZMod n) = acc * (a : ZMod n) ^ e := by
  induction k generalizing a e acc with
  | zero => rw [show e = 0 by omega, pow_zero, mul_one]; rfl
  | succ k ih =>
    rw [powMod_succ, ih _ _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split_ifs with h
    · rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · rw [show 2 * (e / 2) = e by omega]

theorem lucas (p e a : ℕ) (fs : List ℕ) (hf : fs.Forall Nat.Prime)
    (h : p < 2 ^ 160 ∧ p - 1 ∣ fs.prod ^ e ∧ powMod p 160 a (p - 1) 1 = 1 ∧
      ∀ r ∈ fs, powMod p 160 a ((p - 1) / r) 1 % p ≠ 1 % p) : p.Prime := by
  refine lucas_primality p a ?_ fun q hq hq' h' => ?_
  · rw [← one_mul ((a : ZMod p) ^ _), ← Nat.cast_one, ← powMod_eq p 160 a _ 1 (by omega), h.2.2.1]
  · obtain ⟨r, hr, hqr⟩ := hq.prime.dvd_prod_iff.1 (hq.dvd_of_dvd_pow (hq'.trans h.2.1))
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (List.forall_iff_forall_mem.1 hf r hr)).1 hqr
    refine h.2.2.2 q hr ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_)
    rw [powMod_eq p 160 a _ 1 ((Nat.div_le_self _ _).trans_lt (by omega)), h', mul_one]

theorem prime_3120881 : Nat.Prime 3120881 :=
  lucas _ 4 3 [2, 5, 7, 5573]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_6099083 : Nat.Prime 6099083 :=
  lucas _ 1 2 [2, 11, 277231]
    ⟨by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_7280101 : Nat.Prime 7280101 :=
  lucas _ 2 2 [2, 3, 5, 8089]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_36594499 : Nat.Prime 36594499 :=
  lucas _ 1 2 [2, 3, 6099083]
    ⟨by norm_num, by norm_num, prime_6099083⟩ (by decide +kernel)

theorem prime_43819049 : Nat.Prime 43819049 :=
  lucas _ 3 6 [2, 7, 13, 23, 2617]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_49448429 : Nat.Prime 49448429 :=
  lucas _ 2 2 [2, 37, 229, 1459]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_302451151 : Nat.Prime 302451151 :=
  lucas _ 2 6 [2, 3, 5, 23, 29, 3023]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by decide +kernel)

theorem prime_1314571471 : Nat.Prime 1314571471 :=
  lucas _ 1 3 [2, 3, 5, 43819049]
    ⟨by norm_num, by norm_num, by norm_num, prime_43819049⟩ (by decide +kernel)

theorem prime_7584869964779 : Nat.Prime 7584869964779 :=
  lucas _ 1 2 [2, 12539, 302451151]
    ⟨by norm_num, by norm_num, prime_302451151⟩ (by decide +kernel)

theorem prime_15169739929559 : Nat.Prime 15169739929559 :=
  lucas _ 1 13 [2, 7584869964779]
    ⟨by norm_num, prime_7584869964779⟩ (by decide +kernel)

theorem prime_168948725452921 : Nat.Prime 168948725452921 :=
  lucas _ 3 11 [2, 3, 5, 7, 17, 1314571471]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1314571471⟩ (by decide +kernel)

theorem prime_8451323670887807 : Nat.Prime 8451323670887807 :=
  lucas _ 1 5 [2, 37, 3120881, 36594499]
    ⟨by norm_num, by norm_num, prime_3120881, prime_36594499⟩ (by decide +kernel)

theorem prime_38878872200423533 : Nat.Prime 38878872200423533 :=
  lucas _ 3 6 [2, 3, 49448429, 7280101]
    ⟨by norm_num, by norm_num, prime_49448429, prime_7280101⟩ (by decide +kernel)

theorem prime_5245094301921074331569 : Nat.Prime 5245094301921074331569 :=
  lucas _ 4 3 [2, 79, 491, 8451323670887807]
    ⟨by norm_num, by norm_num, by norm_num, prime_8451323670887807⟩ (by decide +kernel)

theorem prime_15763594249150523148983 : Nat.Prime 15763594249150523148983 :=
  lucas _ 1 5 [2, 7, 28961, 38878872200423533]
    ⟨by norm_num, by norm_num, by norm_num, prime_38878872200423533⟩ (by decide +kernel)

theorem prime_23521294684902542111057372190121 : Nat.Prime 23521294684902542111057372190121 :=
  lucas _ 3 26 [2, 3, 5, 151, 27449, 15763594249150523148983]
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_15763594249150523148983⟩ (by decide +kernel)

theorem prime_5444517870735015415413993718908291373057 : Nat.Prime 5444517870735015415413993718908291373057 :=
  lucas _ 11 5 [2, 3, 168948725452921, 5245094301921074331569]
    ⟨by norm_num, by norm_num, prime_168948725452921, prime_5245094301921074331569⟩ (by decide +kernel)

theorem prime_713623846352979940529142984724747568191373279 : Nat.Prime 713623846352979940529142984724747568191373279 :=
  lucas _ 1 23 [2, 15169739929559, 23521294684902542111057372190121]
    ⟨by norm_num, prime_15169739929559, prime_23521294684902542111057372190121⟩ (by decide +kernel)

theorem prime_1461501637330902918203684832716283019655932475393 : Nat.Prime 1461501637330902918203684832716283019655932475393 :=
  lucas _ 11 3 [2, 713623846352979940529142984724747568191373279]
    ⟨by norm_num, prime_713623846352979940529142984724747568191373279⟩ (by decide +kernel)

/-- The modulus of the late form is prime. -/
theorem prime_late : (2 ^ 132 - 10239 : ℕ).Prime := prime_5444517870735015415413993718908291373057

/-- The modulus of the main form is prime. -/
theorem prime_main : (2 ^ 160 - 67583 : ℕ).Prime := prime_1461501637330902918203684832716283019655932475393

end Glaze.Lasting.Witness
