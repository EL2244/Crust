import Refine.SeedEngine.Proof.Digits
/-! # Products and powers computed on numbers

The functions here run inside the kernel, so they force each intermediate value before they go on. -/
namespace Refine.SeedEngine.Proof.Rings

/-- f x, with x evaluated first. -/
def force (x : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec (f 0) (fun n _ => f n.succ) x
theorem force_eq (x : ℕ) (f : ℕ → ℕ) : force x f = f x := by cases x <;> rfl

/-- Horner's rule over the low n bits of b, the high one first. -/
def horner (step : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun acc => acc) (fun i ih acc => force (step acc (Nat.mod (Nat.shiftRight b i) 2)) ih) n

theorem horner_spec (P : ℕ → ℕ → Prop) (step : ℕ → ℕ → ℕ) (h : ∀ k acc t, t < 2 → P k acc → P (t + 2 * k) (step acc t)) (b : ℕ) :
    ∀ n acc, P (b >>> n) acc → P b (horner step b n acc)
  | 0, _, p => p
  | n + 1, acc, p => by
    have e : horner step b (n + 1) acc = horner step b n (step acc (b >>> n % 2)) := force_eq _ _
    rw [e]
    refine horner_spec P step h b n _ ?_
    have := h _ acc (b >>> n % 2) (Nat.mod_lt _ (by norm_num)) p
    rwa [Nat.shiftRight_succ, Nat.mod_add_div] at this

/-- Horner's rule over all bits of b. -/
def overBits (step : ℕ → ℕ → ℕ) (b acc : ℕ) : ℕ := horner step b (Nat.succ (Nat.log2 b)) acc

theorem overBits_spec (P : ℕ → ℕ → Prop) (step : ℕ → ℕ → ℕ) (h : ∀ k acc t, t < 2 → P k acc → P (t + 2 * k) (step acc t))
    (b acc : ℕ) (p : P 0 acc) : P b (overBits step b acc) := by
  refine horner_spec P step h b _ _ ?_
  rwa [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt Nat.lt_log2_self]

/-- a ^ e for the product mul. -/
def powBy (mul : ℕ → ℕ → ℕ) (a e : ℕ) : ℕ :=
  overBits (fun acc t => force (mul acc acc) fun s => cond (Nat.beq t 1) (mul s a) s) e 1

theorem powBy_spec {M : Type} [Monoid M] (φ : ℕ → M) (mul : ℕ → ℕ → ℕ) (one : φ 1 = 1) (h : ∀ a b, φ (mul a b) = φ a * φ b)
    (a e : ℕ) : φ (powBy mul a e) = φ a ^ e := by
  refine overBits_spec (fun k acc => φ acc = φ a ^ k) _ ?_ e 1 (by simp [one])
  intro k acc t ht p
  rw [force_eq]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · show φ (mul acc acc) = _
    rw [h, p, ← pow_add]; congr 1; omega
  · show φ (mul (mul acc acc) a) = _
    rw [h, h, p, ← pow_add, ← pow_succ]; congr 1; omega

/-- The modulus M is added to t where bit m of t is set. -/
def red (m M t : ℕ) : ℕ := Nat.xor t (Nat.mul M (Nat.mod (Nat.shiftRight t m) 2))
/-- The product of polynomials over GF(2) modulo M, which has the degree m. -/
def mulBits (m M a b : ℕ) : ℕ := overBits (fun acc t => Nat.xor (red m M (Nat.mul 2 acc)) (Nat.mul a t)) b 0

variable {R : Type} [CommRing R] [CharP R 2] {z : R} {M : ℕ}

theorem digits_red (hM : digits z M = 0) (m t : ℕ) : digits z (red m M t) = digits z t := by
  show digits z (t ^^^ M * (t >>> m % 2)) = _
  rw [digits_xor]
  obtain e | e : t >>> m % 2 = 0 ∨ t >>> m % 2 = 1 := by omega
  all_goals simp [e, hM]

theorem digits_mulBits (hM : digits z M = 0) (m a b : ℕ) : digits z (mulBits m M a b) = digits z a * digits z b := by
  refine overBits_spec (fun k acc => digits z acc = digits z a * digits z k) _ ?_ b 0 (by simp)
  intro k acc t ht p
  show digits z (red m M (2 * acc) ^^^ a * t) = _
  have e1 := digits_shift z acc 1
  have e2 := digits_add z (k := 1) (a := t) (by omega) k
  rw [pow_one, pow_one] at e1 e2
  rw [digits_xor, digits_red hM, mul_comm 2 acc, e1, e2, p]
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals simp; ring

theorem digits_powBits (hM : digits z M = 0) (m a e : ℕ) : digits z (powBy (mulBits m M) a e) = digits z a ^ e :=
  powBy_spec (digits z) _ (digits_one z) (digits_mulBits hM m) a e

theorem mulBits_lt {m M a : ℕ} (h : ∀ c < 2 ^ m, red m M (2 * c) < 2 ^ m) (ha : a < 2 ^ m) (b : ℕ) : mulBits m M a b < 2 ^ m := by
  refine overBits_spec (fun _ acc => acc < 2 ^ m) _ ?_ b 0 (Nat.two_pow_pos m)
  intro k acc t ht p
  refine Nat.xor_lt_two_pow (h acc p) ?_
  show a * t < _
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · simp
  · simpa using ha

/-- a ^ e modulo p. -/
def powMod (p a e : ℕ) : ℕ := powBy (fun x y => Nat.mod (Nat.mul x y) p) a e

theorem cast_powMod (p a e : ℕ) : (powMod p a e : ZMod p) = (a : ZMod p) ^ e :=
  powBy_spec (fun n => (n : ZMod p)) _ Nat.cast_one (fun x y => by
    show ((x * y % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_mul]) a e

end Refine.SeedEngine.Proof.Rings
