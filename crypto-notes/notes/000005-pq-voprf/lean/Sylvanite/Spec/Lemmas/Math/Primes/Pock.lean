import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
/-! Pocklington and Brillhart-Lehmer-Selfridge (cube-root) primality certificates, checked by kernel evaluation. -/
namespace PrimeCert

/-- `c * a ^ e % n`, by square and multiply on the low `f` bits of `e`. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, n, c => c * a ^ e % n
  | f + 1, a, e, n, c =>
    match e with
    | 0 => c % n
    | _ + 1 => if e % 2 = 0 then pm f (a * a % n) (e / 2) n c else pm f (a * a % n) (e / 2) n (c * a % n)

theorem pm_eq (f a e n c : ℕ) : pm f a e n c = c * a ^ e % n := by
  induction f generalizing a e c with
  | zero => rfl
  | succ f ih =>
    cases e with
    | zero => simp [pm]
    | succ e =>
      have key : ∀ k, (a * a % n) ^ k ≡ a ^ (2 * k) [MOD n] := fun k => by
        rw [pow_mul, pow_two]; exact (Nat.mod_modEq _ _).pow k
      simp only [pm]
      split_ifs with h
      · rw [ih]
        have : 2 * ((e + 1) / 2) = e + 1 := by omega
        have k := (key ((e + 1) / 2)).mul_left c
        rwa [this] at k
      · rw [ih]
        have : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        have k := (Nat.mod_modEq (c * a) n).mul (key ((e + 1) / 2))
        have e2 : c * a ^ (e + 1) = c * a * a ^ (2 * ((e + 1) / 2)) := by
          conv_lhs => rw [this]
          ring
        rw [e2]; exact k

def powMod (a e n : ℕ) : ℕ := pm (e.log2 + 1) a e n 1

theorem powMod_eq (a e n : ℕ) : powMod a e n = a ^ e % n := by simp [powMod, pm_eq]

/-- Pocklington's step. -/
theorem step {n r e a s : ℕ} (hn : 1 < n) (hr : r.Prime) (hd : r ^ e ∣ n - 1)
    (h1 : a ^ (n - 1) % n = 1) (h2 : Nat.gcd (a ^ ((n - 1) / r) % n + (n - 1)) n = 1)
    (hs : s.Prime) (hsn : s ∣ n) : r ^ e ∣ s - 1 := by
  have := Fact.mk hs
  have hn0 : (n : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff n s).2 hsn
  have cast_mod : ∀ x : ℕ, ((x % n : ℕ) : ZMod s) = x := fun x => by
    conv_rhs => rw [← Nat.mod_add_div x n]
    push_cast; rw [hn0]; simp
  have ha1 : (a : ZMod s) ^ (n - 1) = 1 := by
    have := cast_mod (a ^ (n - 1)); rw [h1] at this; exact_mod_cast this.symm
  have ha0 : (a : ZMod s) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at ha1; exact zero_ne_one ha1
  have ha2 : (a : ZMod s) ^ ((n - 1) / r) ≠ 1 := by
    intro h
    have : s ∣ a ^ ((n - 1) / r) % n + (n - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, cast_mod, Nat.cast_sub hn.le, hn0]
      push_cast; rw [h]; ring
    have := Nat.dvd_gcd this hsn
    rw [h2] at this
    exact hs.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one ha1
  have ho : r ^ e ∣ orderOf (a : ZMod s) := by
    by_cases hrc : r ∣ c
    · exfalso
      obtain ⟨c', rfl⟩ := hrc
      apply ha2
      have : (n - 1) / r = orderOf (a : ZMod s) * c' := by
        rw [hc, mul_left_comm, Nat.mul_div_cancel_left _ hr.pos]
      rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    · rw [hc] at hd
      exact (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hr).2 hrc)).dvd_of_dvd_mul_right hd
  exact ho.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0))

/-- Product of the prime powers in a list of (prime, exponent, witness). -/
def part : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (r, e, _) :: t => r ^ e * part t

def witnesses (n : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (r, e, a) :: t =>
    ((n - 1) % r ^ e == 0) && (powMod a (n - 1) n == 1) &&
    (Nat.gcd (powMod a ((n - 1) / r) n + (n - 1)) n == 1) && (Nat.gcd (r ^ e) (part t) == 1) && witnesses n t

theorem part_dvd {n s : ℕ} (hn : 1 < n) (hs : s.Prime) (hsn : s ∣ n) :
    ∀ fs : List (ℕ × ℕ × ℕ), (∀ x ∈ fs, x.1.Prime) → witnesses n fs = true → part fs ∣ s - 1
  | [], _, _ => one_dvd _
  | (r, e, a) :: t, hp, h => by
    simp only [witnesses, Bool.and_eq_true, beq_iff_eq, powMod_eq] at h
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h3
      (step hn (hp _ List.mem_cons_self) (Nat.dvd_of_mod_eq_zero h0) h1 h2 hs hsn)
      (part_dvd hn hs hsn t (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h4)

theorem divisors_one_mod {n F : ℕ} (hn : n ≠ 0) (h : ∀ s, s.Prime → s ∣ n → F ∣ s - 1) :
    ∀ d, d ∣ n → ∃ a, d = F * a + 1 := by
  intro d
  induction d using induction_on_primes with
  | zero => intro hd; exact absurd (zero_dvd_iff.1 hd) hn
  | one => intro _; exact ⟨0, by simp⟩
  | prime_mul p a hp ih =>
    intro hd
    obtain ⟨x, hx⟩ := h p hp ((dvd_mul_right p a).trans hd)
    obtain ⟨y, hy⟩ := ih ((dvd_mul_left a p).trans hd)
    have hp' : p = F * x + 1 := by have := hp.pos; omega
    exact ⟨F * x * y + x + y, by rw [hy, hp']; ring⟩

/-- The size test: `n ≤ F^2`, or `n < F^3` and, with `(n - 1) / F = c2 F + c1` and `c1 < F`, the number `c1^2 - 4 c2` is
not a square: it is negative, or lies strictly between `s^2` and `(s + 1)^2`. -/
def size (n F s : ℕ) : Bool :=
  decide (n ≤ F * F) ||
  (decide (n < F * F * F) &&
    (decide (((n - 1) / F % F) ^ 2 < 4 * ((n - 1) / F / F)) ||
     (decide (s ^ 2 + 4 * ((n - 1) / F / F) < ((n - 1) / F % F) ^ 2) &&
      decide (((n - 1) / F % F) ^ 2 < (s + 1) ^ 2 + 4 * ((n - 1) / F / F)))))

theorem not_between {a b s : ℕ} (h1 : s ^ 2 + 4 * (a * b) < (a + b) ^ 2)
    (h2 : (a + b) ^ 2 < (s + 1) ^ 2 + 4 * (a * b)) : False := by
  wlog hab : a ≤ b generalizing a b
  · exact this (a := b) (b := a) (by rwa [mul_comm b, add_comm b]) (by rwa [mul_comm b, add_comm b]) (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have e : (a + (a + d)) ^ 2 = d ^ 2 + 4 * (a * (a + d)) := by ring
  rw [e] at h1 h2
  have k1 : s < d := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  have k2 : d < s + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (by omega)
  omega

theorem prime_of_size {n F s : ℕ} (hn : 1 < n) (h : ∀ p, p.Prime → p ∣ n → F ∣ p - 1)
    (hs : size n F s = true) : n.Prime := by
  by_contra hnp
  obtain ⟨u, hu, hu2, hun⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
  obtain ⟨v, hv⟩ := hu
  have hall := divisors_one_mod (by omega) h
  obtain ⟨a, ha⟩ := hall u ⟨v, hv⟩
  obtain ⟨b, hb⟩ := hall v ⟨u, by rw [hv, mul_comm]⟩
  have a0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; omega
    · exact h0
  have b0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp at hb; subst hb; omega
    · exact h0
  have F0 : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; omega
    · exact h0
  have hn' : n = F * (F * (a * b) + (a + b)) + 1 := by rw [hv, ha, hb]; ring
  have hab : 0 < a * b := Nat.mul_pos a0 b0
  simp only [size, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with h2 | ⟨h3, hq⟩
  · have : F * F ≤ F * (F * (a * b) + (a + b)) := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  · have hlt : a + b < F := by
      by_contra hge
      have h4 : a + b ≤ a * b + 1 := by
        obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' a0
        obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' b0
        nlinarith [Nat.zero_le (a' * b')]
      have h5 : F * F ≤ F * (a * b) + (a + b) := by nlinarith
      have : F * (F * F) ≤ F * (F * (a * b) + (a + b)) := Nat.mul_le_mul_left _ h5
      have e : F * F * F = F * (F * F) := by ring
      omega
    have q : (n - 1) / F = F * (a * b) + (a + b) := by
      rw [hn', Nat.add_sub_cancel, Nat.mul_div_cancel_left _ F0]
    have c1 : (n - 1) / F % F = a + b := by rw [q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have c2 : (n - 1) / F / F = a * b := by
      rw [q, Nat.mul_add_div F0, Nat.div_eq_of_lt hlt, add_zero]
    rw [c1, c2] at hq
    rcases hq with hq | ⟨hq1, hq2⟩
    · have : (4 * (a * b) : ℤ) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
      have : 4 * (a * b) ≤ (a + b) ^ 2 := by exact_mod_cast this
      omega
    · exact not_between hq1 hq2

def check (n : ℕ) (fs : List (ℕ × ℕ × ℕ)) (s : ℕ) : Bool :=
  decide (1 < n) && witnesses n fs && size n (part fs) s

theorem prime_of_check (n : ℕ) (fs : List (ℕ × ℕ × ℕ)) (s : ℕ) (hp : ∀ x ∈ fs, x.1.Prime)
    (h : check n fs s = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_size h.1.1 (fun p hp' hd => part_dvd h.1.1 hp' hd fs hp h.1.2) h.2

theorem nil_prime : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ)), x.1.Prime := by simp

theorem cons_prime {r e a : ℕ} {t : List (ℕ × ℕ × ℕ)} (h : r.Prime) (ht : ∀ x ∈ t, x.1.Prime) :
    ∀ x ∈ (r, e, a) :: t, x.1.Prime := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact ht x hx

end PrimeCert
