import Mathlib
import RingModQ
import Certificates
/-! The modulus q and the three fields F = R/gR of the parameter sets, with certificates checked in the kernel. -/
open Finset Polynomial

namespace Fields
open OneWordPerRow SlopeRowCount RingModQ Certificates

section primes
def pw (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, e => if e = 0 then 1 else
      let t := pw p a n (e / 2); if e % 2 = 0 then t * t % p else t * t % p * a % p

theorem pw_eq (p a : ℕ) : ∀ n e, e ≤ n → (pw p a n e : ZMod p) = (a : ZMod p) ^ e
  | 0, e, h => by obtain rfl : e = 0 := by omega
                  simp [pw]
  | n + 1, e, h => by
    unfold pw
    split_ifs with h0 h1
    · simp [h0]
    · simp only [ZMod.natCast_mod, Nat.cast_mul, pw_eq p a n (e / 2) (by omega), ← pow_add]
      congr 1; omega
    · simp only [ZMod.natCast_mod, Nat.cast_mul, pw_eq p a n (e / 2) (by omega), ← pow_add, ← pow_succ]
      congr 1; omega

/-- each entry (p, a, l) is a Lucas certificate whose factors l are 2 or come later in the list -/
def check : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (p, a, l) :: c => check c && l.prod == p - 1 && pw p a p (p - 1) % p == 1 % p &&
      l.all fun r => (r == 2 || c.any (·.1 == r)) && pw p a p ((p - 1) / r) % p != 1 % p

theorem check_sound : ∀ c, check c = true → ∀ x ∈ c, x.1.Prime
  | [], _ => by simp
  | (p, a, l) :: c, h => by
    simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      bne_iff_ne] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have ih := check_sound c h1
    have e : ∀ n ≤ p, (pw p a p n % p = 1 % p ↔ (a : ZMod p) ^ n = 1) := fun n hn => by
      rw [← pw_eq p a p n hn, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff']
    refine List.forall_mem_cons.2 ⟨lucas_primality p a ((e _ (by omega)).1 h3) fun r hr hd => ?_, ih⟩
    have pl : ∀ r ∈ l, r.Prime := fun r hr => (h4 r hr).1.elim (fun e => e ▸ Nat.prime_two)
      fun ⟨x, hx, e⟩ => e ▸ ih x hx
    have := mem_list_primes_of_dvd_prod hr.prime (fun a ha => (pl a ha).prime) (h2 ▸ hd)
    exact fun z => (h4 r this).2 ((e _ ((Nat.div_le_self _ _).trans (by omega))).2 z)

/-- the modulus -/
abbrev q : ℕ := 180990077

theorem primes : q.Prime ∧ pA.Prime ∧ pB.Prime ∧ pC.Prime := by
  have h := check_sound lucas (by decide +kernel)
  have m : ∀ p, lucas.any (·.1 == p) = true → p.Prime := fun p hp => by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.1 hp
    exact beq_iff_eq.1 e ▸ h x hx
  exact ⟨m _ (by decide +kernel), m _ (by decide +kernel), m _ (by decide +kernel), m _ (by decide +kernel)⟩
instance : Fact q.Prime := ⟨primes.1⟩
instance : Fact pA.Prime := ⟨primes.2.1⟩
instance : Fact pB.Prime := ⟨primes.2.2.1⟩
instance : Fact pC.Prime := ⟨primes.2.2.2⟩
end primes

section lists
variable {S : Type*} [CommRing S] (x : S)
def ev : List ℤ → S
  | [] => 0
  | a :: l => a + x * ev l
def add : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: add l m
def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => add (m.map (a * ·)) (0 :: mul l m)
theorem ev_add : ∀ l m, ev x (add l m) = ev x l + ev x m
  | [], m => by simp [add, ev]
  | a :: l, [] => by simp [add, ev]
  | a :: l, b :: m => by simp only [add, ev, ev_add l m]; push_cast; ring
theorem ev_map (a : ℤ) : ∀ m, ev x (m.map (a * ·)) = a * ev x m
  | [] => by simp [ev]
  | b :: m => by simp only [List.map, ev, ev_map a m]; push_cast; ring
theorem ev_mul : ∀ l m, ev x (mul l m) = ev x l * ev x m
  | [], m => by simp [mul, ev]
  | a :: l, m => by simp only [mul, ev_add, ev_map, ev, ev_mul l m]; push_cast; ring
theorem ev_split : ∀ (n : ℕ) l, ev x l = ev x (l.take n) + x ^ n * ev x (l.drop n)
  | 0, l => by simp [ev]
  | n + 1, [] => by simp [ev]
  | n + 1, a :: l => by
    simp only [List.take_succ_cons, List.drop_succ_cons, ev]; rw [ev_split n l]; ring
theorem ev_zero : ∀ l : List ℤ, l.all (· == 0) = true → ev x l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [ev, h.1, ev_zero l h.2]
/-- g h = t modulo x^d + 1 -/
def prodIs (d : ℕ) (g h t : List ℤ) : Bool :=
  (add (add ((mul g h).take d) (((mul g h).drop d).map (-1 * ·))) (t.map (-1 * ·))).all (· == 0)
theorem prodIs_sound {d : ℕ} (hx : x ^ d = -1) (g h t) (c : prodIs d g h t = true) :
    ev x g * ev x h = ev x t := by
  have := ev_zero x _ c
  rw [ev_add, ev_add, ev_map, ev_map] at this
  rw [← ev_mul, ev_split x d, hx]; push_cast at this; linear_combination this
/-- the list with the given nonzero coefficients -/
def sparse (d : ℕ) (t : List (ℕ × ℤ)) : List ℤ := (List.range d).map fun i => (t.lookup i).getD 0
end lists

variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] (P : Neg d K)

/-- X ↦ y is the quotient map by g, if g reduces X² to a + bX, and y is a root of g and of X^d+1 that generates F
and satisfies no relation a + by = 0 beyond those of X modulo g. -/
theorem isQuot_of {F : Type*} [Field F] (g : P.R) (y : F) (hy : y ^ d = -1) (r s : ℤ)
    (h1 : g ∣ XR P ^ 2 - (r + s * XR P)) (h2 : lift P y hy g = 0)
    (sj : ∀ z : F, ∃ a b : ℤ, z = a + b * y)
    (inj : ∀ a b : ℤ, a + b * y = 0 → g ∣ a + b * XR P) : IsQuot P g (lift P y hy) := by
  have red : ∀ x : P.R, ∃ a b : ℤ, g ∣ x - (a + b * XR P) := fun x => by
    obtain ⟨p, rfl, -⟩ := ev_surj P x
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a, 0, by simp⟩
    | add p p' hp hp' =>
      obtain ⟨a, b, h⟩ := hp; obtain ⟨a', b', h'⟩ := hp'
      exact ⟨a + a', b + b', by convert dvd_add h h' using 1; push_cast; simp; ring⟩
    | monomial n c hp =>
      obtain ⟨a, b, h⟩ := hp
      refine ⟨b * r, a + b * s, ?_⟩
      convert dvd_add (h.mul_right (XR P)) (h1.mul_left b) using 1
      push_cast; simp; ring
  have kill : ∀ x, g ∣ x → lift P y hy x = 0 := by rintro _ ⟨t, rfl⟩; rw [map_mul, h2, zero_mul]
  refine ⟨fun z => ?_, fun x => ⟨fun h => ?_, kill x⟩⟩
  · obtain ⟨a, b, rfl⟩ := sj z
    exact ⟨a + b * XR P, by simp [lift_X]⟩
  · obtain ⟨a, b, e⟩ := red x
    have := kill _ e
    simp only [map_sub, h, map_add, map_mul, map_intCast, lift_X, zero_sub, neg_eq_zero] at this
    simpa using dvd_add e (inj a b this)

omit [NeZero d] in
/-- if X^e ≡ r modulo g, then g divides the gcd of g(r) and r^(d/e)+1 -/
theorem dvd_char (g : P.R) (e n : ℕ) (hd : d = e * n) (r : ℤ) (h : g ∣ XR P ^ e - r) (l : List ℤ)
    (hl : g = ev (XR P ^ e) l) (p : ℕ) (c : Int.gcd (ev r l) (r ^ n + 1) = p) : g ∣ (p : P.R) := by
  have h1 : ∀ l, g ∣ ev (XR P ^ e) l - (ev r l : ℤ) := fun l => by
    induction l with
    | nil => simp [ev]
    | cons a l ih =>
      convert dvd_add (ih.mul_left (XR P ^ e)) (h.mul_right (ev r l : ℤ)) using 1
      simp only [ev]; push_cast; simp; ring
  have h2 : g ∣ ((ev r l : ℤ) : P.R) := (dvd_sub_right (hl ▸ dvd_rfl)).1 (h1 l)
  have h3 : g ∣ ((r ^ n + 1 : ℤ) : P.R) := by
    have := h.trans (sub_dvd_pow_sub_pow _ _ n)
    rw [← pow_mul, ← hd, X_pow_d] at this
    convert this.neg_right using 1; push_cast; ring
  rw [← Int.cast_natCast, ← c, Int.gcd_eq_gcd_ab]
  push_cast at h3 ⊢
  exact dvd_add (h2.mul_right _) (h3.mul_right _)

theorem prime_field (g : P.R) (p : ℕ) [Fact p.Prime] (r : ℤ) (l h : List ℤ) (hl : g = ev (XR P) l)
    (c1 : prodIs d l h [-r, 1] = true) (c2 : Int.gcd (ev r l) (r ^ d + 1) = p) :
    ∃ φ : P.R →+* ZMod p, IsQuot P g φ := by
  have h0 : g ∣ XR P - r := ⟨ev (XR P) h, by
    rw [hl, prodIs_sound _ (X_pow_d P) _ _ _ c1]; simp [ev]; ring⟩
  have hp := dvd_char P g 1 d (by simp) r (by simpa using h0) l (by simpa using hl) p c2
  have z : ∀ n : ℤ, (p : ℤ) ∣ n → (n : ZMod p) = 0 := fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd n p).2
  have hy : (r : ZMod p) ^ d = -1 := by
    have := z _ (c2 ▸ Int.gcd_dvd_right (ev r l) (r ^ d + 1)); push_cast at this; linear_combination this
  have hv : ∀ l, lift P _ hy (ev (XR P) l) = (ev r l : ℤ) := fun l => by
    induction l with
    | nil => simp [ev]
    | cons a l ih => simp [ev, ih, lift_X]
  refine ⟨_, isQuot_of P g (r : ZMod p) hy 0 r (by convert h0.mul_left (XR P) using 1; push_cast; ring)
    (by rw [hl, hv]; exact z _ (c2 ▸ Int.gcd_dvd_left _ _))
    (fun w => (ZMod.intCast_surjective w).imp fun a e => ⟨0, by simp [e]⟩) fun a b e => ?_⟩
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b * r) p).1 (by push_cast; exact e)
  have := congrArg (Int.cast : ℤ → P.R) ht
  push_cast at this
  convert dvd_add (hp.mul_right t) (h0.mul_left b) using 1
  linear_combination this

def gA (P : Neg 128 K) : P.R := 1 + XR P + XR P ^ 31 - XR P ^ 32 - XR P ^ 64
def gB (P : Neg 64 K) : P.R := 4 - XR P ^ 9 - XR P ^ 55 + XR P ^ 60
def gC (P : Neg 64 K) : P.R := 4 + XR P ^ 2 + XR P ^ 6 + XR P ^ 62

/-- classes 2 and 3: R/gR is the prime field with pA elements -/
theorem fieldA (P : Neg 128 K) : ∃ φ : P.R →+* ZMod pA, IsQuot P (gA P) φ :=
  prime_field P _ pA rA (sparse 65 [(0, 1), (1, 1), (31, 1), (32, -1), (64, -1)]) hA
    (by simp [gA, sparse, List.range_succ, List.lookup, ev]; ring) (by decide +kernel) (by decide +kernel)

/-- classes 5 and 8: R/gR is the prime field with pB elements -/
theorem fieldB (P : Neg 64 K) : ∃ φ : P.R →+* ZMod pB, IsQuot P (gB P) φ :=
  prime_field P _ pB rB (sparse 61 [(0, 4), (9, -1), (55, -1), (60, 1)]) hB
    (by simp [gB, sparse, List.range_succ, List.lookup, ev]; ring) (by decide +kernel) (by decide +kernel)

instance : Fact (¬ IsSquare (rC : ZMod pC)) := ⟨fun ⟨t, ht⟩ => by
  have h1 : (rC : ZMod pC) ^ (pC / 2) = -1 := by
    rw [show (rC : ZMod pC) = (rC.toNat : ℕ) from by decide +kernel, ← pw_eq pC _ pC _ (by decide +kernel)]
    decide +kernel
  have t0 : t ≠ 0 := by rintro rfl; revert ht; decide +kernel
  rw [ht, ← sq, ← pow_mul, show 2 * (pC / 2) = pC - 1 from by decide +kernel,
    ZMod.pow_card_sub_one_eq_one t0] at h1
  revert h1; decide +kernel⟩
/-- the field with pC² elements -/
abbrev FC := QuadraticAlgebra (ZMod pC) rC 0

/-- class 16: R/gR is the field with pC² elements -/
theorem fieldC (P : Neg 64 K) : ∃ φ : P.R →+* FC, IsQuot P (gC P) φ := by
  let l := sparse 63 [(0, 4), (2, 1), (6, 1), (62, 1)]
  let l' := sparse 32 [(0, 4), (1, 1), (3, 1), (31, 1)]
  have e1 : gC P = ev (XR P) l := by simp [gC, l, sparse, List.range_succ, List.lookup, ev]; ring
  have e2 : gC P = ev (XR P ^ 2) l' := by simp [gC, l', sparse, List.range_succ, List.lookup, ev]; ring
  have h0 : gC P ∣ XR P ^ 2 - rC := ⟨ev (XR P) hC, by
    rw [e1, prodIs_sound _ (X_pow_d P) l hC [-rC, 0, 1] (by decide +kernel)]; simp [ev]; ring⟩
  have hp := dvd_char P _ 2 32 rfl rC h0 l' e2 pC (by decide +kernel)
  let y : FC := QuadraticAlgebra.omega
  have y2 : y ^ 2 = algebraMap (ZMod pC) FC rC := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl
  have hy : y ^ 64 = -1 := by
    rw [show 64 = 2 * 32 from rfl, pow_mul, y2, ← map_pow,
      show (rC : ZMod pC) ^ 32 = -1 from by decide +kernel]; simp
  have co : ∀ a b : ℤ, (a + b * y : FC) = ⟨a, b⟩ := fun a b => by ext <;> simp [y]
  refine ⟨_, isQuot_of P _ y hy rC 0 (by simpa using h0) ?_ (fun ⟨a, b⟩ => ?_) fun a b e => ?_⟩
  · have : lift P y hy (gC P) = algebraMap (ZMod pC) FC (4 + rC + rC ^ 3 + rC ^ 31) := by
      simp only [gC, map_add, map_pow, lift_X, map_ofNat, ← y2]; ring
    rw [this, show (4 + rC + rC ^ 3 + rC ^ 31 : ZMod pC) = 0 from by decide +kernel, map_zero]
  · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    exact ⟨a, b, (co a b).symm⟩
  · rw [co] at e
    have z : ∀ n : ℤ, (n : ZMod pC) = 0 → gC P ∣ (n : P.R) := fun n hn => by
      obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n pC).1 hn
      push_cast; exact hp.mul_right _
    exact dvd_add (z a (congrArg QuadraticAlgebra.re e)) ((z b (congrArg QuadraticAlgebra.im e)).mul_right _)

instance : CharP FC pC := charP_of_injective_algebraMap (algebraMap (ZMod pC) FC).injective pC
instance : Fintype FC := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd _ _).symm
theorem card_FC : Fintype.card FC = pC ^ 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_prod, ZMod.card, sq]

/-- the sizes: q ≡ 5 mod 8, q is prime to the characteristics, these exceed 2^64, and log₂ N is 138.12, 133.29
and 133.56 to two places -/
theorem sizes : q % 8 = 5 ∧ (pA.Coprime q ∧ pB.Coprime q ∧ pC.Coprime q) ∧
    (2 ^ 64 < pA ∧ 2 ^ 64 < pB ∧ 2 ^ 64 < pC) ∧
    (2 ^ 27623 < pA ^ 200 ∧ pA ^ 200 < 2 ^ 27625) ∧ (2 ^ 26657 < pB ^ 200 ∧ pB ^ 200 < 2 ^ 26659) ∧
    (2 ^ 26711 < (pC ^ 2) ^ 200 ∧ (pC ^ 2) ^ 200 < 2 ^ 26713) := by decide +kernel

#print axioms primes
#print axioms fieldA
#print axioms fieldB
#print axioms fieldC
#print axioms sizes
end Fields
