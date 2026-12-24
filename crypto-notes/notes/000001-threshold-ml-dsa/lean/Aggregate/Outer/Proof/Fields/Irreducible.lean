import Mathlib
/-! # Irreducibility tests and arithmetic on bit strings

This module proves a Rabin-style criterion for the irreducibility of a polynomial over a finite field. It reads a
natural number as a polynomial over GF(2), with bit i as the coefficient of x^i, which is the convention for words in
section 1 of specs/aggregate-proof-system.md. It defines the carry-less product, reduction modulo a polynomial and
repeated squaring on such numbers, and proves that they agree with evaluation at a point of a commutative ring of
characteristic 2. The product needs its second factor to fit in the given number of bits, reduction and squaring need
the point to be a root of the modulus, and the claim on squaring covers the runs that return a value. With these tools
it shows that x^8 + x^4 + x^3 + x + 1, the polynomial of the byte field in section 8 of specs/aggregate-inner-proof.md, is irreducible over GF(2). -/


open Polynomial

namespace Aggregate.Circuit

universe u

theorem irreducible_of_rabin {F : Type u} [Field F] [Fintype F] (f : F[X]) (n Q : ℕ) (ms : List ℕ)
    (hQ : Fintype.card F = Q) (hdeg : f.natDegree = n) (hpos : 0 < n)
    (hms : ∀ d < n, 0 < d → ∃ m ∈ ms, Nat.gcd d n ∣ m)
    (H : ∀ (L : Type u) [Field L] [Algebra F L] (α : L), aeval α f = 0 →
      α ^ (Q ^ n) = α ∧ ∀ m ∈ ms, α ^ (Q ^ m) ≠ α) : Irreducible f := by
  classical
  have hf0 : f ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have hfu : ¬ IsUnit f := by
    intro h; have := natDegree_eq_zero_of_isUnit h; omega
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  haveI : Fact (Irreducible g) := ⟨hg⟩
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  haveI : Module.Finite F (AdjoinRoot g) := pb.finite
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite F
  letI : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = Q ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot g), hQ, pb.finrank]
    rfl
  have hroot : aeval (AdjoinRoot.root g) f = 0 := by
    obtain ⟨k, rfl⟩ := hgf
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  obtain ⟨h1, h2⟩ := H (AdjoinRoot g) (AdjoinRoot.root g) hroot
  have hd : (AdjoinRoot.root g) ^ (Q ^ g.natDegree) = AdjoinRoot.root g := by
    rw [← hcard]; exact FiniteField.pow_card _
  have hdpos : 0 < g.natDegree := hg.natDegree_pos
  have per : ∀ k, (AdjoinRoot.root g) ^ (Q ^ k) = AdjoinRoot.root g ↔
      Function.IsPeriodicPt (fun x : AdjoinRoot g => x ^ Q) k (AdjoinRoot.root g) := by
    intro k
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [pow_iterate]
  by_cases hlt : g.natDegree < n
  · exfalso
    obtain ⟨m, hm, hdvd⟩ := hms _ hlt hdpos
    exact h2 m hm ((per m).2 ((((per _).1 hd).gcd ((per _).1 h1)).trans_dvd hdvd))
  · have : Associated g f :=
      Polynomial.associated_of_dvd_of_natDegree_le hgf hf0 (by omega)
    exact this.irreducible hg

theorem card_adjoinRoot {F : Type u} [Field F] [Finite F] (f : F[X]) (hf : f ≠ 0) :
    Nat.card (AdjoinRoot f) = Nat.card F ^ f.natDegree := by
  let pb := AdjoinRoot.powerBasis hf
  haveI : Module.Finite F (AdjoinRoot f) := pb.finite
  rw [Module.natCard_eq_pow_finrank (K := F) (V := AdjoinRoot f), pb.finrank]
  rfl

section Bits

variable {R : Type*} [CommRing R]

def ev (x : R) (n : ℕ) : R :=
  Nat.binaryRec (motive := fun _ => R) 0 (fun b _ r => (if b then 1 else 0) + x * r) n

@[simp] theorem ev_zero (x : R) : ev x 0 = 0 := by simp [ev]

theorem ev_bit (x : R) (b : Bool) (n : ℕ) :
    ev x (Nat.bit b n) = (if b then 1 else 0) + x * ev x n := by
  unfold ev
  rw [Nat.binaryRec_eq]
  left; simp

theorem ev_two_mul (x : R) (n : ℕ) : ev x (2 * n) = x * ev x n := by
  have := ev_bit x false n
  simpa [Nat.bit] using this

theorem ev_two_mul_add_one (x : R) (n : ℕ) : ev x (2 * n + 1) = 1 + x * ev x n := by
  have := ev_bit x true n
  simpa [Nat.bit] using this

@[simp] theorem ev_one (x : R) : ev x 1 = 1 := by
  simpa using ev_two_mul_add_one x 0

theorem ev_shiftLeft (x : R) (n k : ℕ) : ev x (n <<< k) = x ^ k * ev x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, ev_two_mul, ih]; ring

theorem ev_two_pow (x : R) (k : ℕ) : ev x (2 ^ k) = x ^ k := by
  have := ev_shiftLeft x 1 k
  simpa [Nat.shiftLeft_eq] using this

@[simp] theorem ev_two (x : R) : ev x 2 = x := by simpa using ev_two_pow x 1

theorem ev_eq_sum (x : R) (k : ℕ) : ∀ n < 2 ^ k,
    ev x n = ∑ i ∈ Finset.range k, if n.testBit i then x ^ i else 0 := by
  induction k with
  | zero => intro n hn; have : n = 0 := by simpa using hn
            subst this; simp
  | succ k ih =>
    intro n hn
    induction n using Nat.bitCasesOn with
    | bit b m =>
      have hm : m < 2 ^ k := by
        cases b <;> simp [Nat.bit, pow_succ] at hn <;> omega
      rw [ev_bit, ih m hm, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_bit_succ]
        split_ifs <;> ring
      · rw [Nat.testBit_bit_zero]; cases b <;> simp

theorem ev_map {S : Type*} [CommRing S] (φ : R →+* S) (x : R) (n : ℕ) :
    φ (ev x n) = ev (φ x) n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih => rw [ev_bit, ev_bit, map_add, map_mul, ih]; cases b <;> simp

variable [CharP R 2]

theorem ev_xor (x : R) (a b : ℕ) : ev x (a ^^^ b) = ev x a + ev x b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit s a ih =>
    induction b using Nat.bitCasesOn with
    | bit t b =>
      rw [Nat.xor_bit, ev_bit, ev_bit, ev_bit, ih]
      have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
      cases s <;> cases t <;> simp <;> first | ring1 | linear_combination (-1 : R) * h2

/-- `clmul fuel a b acc` is `acc` XOR the carry-less product of `a` with the low `fuel` bits of `b`. Each set bit i of `b`
with i < `fuel` XORs `a` shifted left by i places into `acc`. For `b` below 2^`fuel` this adds to `acc` the full
product of `a` and `b` as polynomials over GF(2), with no reduction. -/
def clmul : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, a, b, acc => clmul fuel (2 * a) (b / 2) (if b % 2 = 1 then acc ^^^ a else acc)

theorem ev_clmul (x : R) : ∀ (fuel a b acc : ℕ), b < 2 ^ fuel →
    ev x (clmul fuel a b acc) = ev x acc + ev x a * ev x b
  | 0, a, b, acc, h => by
    have : b = 0 := by simpa using h
    subst this; simp [clmul]
  | fuel + 1, a, b, acc, h => by
    have hb : b / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [clmul, ev_clmul x fuel _ _ _ hb, ev_two_mul]
    split_ifs with h1
    · have e : b = 2 * (b / 2) + 1 := by omega
      rw [ev_xor]; conv_rhs => rw [e, ev_two_mul_add_one]
      ring
    · have e : b = 2 * (b / 2) := by omega
      conv_rhs => rw [e, ev_two_mul]
      ring

def redc (f deg : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => redc f deg fuel (if (n >>> (deg + fuel)) % 2 = 1 then n ^^^ (f <<< fuel) else n)

theorem ev_redc (x : R) (f deg : ℕ) (hf : ev x f = 0) : ∀ (fuel n : ℕ),
    ev x (redc f deg fuel n) = ev x n
  | 0, n => rfl
  | fuel + 1, n => by
    rw [redc, ev_redc x f deg hf fuel]
    split_ifs
    · rw [ev_xor, ev_shiftLeft, hf]; ring
    · rfl

def mulm (f deg a b : ℕ) : ℕ := redc f deg deg (clmul deg a b 0)

theorem ev_mulm (x : R) (f deg : ℕ) (hf : ev x f = 0) (a b : ℕ) (hb : b < 2 ^ deg) :
    ev x (mulm f deg a b) = ev x a * ev x b := by
  rw [mulm, ev_redc x f deg hf, ev_clmul x _ _ _ _ hb]; simp

def frobm (f deg : ℕ) : ℕ → ℕ → Option ℕ
  | 0, a => some a
  | k + 1, a => if a < 2 ^ deg then frobm f deg k (mulm f deg a a) else none

theorem ev_frobm (x : R) (f deg : ℕ) (hf : ev x f = 0) : ∀ (k a r : ℕ),
    frobm f deg k a = some r → ev x r = ev x a ^ (2 ^ k)
  | 0, a, r, h => by simp [frobm] at h; subst h; simp
  | k + 1, a, r, h => by
    rw [frobm] at h
    split_ifs at h with ha
    rw [ev_frobm x f deg hf k _ r h, ev_mulm x f deg hf a a ha, pow_succ']
    ring

end Bits

theorem frob_ne_of_cert {L : Type*} [Field L] [CharP L 2] (α : L) (f deg k r u : ℕ)
    (hf : ev α f = 0) (h1 : frobm f deg k 2 = some r) (hu : u < 2 ^ deg)
    (h2 : mulm f deg (r ^^^ 2) u = 1) : α ^ (2 ^ k) ≠ α := by
  intro h
  have e1 := ev_frobm α f deg hf k 2 r h1
  have e2 := ev_mulm α f deg hf (r ^^^ 2) u hu
  rw [h2, ev_xor, e1, ev_two, h, CharTwo.add_self_eq_zero, zero_mul, ev_one] at e2
  exact one_ne_zero e2

theorem frob_eq_of_cert {L : Type*} [Field L] [CharP L 2] (α : L) (f deg k : ℕ)
    (hf : ev α f = 0) (h1 : frobm f deg k 2 = some 2) : α ^ (2 ^ k) = α := by
  have e1 := ev_frobm α f deg hf k 2 2 h1
  rw [ev_two] at e1; exact e1.symm

theorem ev_aes {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    ev x 0x11b = x ^ 8 + x ^ 4 + x ^ 3 + x + 1 := by
  have : (0x11b : ℕ) = 2 ^ 8 ^^^ 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^^^ 1 := by decide
  rw [this]; simp only [ev_xor, ev_two_pow, ev_two, ev_one]

theorem aes_irreducible : Irreducible (X ^ 8 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_rabin _ 8 2 [4] (ZMod.card 2) (by compute_degree!) (by norm_num)
    (by decide) ?_
  intro L _ _ α hα
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  have hf : ev α 0x11b = 0 := by rw [ev_aes]; simpa using hα
  refine ⟨frob_eq_of_cert α 0x11b 8 8 hf (by decide +kernel), ?_⟩
  intro m hm
  have : m = 4 := by simpa using hm
  subst this
  exact frob_ne_of_cert α 0x11b 8 4 94 81 hf (by decide +kernel) (by decide) (by decide +kernel)

end Aggregate.Circuit
