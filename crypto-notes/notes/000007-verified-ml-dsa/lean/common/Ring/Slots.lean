import Ring.Negacyclic
import Ring.Fp
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace NP
variable {R : Type} [CommRing R]

/-- The value a(ω) of the polynomial of degree below 256 with the coefficients of a. -/
def eval (ω : R) (a : NP R) : R := sumTo 256 (fun i => a.coeff i * ω ^ i)

/-- ω^k for an integer k, when ω^512 = 1. -/
def pw (ω : R) (k : Int) : R := ω ^ (k % 512).toNat

section root
variable {ω : R} (hω : ω ^ 256 = -1)
include hω

theorem pow_512 : ω ^ 512 = 1 := by
  rw [show 512 = 256 + 256 by rfl, Semiring.pow_add, hω]; grind

theorem pow_mod (n : Nat) : ω ^ (n % 512) = ω ^ n := by
  conv => rhs; rw [← Nat.div_add_mod n 512, Semiring.pow_add, pow_mul', pow_512 hω, Semiring.one_pow]
  grind

theorem pw_nat (n : Nat) : pw ω n = ω ^ n := by
  unfold pw; rw [← pow_mod hω n]; congr 1

theorem pw_add (i j : Int) : pw ω (i + j) = pw ω i * pw ω j := by
  unfold pw
  rw [← Semiring.pow_add, ← pow_mod hω ((i % 512).toNat + (j % 512).toNat)]; congr 1; omega

theorem pw_anti (i : Int) : pw ω (i + 256) = - pw ω i := by
  rw [pw_add hω, show (256 : Int) = ((256 : Nat) : Int) from rfl, pw_nat hω, hω]; grind

theorem eval_eq (a : NP R) : eval ω a = sumTo 256 (fun i => a.f i * pw ω i) :=
  sumTo_congr (fun i _ => by rw [pw_nat hω]; rfl)

theorem eval_per (a : NP R) (i : Int) :
    a.f (i + (256 : Nat)) * pw ω (i + (256 : Nat)) = a.f i * pw ω i := by
  rw [show i + (256 : Nat) = i + 256 by omega, a.anti, pw_anti hω]; grind

theorem eval_mul (a b : NP R) : eval ω (a * b) = eval ω a * eval ω b := by
  rw [eval_eq hω, eval_eq hω, eval_eq hω]
  have h1 : sumTo 256 (fun k => (a * b).f k * pw ω k)
      = sumTo 256 (fun k => sumTo 256 (fun i => a.f i * pw ω i * (b.f (k + -i) * pw ω (k + -i)))) := by
    apply sumTo_congr; intro k _
    rw [mul_f, ← sumTo_mul_right]
    apply sumTo_congr; intro i _
    have := pw_add hω (i : Int) (k + -i)
    rw [show (i : Int) + (k + -i) = k by omega] at this
    rw [this, show (k : Int) + -i = k - i by omega]; grind
  rw [h1, sumTo_comm, ← sumTo_mul_right]
  apply sumTo_congr; intro i _
  rw [sumTo_mul_left, sumTo_shift 256 (fun k => b.f k * pw ω k) (eval_per hω b) (-i)]

theorem eval_C (r : R) : eval ω (C r) = r := by
  unfold eval coeff
  rw [sumTo_single 256 0 _ (by omega)]
  · rw [C_f, show (delta ((0 : Nat) : Int) : R) = 1 from if_pos (by omega), Semiring.pow_zero]; grind
  · intro i hi h0
    rw [C_f, show (delta (i : Int) : R) = 0 by unfold delta; rw [if_neg (by omega), if_neg (by omega)]]; grind

theorem isHom_eval : IsHom (eval ω) where
  map_one := eval_C hω 1
  map_add a b := by
    unfold eval coeff; rw [← sumTo_add]; exact sumTo_congr (fun i _ => by rw [add_f]; grind)
  map_mul := eval_mul hω

end root

/-- Slot k of a polynomial a modulo P is ǎ_k = a(ψ^{2k+1}), for 0 ≤ k < 256. -/
def slot (ψ : R) (k : Nat) (a : NP R) : R := eval (ψ ^ (2 * k + 1)) a

section slots
variable {ψ : R} (hψ : ψ ^ 256 = -1)
include hψ

theorem slot_root (k : Nat) : (ψ ^ (2 * k + 1)) ^ 256 = -1 := by
  rw [← pow_mul', ← pow_mod hψ, show (2 * k + 1) * 256 % 512 = 256 by omega, hψ]

theorem isHom_slot (k : Nat) : IsHom (slot ψ k) := isHom_eval (slot_root hψ k)

end slots

theorem geom (w : R) (n : Nat) : (w - 1) * sumTo n (fun k => w ^ k) = w ^ n - 1 := by
  induction n with
  | zero => rw [sumTo_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [sumTo_succ, Semiring.pow_succ]; grind

end NP

namespace NP
variable {F : Type} [Field F]

/-- The polynomial with given slots (inverse transform). It is linear in y. -/
def interp (ψ : F) (y : Nat → F) : NP F :=
  ofCoeffs (fun j => 256⁻¹ * sumTo 256 (fun k => y k * pw ψ (-((2 * k + 1) * j))))

section inverse
variable {ψ : F} (hψ : ψ ^ 256 = -1) (hord : ∀ m, 0 < m → m < 256 → ψ ^ (2 * m) ≠ 1) (h256 : (256 : F) ≠ 0)
include hψ hord

theorem char_sum (d : Int) (h1 : -256 < d) (h2 : d < 256) :
    sumTo 256 (fun k => pw ψ (2 * k * d)) = if d = 0 then 256 else 0 := by
  split
  · next h =>
    subst h
    rw [sumTo_congr (g := fun _ => 1) (fun k _ => by
      rw [show 2 * (k : Int) * 0 = ((0 : Nat) : Int) by omega, pw_nat hψ, Semiring.pow_zero]), sumTo_const,
      ← Semiring.ofNat_eq_natCast]; grind
  · next h =>
    have hm : ∃ m : Nat, 0 < m ∧ m < 256 ∧ ∃ t : Int, d = m + 256 * t := ⟨(d % 256).toNat, by omega, by omega, d / 256, by omega⟩
    obtain ⟨m, m0, m1, t, ht⟩ := hm
    have e : ∀ k : Nat, pw ψ (2 * k * d) = (ψ ^ (2 * m)) ^ k := by
      intro k
      rw [← pow_mul', ← pw_nat hψ]
      unfold pw
      congr 2
      have : 2 * (k : Int) * d = ((2 * m * k : Nat) : Int) + 512 * (k * t) := by
        rw [ht, Int.natCast_mul, Int.natCast_mul]; grind
      rw [this, Int.add_mul_emod_self_left]
    rw [sumTo_congr (fun k _ => e k)]
    have g := geom (ψ ^ (2 * m)) 256
    rw [← pow_mul', ← pow_mod hψ (2 * m * 256), show 2 * m * 256 % 512 = 0 by omega, Semiring.pow_zero] at g
    have hne := hord m m0 m1
    rcases Field.of_mul_eq_zero (show (ψ ^ (2 * m) - 1) * sumTo 256 (fun k => (ψ ^ (2 * m)) ^ k) = 0 by
      rw [g]; grind) with h | h
    · exact absurd (by grind) hne
    · exact h

theorem slot_eq_pw (k : Nat) (a : NP F) :
    slot ψ k a = sumTo 256 (fun i => a.coeff i * pw ψ ((2 * k + 1) * i)) := by
  unfold slot eval
  apply sumTo_congr; intro i _
  rw [← pow_mul', ← pw_nat hψ]; congr 2

include h256

theorem interp_slot (a : NP F) : interp ψ (fun k => slot ψ k a) = a := by
  apply ext_coeff; intro j hj
  rw [interp, coeff_ofCoeffs _ hj]
  have h1 : sumTo 256 (fun k => slot ψ k a * pw ψ (-((2 * k + 1) * j)))
      = sumTo 256 (fun k => sumTo 256 (fun i => a.coeff i * pw ψ (i - j) * pw ψ (2 * k * (i - j)))) := by
    apply sumTo_congr; intro k _
    rw [slot_eq_pw hψ hord, ← sumTo_mul_right]
    apply sumTo_congr; intro i _
    rw [Semiring.mul_assoc, Semiring.mul_assoc, ← pw_add hψ, ← pw_add hψ]; congr 2; grind
  rw [h1, sumTo_comm, sumTo_single 256 j _ hj]
  · rw [sumTo_mul_left, char_sum hψ hord _ (by omega) (by omega), if_pos (by omega),
      show (j : Int) - j = ((0 : Nat) : Int) by omega, pw_nat hψ, Semiring.pow_zero]
    grind
  · intro i hi hij
    rw [sumTo_mul_left, char_sum hψ hord _ (by omega) (by omega), if_neg (by omega)]; grind

theorem slot_interp (y : Nat → F) {l : Nat} (hl : l < 256) : slot ψ l (interp ψ y) = y l := by
  rw [slot_eq_pw hψ hord]
  have h1 : sumTo 256 (fun j => (interp ψ y).coeff j * pw ψ ((2 * l + 1) * j))
      = sumTo 256 (fun j => sumTo 256 (fun k => 256⁻¹ * y k * pw ψ (2 * j * (l - k)))) := by
    apply sumTo_congr; intro j hj
    rw [interp, coeff_ofCoeffs _ hj, ← sumTo_mul_left, ← sumTo_mul_right]
    apply sumTo_congr; intro k _
    rw [Semiring.mul_assoc, Semiring.mul_assoc, Semiring.mul_assoc, ← pw_add hψ]; congr 3; grind
  rw [h1, sumTo_comm, sumTo_single 256 l _ hl]
  · rw [sumTo_mul_left, char_sum hψ hord _ (by omega) (by omega), if_pos (by omega)]; grind
  · intro k hk hkl
    rw [sumTo_mul_left, char_sum hψ hord _ (by omega) (by omega), if_neg (by omega)]; grind

theorem ext_slot {a b : NP F} (h : ∀ k, k < 256 → slot ψ k a = slot ψ k b) : a = b := by
  rw [← interp_slot hψ hord h256 a, ← interp_slot hψ hord h256 b]
  apply ext_coeff; intro j hj
  rw [interp, interp, coeff_ofCoeffs _ hj, coeff_ofCoeffs _ hj]
  congr 1
  exact sumTo_congr (fun k hk => by rw [h k hk])

end inverse

end NP

end Sig
