import Model.Sign.Nega
import Model.Sign.Fp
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

theorem eval_conj {ω' : R} (h : ω * ω' = 1) (a : NP R) : eval ω a.conj = eval ω' a := by
  have hn : ∀ n : Nat, ω ^ n * ω' ^ n = 1 := fun n => by
    rw [← CommSemiring.mul_pow, h, Semiring.one_pow]
  have hω' : ω' ^ 256 = -1 := by have := hn 256; rw [hω] at this; grind
  rw [eval_eq hω, eval_eq hω', ← sumTo_reflect 256 (fun k => a.f k * pw ω' k) (eval_per hω' a) 0]
  apply sumTo_congr; intro i _
  rw [conj_f, show (0 : Int) - i = -i by omega]
  have h1 := pw_add hω' (-i) i
  rw [show -(i : Int) + i = ((0 : Nat) : Int) by omega, pw_nat hω', pw_nat hω', Semiring.pow_zero] at h1
  have h2 := hn i
  rw [pw_nat hω]
  generalize pw ω' (-i) = u at *
  generalize ω ^ i = v at *
  generalize ω' ^ i = w at *
  have : v = u := by
    calc v = v * (u * w) := by rw [← h1]; grind
      _ = u * (v * w) := by grind
      _ = u := by rw [h2]; grind
  rw [this]

end root

/-- specs/moulin-majority-bytes.md, section 1: slot k of a polynomial a modulo P is ǎ_k = a(ψ^{2k+1}), for 0 ≤ k < 256. -/
def slot (ψ : R) (k : Nat) (a : NP R) : R := eval (ψ ^ (2 * k + 1)) a

section slots
variable {ψ : R} (hψ : ψ ^ 256 = -1)
include hψ

theorem slot_root (k : Nat) : (ψ ^ (2 * k + 1)) ^ 256 = -1 := by
  rw [← pow_mul', ← pow_mod hψ, show (2 * k + 1) * 256 % 512 = 256 by omega, hψ]

theorem isHom_slot (k : Nat) : IsHom (slot ψ k) := isHom_eval (slot_root hψ k)

theorem slot_C (k : Nat) (r : R) : slot ψ k (C r) = r := eval_C (slot_root hψ k) r

theorem slot_conj {k : Nat} (hk : k < 256) (a : NP R) : slot ψ k a.conj = slot ψ (255 - k) a := by
  apply eval_conj (slot_root hψ k)
  rw [← Semiring.pow_add, show 2 * k + 1 + (2 * (255 - k) + 1) = 512 by omega, pow_512 hψ]

theorem slot_sum_mul_conj (n : Nat) (g : Nat → R) (x s : Nat → NP R) {k : Nat} (hk : k < 256) :
    slot ψ k (sumTo n (fun i => C (g i) * x i * (s i).conj))
      = sumTo n (fun i => (g i * slot ψ k (x i)) * slot ψ (255 - k) (s i)) := by
  rw [(isHom_slot hψ k).map_sumTo]
  apply sumTo_congr; intro i _
  rw [(isHom_slot hψ k).map_mul, (isHom_slot hψ k).map_mul, slot_C hψ, slot_conj hψ hk]

end slots

theorem geom (w : R) (n : Nat) : (w - 1) * sumTo n (fun k => w ^ k) = w ^ n - 1 := by
  induction n with
  | zero => rw [sumTo_zero, Semiring.pow_zero]; grind
  | succ n ih => rw [sumTo_succ, Semiring.pow_succ]; grind

end NP

namespace NP
variable {F : Type} [Field F]

/-- The polynomial with given slots (inverse transform). It is linear in y, so it acts on shares. -/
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

open NP

def symSlots {R : Type} (y : Nat → R) (k : Nat) : R := if k < 128 then y k else y (255 - k)

theorem keygen_round6_gamma (g : Nat → FP) (s : Nat → NP FP) :
    let Γ := sumTo 11 (fun b => C (g b * g b) * s b * (s b).conj)
    let out := fun k => sumTo 11 (fun b => (g b * g b * slot ψ k (s b)) * slot ψ (255 - k) (s b))
    (∀ k, k < 128 → out k = slot ψ k Γ) ∧ (∀ k, k < 256 → slot ψ (255 - k) Γ = slot ψ k Γ) ∧
      interp ψ (symSlots out) = Γ := by
  intro Γ out
  have h1 : ∀ k, k < 256 → out k = slot ψ k Γ := fun k hk =>
    (slot_sum_mul_conj ψ_pow_256 11 (fun b => g b * g b) s s hk).symm
  have hΓ : Γ.conj = Γ := by
    show NP.conj (sumTo 11 _) = sumTo 11 _
    rw [conj_sumTo]
    exact sumTo_congr (fun b _ => by rw [conj_mul, conj_mul, conj_C, conj_conj]; grind)
  have h2 : ∀ k, k < 256 → slot ψ (255 - k) Γ = slot ψ k Γ := fun k hk => by
    rw [← slot_conj ψ_pow_256 hk, hΓ]
  refine ⟨fun k hk => h1 k (by omega), h2, ?_⟩
  apply ext_slot ψ_pow_256 (fun _ => ψ_pow_two_mul_ne_one) n256_ne_zero_P
  intro k hk
  rw [slot_interp ψ_pow_256 (fun _ => ψ_pow_two_mul_ne_one) n256_ne_zero_P _ hk, symSlots]
  split
  · exact h1 k hk
  · rw [h1 _ (by omega), h2 k hk]

theorem batch_round6_u (g : Nat → FP) (x sh : Nat → NP FP) :
    let u' := sumTo 11 (fun i => C (g i) * x i * (sh i).conj)
    let out := fun k => sumTo 11 (fun i => (g i * slot ψ k (x i)) * slot ψ (255 - k) (sh i))
    (∀ k, k < 256 → out k = slot ψ k u') ∧ interp ψ out = u' := by
  intro u' out
  have h1 : ∀ k, k < 256 → out k = slot ψ k u' := fun k hk =>
    (slot_sum_mul_conj ψ_pow_256 11 g x sh hk).symm
  refine ⟨h1, ?_⟩
  apply ext_slot ψ_pow_256 (fun _ => ψ_pow_two_mul_ne_one) n256_ne_zero_P
  intro k hk
  rw [slot_interp ψ_pow_256 (fun _ => ψ_pow_two_mul_ne_one) n256_ne_zero_P _ hk, h1 k hk]

end Sig
