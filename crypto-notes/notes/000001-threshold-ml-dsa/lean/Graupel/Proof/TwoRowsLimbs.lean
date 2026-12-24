import Graupel.Proof.RowsLimbs
import Graupel.Proof.RowsMaps
import Graupel.Proof.TwoRowsSpec
open Common Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Two.Rows
export Graupel.RingSk (ofOk image)
open Finset Function Polynomial Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (prim_mul)

theorem row_primes : ∀ r ∈ allRows, r.primes.Nodup ∧ ∀ p ∈ r.primes, p ∈ chainPrimes := by decide +kernel
variable {r : Row} (hr : r ∈ allRows)
include hr
theorem row_prime : ∀ p ∈ r.primes, p.Prime := fun p hp => chain_prime p ((row_primes r hr).2 p hp)
theorem zero_iff (y : RingSk) : RingSk.reduce r.Q y = 0 ↔ ∀ p ∈ r.primes, RingSk.reduce p y = 0 := by
  simp only [cut_zero_iff]; exact Rows.prod_dvd_iff y _ (row_primes r hr).1 (row_prime hr)
theorem eq_iff (y y' : RingSk) : RingSk.reduce r.Q y = RingSk.reduce r.Q y' ↔ ∀ p ∈ r.primes, RingSk.reduce p y = RingSk.reduce p y' := by
  simp only [← sub_eq_zero (a := RingSk.reduce _ y), ← map_sub]; exact zero_iff hr _
theorem payload_iff (x : SkSecret) (s : Pair) (γ : Gamma) (y : RingSk) :
    RingSk.reduce r.Q y = r.payload x s γ ↔ ∀ p ∈ r.primes, RingSk.reduce p y = RingSk.reduce p (r.limb x s γ p) := by
  rw [Row.payload, eq_iff hr]
  exact forall₂_congr fun p hp => by rw [Row.Q, cut_join (row_primes r hr).1 (row_prime hr) _ hp]
theorem coprime_limb {p : ℕ} (hp : p ∈ r.primes) : (769 : ℕ).Coprime p :=
  (Nat.coprime_primes (by norm_num) (row_prime hr p hp)).2 fun e => absurd (e ▸ (row_primes r hr).2 p hp) (by decide)
omit hr
theorem phases_held : Phases := fun r hr => by
  have unit : IsUnit (RingSk.reduce r.Q Rows.tp) := .of_mul_eq_one (RingSk.reduce r.Q (-five tpBar * inverseMod 769 r.Q)) (by
    rw [← map_mul, ← mul_assoc, mul_neg, tp_bar, neg_neg]
    exact_mod_cast inverse_spec (NeZero.ne r.Q) (Nat.coprime_list_prod_right_iff.2 fun p => coprime_limb hr))
  have seed x s γ b (k : r.kind = .seed b) : RingSk.reduce r.Q Rows.tp * r.payload x s γ = RingSk.reduce r.Q (RingSk.element (x.2 b)) := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (r.payload x s γ)
    rw [← hy]
    refine (map_mul (RingSk.reduce r.Q) ..).symm.trans ((eq_iff hr ..).2 fun p hp => ?_)
    have := inverse_spec (row_prime hr p hp).ne_zero (coprime_limb hr hp)
    rw [map_mul, (payload_iff hr x s γ y).1 hy p hp, ← map_mul, Row.limb, k, ← one_mul (RingSk.reduce p (RingSk.element (x.2 b))), ← this, ← map_mul]
    simp only [elt_times]
    exact congrArg _ (by push_cast; linear_combination -(RingSk.element (x.2 b) * inverseMod 769 p) * tp_bar)
  refine ⟨unit, fun x s γ => ⟨fun b k => ⟨seed x s γ b k, fun x' e h => unit.mul_left_cancel ?_⟩, fun i k => ?_⟩⟩
  · rw [mul_add, seed x s γ b k, seed x' s γ b k, h, map_add, map_mul]
  · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (r.payload x s γ)
    rw [← hy, ← map_pow]
    refine (map_mul (RingSk.reduce r.Q) ..).symm.trans ((eq_iff hr ..).2 fun p hp => ?_)
    have := inverse_spec (row_prime hr p hp).ne_zero ((coprime_limb hr hp).pow_left 4)
    rw [map_mul, (payload_iff hr x s γ y).1 hy p hp, ← map_mul, Row.limb, k, ← one_mul (RingSk.reduce p (RingSk.element (keyRowSum i s))), ← this, ← map_mul]
    simp only [elt_times]
    exact congrArg _ (by linear_combination (RingSk.element (keyRowSum i s) * inverseMod P4 p) * tp_four)
theorem odd_moves : ∀ r ∈ allRows, (r.kind.move.getD (1, 0, 0, 0)).1.gcd 512 = 1 := by decide +kernel
theorem maps_held : Maps := fun r hr m k => by
  have hx := (up_prim RingOk.X_prim).pow_of_coprime m.1 (by simpa [k, RowKind.move] using odd_moves r hr)
  have hy := zeta5_prim.pow_of_coprime (2 ^ m.2.1) (Nat.Coprime.pow_left _ (by norm_num))
  have hz := (up_prim RingOk.zeta7_prim).pow_of_coprime (3 ^ m.2.2.1) (Nat.Coprime.pow_left _ (by norm_num))
  have hu := (up_prim RingOk.zeta11_prim).pow_of_coprime (2 ^ m.2.2.2) (Nat.Coprime.pow_left _ (by norm_num))
  obtain ⟨φ, e5, eX, e7, e11⟩ := exists_hom hy hx hz hu
  have prim : IsPrimitiveRoot (φ gen) (39424 * 5) := by
    rw [gen, RingOk.gen, map_mul, map_mul ofOk, map_mul ofOk, map_mul, map_mul, e5, eX, e7, e11]
    exact prim_mul (prim_three hx hz hu) hy (by norm_num)
  obtain ⟨i, -, hi⟩ := prim.eq_pow_of_pow_eq_one (IsPrimitiveRoot.coe_submonoidClass_iff.1 gen_prim).pow_eq_one
  have onto : Surjective φ := fun y => by
    obtain ⟨f, rfl⟩ := power.exists_eq_aeval' y
    exact ⟨aeval (gen ^ i) f, (aeval_algHom_apply φ.toIntAlgHom _ f).symm.trans
      (congrArg (aeval · f) ((map_pow φ ..).trans (hi.trans power_gen.symm)))⟩
  have inj : Injective φ := OrzechProperty.injective_of_surjective_endomorphism φ.toIntAlgHom.toLinearMap onto
  have all (v : Parts) : image m v = φ (RingSk.element v) := by rw [RingSk.element, map_value, e5, eX, e7, e11, image]
  exact ⟨.ofBijective φ ⟨inj, onto⟩, all, eX, e5, e7, e11⟩
end Graupel.Proof.Two.Rows
