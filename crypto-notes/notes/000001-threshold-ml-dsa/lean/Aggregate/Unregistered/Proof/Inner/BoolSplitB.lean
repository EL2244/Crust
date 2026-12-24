import Aggregate.Inner.Proof.BoolHalf.Lin
import Aggregate.Unregistered.Statement.Inner.BoolDefs
open Aggregate.Iop.Inner.BoolProof

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (rowv lam dl pB sum_dl sum_dl' drop_bits eqv_bits_mod cr_bits pulled_bits bit6 split20 adjoint)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK.SplitB

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

def on (x k : Fin 2) (a : E) : E := if x = k then a else 0

noncomputable def part (tl U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) (c : CCirc) (z : ℕ → W) : E :=
  ∑ t ∈ range 64, genAt B D c z (on x 0 (eqv tl D.rt t)) (on x 1 (eqv tl D.zt t)) t +
    ∑ u ∈ range U, unitAt B D c z (on x 0 (eqv tl D.rt (t0 u))) (on x 1 (eqv tl D.zt (t0 u))) u

variable [CharP E 2]

theorem wrow_gen (tl U : ℕ) (t0 : ℕ → ℕ) (x : Fin 2) {b e g t : ℕ} (hb : b < 64) (he : e < 8) (hg : g < 16)
    (ht : t < 64) :
    wrow B D tl U t0 x (bitsOf (128 * (8 * (16 * t + g) + e) + b)) = D.lag b *
      (D.al 4 * (dl e 2 + B.g 1 * dl e 5) * B.zk (16 + g) * on x 0 (eqv tl D.rt t) +
        (D.al 0 * dl e 0 + D.al 1 * dl e 1 + B.g 1 * D.al 2 * dl e 3 + D.al 3 * dl e 4) *
          eqv 5 D.zy (16 + g) * on x 1 (eqv tl D.zt t)) := by
  set ρ := 128 * (8 * (16 * t + g) + e) + b with hρ
  have e1 : ∀ k < 2 ^ 3, eqv 3 (bitsOf (ρ / 2 ^ 7) : ℕ → E) k = dl e k := fun k hk => by
    rw [eqv_bits_mod 3 _ hk, show ρ / 2 ^ 7 % 2 ^ 3 = e by omega]
  have e2 : ∀ F : ℕ → E, ∑ y ∈ range 16, eqv 4 (bitsOf (ρ / 2 ^ 7 / 2 ^ 3) : ℕ → E) y * F y = F g :=
    fun F => by
      rw [← sum_dl hg F]
      exact sum_congr rfl fun y hy => by
        rw [eqv_bits_mod 4 _ (mem_range.1 hy), show ρ / 2 ^ 7 / 2 ^ 3 % 2 ^ 4 = g by omega]
  have e3 : ∀ F : ℕ → E, ∑ y ∈ range 64, eqv 6 (bitsOf (ρ / 2 ^ 7 / 2 ^ 7) : ℕ → E) y * F y = F t :=
    fun F => by
      rw [← sum_dl ht F]
      exact sum_congr rfl fun y hy => by
        rw [eqv_bits_mod 6 _ (mem_range.1 hy), show ρ / 2 ^ 7 / 2 ^ 7 % 2 ^ 6 = t by omega]
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl
  · simp only [wrow, if_true, drop_bits, cr_bits, bit6, if_neg (show ¬ ρ / 64 % 2 = 1 by omega), on,
      if_neg (show ¬ (0 : Fin 2) = 1 by decide)]
    rw [e1 2 (by norm_num), e1 5 (by norm_num), e2 fun y => B.zk (16 + y), e3 (eqv tl D.rt),
      show (ρ % 64 + 0) % 64 = b by omega]
    ring
  · simp only [wrow, if_true, drop_bits, cr_bits, bit6, if_neg (show ¬ ρ / 64 % 2 = 1 by omega), on,
      if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    rw [e1 0 (by norm_num), e1 1 (by norm_num), e1 3 (by norm_num), e1 4 (by norm_num),
      e2 fun y => eqv 5 D.zy (16 + y), e3 (eqv tl D.zt), show (ρ % 64 + 0) % 64 = b by omega]
    ring

theorem wrow_unit (tl U : ℕ) (hU : U ≤ 256) (t0 : ℕ → ℕ) (x : Fin 2) {b l u : ℕ} (hb : b < 64) (hl : l < 32)
    (hu : u < 256) :
    wrow B D tl U t0 x (bitsOf (128 * (32 * u + l) + 64 + b)) =
      (∑ k ∈ range U, dl u k * (D.al 4 * on x 0 (eqv tl D.rt (t0 k)))) * pB D B.wb0 b l +
        (∑ k ∈ range U, dl u k * on x 1 (eqv tl D.zt (t0 k))) * pB D (B.wb1 D) b l := by
  set ρ := 128 * (32 * u + l) + 64 + b with hρ
  have e1 : ∀ F : ℕ → E, ∑ k ∈ range U, eqv 8 (bitsOf (ρ / 2 ^ 7 / 2 ^ 5) : ℕ → E) k * F k =
      ∑ k ∈ range U, dl u k * F k := fun F => sum_congr rfl fun k hk => by
    rw [eqv_bits_mod 8 _ (by have := mem_range.1 hk; omega), show ρ / 2 ^ 7 / 2 ^ 5 % 2 ^ 8 = u by omega]
  have hx : x = 0 ∨ x = 1 := by omega
  rcases hx with rfl | rfl
  · simp only [wrow, if_true, drop_bits, pulled_bits, bit6, if_pos (show ρ / 64 % 2 = 1 by omega), on,
      if_neg (show ¬ (0 : Fin 2) = 1 by decide)]
    rw [e1 fun k => eqv tl D.rt (t0 k), show ρ % 64 = b by omega,
      show ρ / 2 ^ 7 % 32 = l by omega, CharTwo.add_self_eq_zero, zero_mul]
    simp only [mul_left_comm _ (D.al 4), ← mul_sum, mul_zero, sum_const_zero]
    ring
  · simp only [wrow, if_true, drop_bits, pulled_bits, bit6, if_pos (show ρ / 64 % 2 = 1 by omega), on,
      if_neg (show ¬ (1 : Fin 2) = 0 by decide)]
    rw [e1 fun k => eqv tl D.zt (t0 k), show ρ % 64 = b by omega,
      show ρ / 2 ^ 7 % 32 = l by omega, CharTwo.add_self_eq_zero, zero_mul]
    simp only [mul_zero, sum_const_zero]
    ring

theorem wrow_sum (tl U : ℕ) (hU : U ≤ 256) (t0 : ℕ → ℕ) (x : Fin 2) (c : CCirc) (z : ℕ → W) :
    ∑ ρ ∈ range (2 ^ 20), wrow B D tl U t0 x (bitsOf ρ) * rowv c z ρ = part B D tl U t0 x c z := by
  rw [split20, part]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) ?_
  · have ht := mem_range.1 ht
    rw [genAt, sum_range]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm, sum_range]
    refine sum_congr rfl fun b _ => ?_
    have : ∀ e ∈ range 8, wrow B D tl U t0 x (bitsOf (128 * (8 * (16 * t + g) + e) + b)) *
        rowv c z (128 * (8 * (16 * t + g) + e) + b) = D.lag b *
        (D.al 4 * (dl e 2 + B.g 1 * dl e 5) * B.zk (16 + g) * on x 0 (eqv tl D.rt t) +
          (D.al 0 * dl e 0 + D.al 1 * dl e 1 + B.g 1 * D.al 2 * dl e 3 + D.al 3 * dl e 4) *
            eqv 5 D.zy (16 + g) * on x 1 (eqv tl D.zt t)) *
          Chi.bit (rowB c z 0 (8 * (16 * t + g) + e) b) := by
      intro e he
      have hb := b.2
      rw [wrow_gen B D tl U t0 x hb (mem_range.1 he) g.2 ht, rowv,
        show (128 * (8 * (16 * t + g) + e) + b) / 64 % 2 = 0 by omega,
        show (128 * (8 * (16 * t + g) + e) + b) / 128 = 8 * (16 * t + g) + e by omega,
        show (128 * (8 * (16 * t + g) + e) + b) % 64 = b by omega]
    rw [sum_congr rfl this]
    simp only [sum_range_succ, range_zero, sum_empty, dl]
    norm_num
    ring
  · have a1 : ∀ wt u, ∑ l ∈ range 32, ∑ b ∈ range 64,
        pB D wt b l * Chi.bit (rowB c z 1 (32 * u + l) b) = lam D wt (inp c z u) := fun wt u =>
      adjoint D wt _ (fun l b => Chi.bit (rowB c z 1 (32 * u + l) b)) fun x y b => rfl
    have a2 : ∀ u ∈ range 256, ∑ l ∈ range 32, ∑ b ∈ range 64,
        wrow B D tl U t0 x (bitsOf (128 * (32 * u + l) + 64 + b)) * rowv c z (128 * (32 * u + l) + 64 + b) =
        ∑ k ∈ range U, dl u k * unitAt B D c z (on x 0 (eqv tl D.rt (t0 k))) (on x 1 (eqv tl D.zt (t0 k))) u := by
      intro u hu
      have : ∑ k ∈ range U, dl u k * unitAt B D c z (on x 0 (eqv tl D.rt (t0 k))) (on x 1 (eqv tl D.zt (t0 k))) u =
          (∑ k ∈ range U, dl u k * (D.al 4 * on x 0 (eqv tl D.rt (t0 k)))) * lam D B.wb0 (inp c z u) +
          (∑ k ∈ range U, dl u k * on x 1 (eqv tl D.zt (t0 k))) * lam D (B.wb1 D) (inp c z u) := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by rw [unitAt]; ring
      rw [this, ← a1, ← a1, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [wrow_unit B D tl U hU t0 x hb (mem_range.1 hl) (mem_range.1 hu), rowv,
        show (128 * (32 * u + l) + 64 + b) / 64 % 2 = 1 by omega,
        show (128 * (32 * u + l) + 64 + b) / 128 = 32 * u + l by omega,
        show (128 * (32 * u + l) + 64 + b) % 64 = b by omega]
      ring
    rw [sum_congr rfl a2, sum_comm]
    exact sum_congr rfl fun k hk => sum_dl' (show k < 256 by have := mem_range.1 hk; omega) fun u =>
      unitAt B D c z (on x 0 (eqv tl D.rt (t0 k))) (on x 1 (eqv tl D.zt (t0 k))) u

end Aggregate.Iop.Inner.Any.BoolK.SplitB
