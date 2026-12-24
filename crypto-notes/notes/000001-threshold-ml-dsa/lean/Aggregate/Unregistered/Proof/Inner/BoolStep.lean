import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Unregistered.Proof.Inner.BoolStepA

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.BoolProof (rowB lam dl sum_dl sum_dl' pB drop_bits eqv_bits_mod pulled_bits cr_bits adjoint sum25)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

namespace Step

open Aggregate.Iop.Inner.Any.BoolK.StepA

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)
  (c : CCirc) (sel : Bool) (z : ℕ → W)

theorem pick_step (J : Finset ℕ) (q : ℕ → ℕ → E) (τ : ℕ → ℕ → ℕ)
    (hτ : ∀ u < 5, ∀ j ∈ J, τ u j < 2 ^ 7) (X : ℕ → E) :
    ∑ t ∈ range (2 ^ 7), (∑ u ∈ range 5, ∑ j ∈ J, q u j * dl t (τ u j)) * X t =
      ∑ u ∈ range 5, ∑ j ∈ J, q u j * X (τ u j) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_dl' (hτ u (mem_range.1 hu) j hj) X, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem step_split (r : ℕ → E) (β : ℕ) {t : ℕ} (ht : t < 2 ^ 7) :
    eqv 12 r (2 ^ 7 * β + t) = eqv 7 r t * eqv 5 (drop 7 r) β := eqv_add ht 5 β r

theorem in_block (β : ℕ) {k : ℕ} (hk : k < 128) : (2 ^ 7 * β + k) % 128 = k ∧ (2 ^ 7 * β + k) / 128 = β := by
  omega

noncomputable def rrBlock (β : ℕ) : E :=
  ∑ u ∈ range 5, ∑ j ∈ Ico 1 24,
      D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * lam D B.wb0 (state 12 z (2 ^ 7 * β + (24 * u + j - 1))) +
    ∑ u ∈ range 5, ∑ j ∈ Ico 1 24,
      eqv 12 D.zt (2 ^ 7 * β + (24 * u + j)) * lam D (B.wb1 D) (state 12 z (2 ^ 7 * β + (24 * u + j - 1))) +
    ∑ u ∈ range 5, ∑ j ∈ range 24,
      D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * outT B D z (2 ^ 7 * β + (24 * u + j))

variable [CharP E 2]

theorem eh_bits (r : ℕ → E) (y : ℕ) : eh r (bitsOf y) = eqv 5 (drop 7 r) (y / 2 ^ 7 % 2 ^ 5) := by
  rw [eh, prod_Ico_eq_prod_range, eqv]
  refine prod_congr rfl fun k hk => ?_
  have hk : k < 5 := mem_range.1 hk
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, bitsOf, add_comm k 7, drop]
  simp only [hk, decide_true, Bool.true_and]
  split_ifs
  · linear_combination (CharTwo.two_eq_zero (R := E))
  · rw [add_zero]

theorem rr_bits {b l β t : ℕ} (hb : b < 64) (hl : l < 32) (hβ : β < 32) (ht : t < 128) :
    rr B D (bitsOf (2 ^ 17 * b + (2 ^ 12 * l + (2 ^ 7 * β + t)))) =
      (∑ u ∈ range 5, ∑ j ∈ Ico 1 24, D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * dl t (24 * u + j - 1)) *
        pB D B.wb0 b l +
      (∑ u ∈ range 5, ∑ j ∈ Ico 1 24, eqv 12 D.zt (2 ^ 7 * β + (24 * u + j)) * dl t (24 * u + j - 1)) *
        pB D (B.wb1 D) b l +
      (∑ u ∈ range 5, ∑ j ∈ range 24, D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * dl t (24 * u + j)) *
        ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) := by
  set y := 2 ^ 17 * b + (2 ^ 12 * l + (2 ^ 7 * β + t)) with hy
  have e1 : y / 2 ^ 17 % 64 = b := by omega
  have e2 : y / 2 ^ 12 % 32 = l := by omega
  have e4 : y / 2 ^ 7 % 2 ^ 5 = β := by omega
  have e3 : ∀ u < 2 ^ 7, eqv 7 (bitsOf y : ℕ → E) u = dl t u := fun u hu => by
    rw [eqv_bits_mod 7 y hu, show y % 2 ^ 7 = t by omega]
  have s1 : ∀ q : ℕ → E, ∑ u ∈ range 5, ∑ j ∈ Ico 1 24, eqv 12 q (2 ^ 7 * β + (24 * u + j)) * dl t (24 * u + j - 1) =
      eqv 5 (drop 7 q) β * ∑ u ∈ range 5, ∑ j ∈ Ico 1 24,
        eqv 7 q (24 * u + j) * eqv 7 (bitsOf y : ℕ → E) (24 * u + j - 1) := fun q => by
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun j hj => ?_
    have := mem_range.1 hu
    have := mem_Ico.1 hj
    rw [e3 _ (by omega), step_split _ _ (by omega)]; ring
  have s2 : ∑ u ∈ range 5, ∑ j ∈ range 24, eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * dl t (24 * u + j) =
      eqv 5 (drop 7 D.rt) β * ∑ u ∈ range 5, ∑ j ∈ range 24,
        eqv 7 D.rt (24 * u + j) * eqv 7 (bitsOf y : ℕ → E) (24 * u + j) := by
    simp only [mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun j hj => ?_
    have := mem_range.1 hu
    have := mem_range.1 hj
    rw [e3 _ (by omega), step_split _ _ (by omega)]; ring
  have s3 : ∑ i ∈ range 25, eqv 5 (bitsOf (y / 2 ^ 12) : ℕ → E) i * B.wo i =
      ∑ i ∈ range 25, dl l i * B.wo i := sum_congr rfl fun i hi => by
    rw [eqv_bits_mod 5 _ (by have := mem_range.1 hi; omega), show y / 2 ^ 12 % 2 ^ 5 = l by omega]
  simp only [mul_assoc (D.al 4), ← mul_sum, s1, s2]
  simp only [rr, drop_bits, pulled_bits, cr_bits, eh_bits, e1, e2, e4, s3, add_zero, Nat.mod_eq_of_lt hb]
  ring

theorem rr_sum :
    ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), rr B D (bitsOf (2 ^ 17 * b + j)) * zb z j b =
      ∑ β ∈ range (2 ^ 5), rrBlock B D z β := by
  have sp : ∀ F : ℕ → E, ∑ j ∈ range (2 ^ 17), F j = ∑ l ∈ range (2 ^ 5), ∑ β ∈ range (2 ^ 5),
      ∑ t ∈ range (2 ^ 7), F (2 ^ 12 * l + (2 ^ 7 * β + t)) := fun F =>
    (sum_pow_add 12 5 F).trans (sum_congr rfl fun l _ => sum_pow_add 7 5 fun t => F (2 ^ 12 * l + t))
  have hS : ∀ t (x y : Fin 5) (b : Fin 64),
      (zb z (2 ^ 12 * (x + 5 * y) + t) b : E) = Chi.bit (state 12 z t x y b) := fun t x y b => by
    rw [zb, BoolProof.wb, state, mul_comm]
  have a1 : ∀ wt t, ∑ l ∈ range 32, ∑ b ∈ range 64, pB D wt b l * zb z (2 ^ 12 * l + t) b =
      lam D wt (state 12 z t) := fun wt t => adjoint D wt _ (fun l b => zb z (2 ^ 12 * l + t) b) (hS t)
  have a2 : ∀ t, ∑ l ∈ range 32, ∑ b ∈ range 64, ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) *
      zb z (2 ^ 12 * l + t) b = outT B D z t := fun t => by
    have : ∀ l, ∑ b ∈ range 64, ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) * zb z (2 ^ 12 * l + t) b =
        ∑ i ∈ range 25, dl l i * (B.wo i * ∑ b ∈ range 64, D.lag b * zb z (2 ^ 12 * l + t) b) := fun l => by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [sum_comm, sum_congr rfl fun i hi => sum_dl' (show i < 32 by have := mem_range.1 hi; omega)
      fun l => B.wo i * ∑ b ∈ range 64, D.lag b * zb z (2 ^ 12 * l + t) b, sum25]
    simp only [outT, sum_range, hS]
  have ord : ∀ G : ℕ → ℕ → ℕ → ℕ → E, ∑ b ∈ range (2 ^ 6), ∑ l ∈ range (2 ^ 5), ∑ β ∈ range (2 ^ 5),
      ∑ t ∈ range (2 ^ 7), G b l β t = ∑ β ∈ range (2 ^ 5), ∑ t ∈ range (2 ^ 7), ∑ l ∈ range 32,
        ∑ b ∈ range 64, G b l β t := fun G => by
    rw [show (2 : ℕ) ^ 6 = 64 by norm_num, sum_comm, sum_congr rfl fun l _ => sum_comm, sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_congr rfl fun l _ => sum_comm, sum_comm, show (2 : ℕ) ^ 5 = 32 by norm_num]
  rw [sum_congr rfl fun b _ => sp _, ord]
  refine sum_congr rfl fun β hβ => ?_
  rw [rrBlock, ← pick_step (Ico 1 24) (fun u j => D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)))
      (fun u j => 24 * u + j - 1) (fun u hu j hj => by have := mem_Ico.1 hj; omega)
      (fun t => lam D B.wb0 (state 12 z (2 ^ 7 * β + t))),
    ← pick_step (Ico 1 24) (fun u j => eqv 12 D.zt (2 ^ 7 * β + (24 * u + j))) (fun u j => 24 * u + j - 1)
      (fun u hu j hj => by have := mem_Ico.1 hj; omega) (fun t => lam D (B.wb1 D) (state 12 z (2 ^ 7 * β + t))),
    ← pick_step (range 24) (fun u j => D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j))) (fun u j => 24 * u + j)
      (fun u hu j hj => by have := mem_range.1 hj; omega) (fun t => outT B D z (2 ^ 7 * β + t)),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  rw [← a1, ← a1, ← a2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [rr_bits B D (mem_range.1 hb) (mem_range.1 hl) (mem_range.1 hβ) (mem_range.1 ht)]
  ring

omit [CharP E 2] in
theorem chi_block (β : ℕ) : ∑ t ∈ range (2 ^ 7), chiT B D c sel z (2 ^ 7 * β + t) =
    rrBlock B D z β +
      ∑ u ∈ range 5, unitAt B D c z (eqv 12 D.rt (tAt (5 * β + u))) (eqv 12 D.zt (tAt (5 * β + u))) (5 * β + u) +
      eqv 5 (drop 7 D.rt) β * ∑ u ∈ range 5, ∑ j ∈ range 24, D.al 4 * eqv 7 D.rt (24 * u + j) * rcT B D sel j := by
  rw [← sum_subset (range_subset_range.2 (show 24 * 5 ≤ 2 ^ 7 by norm_num)) fun t h1 h2 => by
      rw [chiT, if_neg (by simp only [mem_range] at h1 h2; omega)],
    sum_mul_range, rrBlock, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  have h1 : ∀ j ∈ range 24, chiT B D c sel z (2 ^ 7 * β + (24 * u + j)) =
      (D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * lam D B.wb0 (prev c z (2 ^ 7 * β + (24 * u + j))) +
        eqv 12 D.zt (2 ^ 7 * β + (24 * u + j)) * lam D (B.wb1 D) (prev c z (2 ^ 7 * β + (24 * u + j)))) +
      D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * outT B D z (2 ^ 7 * β + (24 * u + j)) +
      eqv 5 (drop 7 D.rt) β * (D.al 4 * eqv 7 D.rt (24 * u + j) * rcT B D sel j) := fun j hj => by
    have hj := mem_range.1 hj
    rw [chiT, (in_block β (show 24 * u + j < 128 by omega)).1, if_pos (by omega), show (24 * u + j) % 24 = j by omega,
      step_split D.rt β (show 24 * u + j < 2 ^ 7 by omega)]
    ring
  have h2 : ∀ j ∈ Ico 1 24,
      D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * lam D B.wb0 (prev c z (2 ^ 7 * β + (24 * u + j))) +
        eqv 12 D.zt (2 ^ 7 * β + (24 * u + j)) * lam D (B.wb1 D) (prev c z (2 ^ 7 * β + (24 * u + j))) =
      D.al 4 * eqv 12 D.rt (2 ^ 7 * β + (24 * u + j)) * lam D B.wb0 (state 12 z (2 ^ 7 * β + (24 * u + j - 1))) +
        eqv 12 D.zt (2 ^ 7 * β + (24 * u + j)) * lam D (B.wb1 D) (state 12 z (2 ^ 7 * β + (24 * u + j - 1))) :=
    fun j hj => by
      have hj := mem_Ico.1 hj
      rw [prev, (in_block β (show 24 * u + j < 128 by omega)).1, if_neg (by omega), show 2 ^ 7 * β + (24 * u + j) - 1 = 2 ^ 7 * β + (24 * u + j - 1) by omega]
  have h0 : prev c z (2 ^ 7 * β + (24 * u + 0)) = inp c z (5 * β + u) := by
    rw [prev, (in_block β (show 24 * u + 0 < 128 by omega)).1, (in_block β (show 24 * u + 0 < 128 by omega)).2,
      if_pos (by omega)]
    congr 1; omega
  have ht : tAt (5 * β + u) = 2 ^ 7 * β + (24 * u + 0) := by unfold tAt; omega
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← mul_sum, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (show 0 < 24 by norm_num), zero_add, sum_congr rfl h2, sum_add_distrib, h0, unitAt, ht]
  ring

theorem kr_eq : (if sel then 1 else 0) * kr B D =
    ∑ u ∈ range 5, ∑ j ∈ range 24, D.al 4 * eqv 7 D.rt (24 * u + j) * rcT B D sel j := by
  cases sel
  · simp [rcT]
  · simp only [if_true, one_mul, kr, rcT, sum_range (n := 64), Chi.bit, mul_ite, mul_one, mul_zero]
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem chi_sum : ∑ t ∈ range (2 ^ 12), chiT B D c sel z t =
    ∑ β ∈ range (2 ^ 5), rrBlock B D z β +
      ∑ u ∈ range 160, unitAt B D c z (eqv 12 D.rt (tAt u)) (eqv 12 D.zt (tAt u)) u +
      (if sel then 1 else 0) * kr B D := by
  rw [show (12 : ℕ) = 7 + 5 from rfl, sum_pow_add, sum_congr rfl fun β _ => chi_block B D c sel z β,
    sum_add_distrib, sum_add_distrib, ← sum_mul, sum_eqv_one, one_mul, kr_eq,
    show (160 : ℕ) = 5 * 2 ^ 5 by norm_num, sum_mul_range]

end Step

open Aggregate.Iop.Inner.Any.BoolK.StepA Aggregate.Iop.Inner.Any.BoolK.Step in
theorem bool_step : StepStmt := by
  intro K E _ _ _ _ B D i z hA
  rw [lhs_eq, sum_congr rfl fun t _ => per_step B D _ _ z hA t, sum_add_distrib, chi_sum, rr_sum, rowsT]
  simp only [decide_eq_true_eq]
  ring

end Aggregate.Iop.Inner.Any.BoolK
