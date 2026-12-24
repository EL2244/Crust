import Aggregate.Inner.Proof.BoolHalf.LinA
import Aggregate.Inner.Proof.Verifier.Sum
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)
  (c : CCirc) (sel : Bool) (z : ℕ → W)

theorem reord (a b c : Finset ℕ) (G : ℕ → ℕ → ℕ → E) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ c, G i j k = ∑ k ∈ c, ∑ j ∈ b, ∑ i ∈ a, G i j k := by
  rw [sum_comm, sum_congr rfl fun j _ => sum_comm, sum_comm]

theorem pick_step (J : Finset ℕ) (q : ℕ → ℕ → E) (τ : ℕ → ℕ → ℕ)
    (hτ : ∀ u < 10, ∀ j ∈ J, τ u j < 2 ^ 8) (X : ℕ → E) :
    ∑ t ∈ range (2 ^ 8), (∑ u ∈ range 10, ∑ j ∈ J, q u j * dl t (τ u j)) * X t =
      ∑ u ∈ range 10, ∑ j ∈ J, q u j * X (τ u j) := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_dl' (hτ u (mem_range.1 hu) j hj) X, mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def outT (t : ℕ) : E :=
  ∑ y : Fin 5, ∑ x : Fin 5, B.wo (x + 5 * y) * ∑ s : Fin 64, D.lag s * Chi.bit (state 8 z t x y s)

variable [CharP E 2]

theorem rr_bits {b l t : ℕ} (hb : b < 64) (hl : l < 32) (ht : t < 256) :
    B.rr D (bitsOf (2 ^ 13 * b + (2 ^ 8 * l + t))) =
      (∑ u ∈ range 10, ∑ j ∈ Ico 1 24, D.al 4 * eqv 8 D.rt (24 * u + j) * dl t (24 * u + j - 1)) *
        pB D B.wb0 b l +
      (∑ u ∈ range 10, ∑ j ∈ Ico 1 24, eqv 8 D.zt (24 * u + j) * dl t (24 * u + j - 1)) *
        pB D (B.wb1 D) b l +
      (∑ u ∈ range 10, ∑ j ∈ range 24, D.al 4 * eqv 8 D.rt (24 * u + j) * dl t (24 * u + j)) *
        ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) := by
  set y := 2 ^ 13 * b + (2 ^ 8 * l + t) with hy
  have e1 : y / 2 ^ 13 % 64 = b := by omega
  have e2 : y / 2 ^ 8 % 32 = l := by omega
  have e3 : ∀ u < 2 ^ 8, eqv 8 (bitsOf y : ℕ → E) u = dl t u := fun u hu => by
    rw [eqv_bits_mod 8 y hu, show y % 2 ^ 8 = t by omega]
  have s1 : ∀ q : ℕ → E, ∑ u ∈ range 10, ∑ j ∈ Ico 1 24,
      eqv 8 q (24 * u + j) * eqv 8 (bitsOf y : ℕ → E) (24 * u + j - 1) =
      ∑ u ∈ range 10, ∑ j ∈ Ico 1 24, eqv 8 q (24 * u + j) * dl t (24 * u + j - 1) := fun q =>
    sum_congr rfl fun u hu => sum_congr rfl fun j hj => by
      rw [e3 _ (by have := mem_range.1 hu; have := mem_Ico.1 hj; omega)]
  have s2 : ∑ u ∈ range 10, ∑ j ∈ range 24,
      eqv 8 D.rt (24 * u + j) * eqv 8 (bitsOf y : ℕ → E) (24 * u + j) =
      ∑ u ∈ range 10, ∑ j ∈ range 24, eqv 8 D.rt (24 * u + j) * dl t (24 * u + j) :=
    sum_congr rfl fun u hu => sum_congr rfl fun j hj => by
      rw [e3 _ (by have := mem_range.1 hu; have := mem_range.1 hj; omega)]
  have s3 : ∑ i ∈ range 25, eqv 5 (bitsOf (y / 2 ^ 8) : ℕ → E) i * B.wo i =
      ∑ i ∈ range 25, dl l i * B.wo i := sum_congr rfl fun i hi => by
    rw [eqv_bits_mod 5 _ (by have := mem_range.1 hi; omega), show y / 2 ^ 8 % 2 ^ 5 = l by omega]
  simp only [Bool8.rr, drop_bits, pulled_bits, cr_bits, e1, e2, s1, s2, s3, mul_assoc (D.al 4), ← mul_sum,
    add_zero, Nat.mod_eq_of_lt hb]
  ring

theorem rr_sum :
    ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), B.rr D (bitsOf (2 ^ 13 * b + j)) * wb z j b =
      ∑ u ∈ range 10, ∑ j ∈ Ico 1 24,
        D.al 4 * eqv 8 D.rt (24 * u + j) * lam D B.wb0 (state 8 z (24 * u + j - 1)) +
      ∑ u ∈ range 10, ∑ j ∈ Ico 1 24,
        eqv 8 D.zt (24 * u + j) * lam D (B.wb1 D) (state 8 z (24 * u + j - 1)) +
      ∑ u ∈ range 10, ∑ j ∈ range 24, D.al 4 * eqv 8 D.rt (24 * u + j) * outT B D z (24 * u + j) := by
  have sp : ∀ F : ℕ → E, ∑ j ∈ range (2 ^ 13), F j =
      ∑ l ∈ range (2 ^ 5), ∑ t ∈ range (2 ^ 8), F (2 ^ 8 * l + t) := fun F => sum_pow_add 8 5 F
  have hS : ∀ t (x y : Fin 5) (b : Fin 64),
      (wb z (2 ^ 8 * (x + 5 * y) + t) b : E) = Chi.bit (state 8 z t x y b) := fun t x y b => by
    rw [wb, state, mul_comm]
  have a1 : ∀ wt t, ∑ l ∈ range 32, ∑ b ∈ range 64, pB D wt b l * wb z (2 ^ 8 * l + t) b =
      lam D wt (state 8 z t) := fun wt t => adjoint D wt _ (fun l b => wb z (2 ^ 8 * l + t) b) (hS t)
  have a2 : ∀ t, ∑ l ∈ range 32, ∑ b ∈ range 64, ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) *
      wb z (2 ^ 8 * l + t) b = outT B D z t := fun t => by
    have : ∀ l, ∑ b ∈ range 64, ((∑ i ∈ range 25, dl l i * B.wo i) * D.lag b) * wb z (2 ^ 8 * l + t) b =
        ∑ i ∈ range 25, dl l i * (B.wo i * ∑ b ∈ range 64, D.lag b * wb z (2 ^ 8 * l + t) b) := fun l => by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    rw [sum_comm, sum_congr rfl fun i hi => sum_dl' (show i < 32 by have := mem_range.1 hi; omega)
      fun l => B.wo i * ∑ b ∈ range 64, D.lag b * wb z (2 ^ 8 * l + t) b, sum25]
    simp only [outT, sum_range, hS]
  rw [← pick_step (Ico 1 24) (fun u j => D.al 4 * eqv 8 D.rt (24 * u + j)) (fun u j => 24 * u + j - 1)
      (fun u hu j hj => by have := mem_Ico.1 hj; omega) (fun t => lam D B.wb0 (state 8 z t)),
    ← pick_step (Ico 1 24) (fun u j => eqv 8 D.zt (24 * u + j)) (fun u j => 24 * u + j - 1)
      (fun u hu j hj => by have := mem_Ico.1 hj; omega) (fun t => lam D (B.wb1 D) (state 8 z t)),
    ← pick_step (range 24) (fun u j => D.al 4 * eqv 8 D.rt (24 * u + j)) (fun u j => 24 * u + j)
      (fun u hu j hj => by have := mem_range.1 hj; omega) (outT B D z),
    ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl fun b _ => sp _, reord,
    show (2 : ℕ) ^ 5 = 32 by norm_num, show (2 : ℕ) ^ 6 = 64 by norm_num]
  refine sum_congr rfl fun t ht => ?_
  rw [← a1, ← a1, ← a2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  rw [rr_bits B D (mem_range.1 hb) (mem_range.1 hl) (mem_range.1 ht)]
  ring

omit [CharP E 2] in
theorem bit6 (ρ : ℕ) : (bitsOf ρ : ℕ → E) 6 = if ρ / 64 % 2 = 1 then 1 else 0 := by
  simp only [bitsOf, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem wrow_gen {b e g t : ℕ} (hb : b < 64) (he : e < 8) (hg : g < 16) (ht : t < 64) :
    B.wrow D (bitsOf (128 * (8 * (16 * t + g) + e) + b)) = D.lag b *
      (D.al 4 * (dl e 2 + B.g 1 * dl e 5) * B.zk (16 + g) * eqv 8 D.rt t +
        (D.al 0 * dl e 0 + D.al 1 * dl e 1 + B.g 1 * D.al 2 * dl e 3 + D.al 3 * dl e 4) *
          eqv 5 D.zy (16 + g) * eqv 8 D.zt t) := by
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
  simp only [Bool8.wrow, drop_bits, cr_bits, bit6, if_neg (show ¬ ρ / 64 % 2 = 1 by omega)]
  rw [e1 0 (by norm_num), e1 1 (by norm_num), e1 2 (by norm_num), e1 3 (by norm_num),
    e1 4 (by norm_num), e1 5 (by norm_num), e2 fun y => B.zk (16 + y), e2 fun y => eqv 5 D.zy (16 + y),
    e3 (eqv 8 D.rt), e3 (eqv 8 D.zt), show (ρ % 64 + 0) % 64 = b by omega]
  ring

theorem wrow_unit {b l u : ℕ} (hb : b < 64) (hl : l < 32) (hu : u < 256) :
    B.wrow D (bitsOf (128 * (32 * u + l) + 64 + b)) =
      (∑ k ∈ range 10, dl u k * (D.al 4 * eqv 8 D.rt (24 * k))) * pB D B.wb0 b l +
        (∑ k ∈ range 10, dl u k * eqv 8 D.zt (24 * k)) * pB D (B.wb1 D) b l := by
  set ρ := 128 * (32 * u + l) + 64 + b with hρ
  have e1 : ∀ F : ℕ → E, ∑ k ∈ range 10, eqv 8 (bitsOf (ρ / 2 ^ 7 / 2 ^ 5) : ℕ → E) k * F k =
      ∑ k ∈ range 10, dl u k * F k := fun F => sum_congr rfl fun k hk => by
    rw [eqv_bits_mod 8 _ (by have := mem_range.1 hk; omega), show ρ / 2 ^ 7 / 2 ^ 5 % 2 ^ 8 = u by omega]
  simp only [Bool8.wrow, drop_bits, pulled_bits, bit6, if_pos (show ρ / 64 % 2 = 1 by omega)]
  rw [e1 fun k => eqv 8 D.rt (24 * k), e1 fun k => eqv 8 D.zt (24 * k), show ρ % 64 = b by omega,
    show ρ / 2 ^ 7 % 32 = l by omega, CharTwo.add_self_eq_zero, zero_mul]
  simp only [mul_left_comm _ (D.al 4), ← mul_sum]
  ring

omit [CharP E 2] in
theorem split20 (F : ℕ → E) : ∑ ρ ∈ range (2 ^ 20), F ρ =
    ∑ t ∈ range 64, ∑ g ∈ range 16, ∑ e ∈ range 8, ∑ b ∈ range 64, F (128 * (8 * (16 * t + g) + e) + b) +
      ∑ u ∈ range 256, ∑ l ∈ range 32, ∑ b ∈ range 64, F (128 * (32 * u + l) + 64 + b) := by
  have h1 : ∑ ρ ∈ range (2 ^ 20), F ρ = ∑ i ∈ range (2 ^ 13), ∑ r ∈ range (2 ^ 7), F (2 ^ 7 * i + r) :=
    sum_pow_add 7 13 F
  have h2 : ∀ i, ∑ r ∈ range (2 ^ 7), F (2 ^ 7 * i + r) =
      ∑ b ∈ range 64, F (128 * i + b) + ∑ b ∈ range 64, F (128 * i + 64 + b) := fun i => by
    rw [show (2 : ℕ) ^ 7 = 64 + 64 by norm_num, sum_range_add]
    simp only [add_assoc]
  have h3 : ∀ G : ℕ → E, ∑ i ∈ range (2 ^ 13), G i =
      ∑ t ∈ range 64, ∑ g ∈ range 16, ∑ e ∈ range 8, G (8 * (16 * t + g) + e) := fun G => by
    rw [show (2 : ℕ) ^ 13 = 8 * (16 * 64) by norm_num, sum_mul_range, sum_mul_range]
  have h4 : ∀ G : ℕ → E, ∑ i ∈ range (2 ^ 13), G i =
      ∑ u ∈ range 256, ∑ l ∈ range 32, G (32 * u + l) := fun G => by
    rw [show (2 : ℕ) ^ 13 = 32 * 256 by norm_num, sum_mul_range]
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_add_distrib, h3, h4]

theorem wrow_sum : ∑ ρ ∈ range (2 ^ 20), B.wrow D (bitsOf ρ) * rowv c z ρ =
    ∑ t ∈ range 64, genT B D c z t + ∑ u ∈ range 10,
      (D.al 4 * eqv 8 D.rt (24 * u) * lam D B.wb0 (prev c z (24 * u)) +
        eqv 8 D.zt (24 * u) * lam D (B.wb1 D) (prev c z (24 * u))) := by
  rw [split20]
  refine congrArg₂ (· + ·) (sum_congr rfl fun t ht => ?_) ?_
  · have ht := mem_range.1 ht
    rw [genT, if_pos ht, sum_range]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_comm, sum_range]
    refine sum_congr rfl fun b _ => ?_
    have : ∀ e ∈ range 8, B.wrow D (bitsOf (128 * (8 * (16 * t + g) + e) + b)) *
        rowv c z (128 * (8 * (16 * t + g) + e) + b) = D.lag b *
        (D.al 4 * (dl e 2 + B.g 1 * dl e 5) * B.zk (16 + g) * eqv 8 D.rt t +
          (D.al 0 * dl e 0 + D.al 1 * dl e 1 + B.g 1 * D.al 2 * dl e 3 + D.al 3 * dl e 4) *
            eqv 5 D.zy (16 + g) * eqv 8 D.zt t) * Chi.bit (rowB c z 0 (8 * (16 * t + g) + e) b) := by
      intro e he
      have hb := b.2
      rw [wrow_gen B D hb (mem_range.1 he) g.2 ht, rowv,
        show (128 * (8 * (16 * t + g) + e) + b) / 64 % 2 = 0 by omega,
        show (128 * (8 * (16 * t + g) + e) + b) / 128 = 8 * (16 * t + g) + e by omega,
        show (128 * (8 * (16 * t + g) + e) + b) % 64 = b by omega]
    rw [sum_congr rfl this]
    simp only [sum_range_succ, range_zero, sum_empty, dl]
    norm_num
    ring
  · have a1 : ∀ wt u, ∑ l ∈ range 32, ∑ b ∈ range 64,
        pB D wt b l * Chi.bit (rowB c z 1 (32 * u + l) b) = lam D wt (prev c z (24 * u)) := fun wt u =>
      adjoint D wt _ (fun l b => Chi.bit (rowB c z 1 (32 * u + l) b)) fun x y b => by
        rw [prev, if_pos (by omega), show 24 * u / 24 = u by omega]
    have a2 : ∀ u ∈ range 256, ∑ l ∈ range 32, ∑ b ∈ range 64,
        B.wrow D (bitsOf (128 * (32 * u + l) + 64 + b)) * rowv c z (128 * (32 * u + l) + 64 + b) =
        ∑ k ∈ range 10, dl u k * (D.al 4 * eqv 8 D.rt (24 * k) * lam D B.wb0 (prev c z (24 * u)) +
          eqv 8 D.zt (24 * k) * lam D (B.wb1 D) (prev c z (24 * u))) := by
      intro u hu
      have : ∑ k ∈ range 10, dl u k * (D.al 4 * eqv 8 D.rt (24 * k) * lam D B.wb0 (prev c z (24 * u)) +
          eqv 8 D.zt (24 * k) * lam D (B.wb1 D) (prev c z (24 * u))) =
          (∑ k ∈ range 10, dl u k * (D.al 4 * eqv 8 D.rt (24 * k))) * lam D B.wb0 (prev c z (24 * u)) +
          (∑ k ∈ range 10, dl u k * eqv 8 D.zt (24 * k)) * lam D (B.wb1 D) (prev c z (24 * u)) := by
        rw [sum_mul, sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, ← a1, ← a1, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [wrow_unit B D hb (mem_range.1 hl) (mem_range.1 hu), rowv,
        show (128 * (32 * u + l) + 64 + b) / 64 % 2 = 1 by omega,
        show (128 * (32 * u + l) + 64 + b) / 128 = 32 * u + l by omega,
        show (128 * (32 * u + l) + 64 + b) % 64 = b by omega]
      ring
    rw [sum_congr rfl a2, sum_comm]
    exact sum_congr rfl fun k hk => sum_dl' (show k < 256 by have := mem_range.1 hk; omega) fun u =>
      D.al 4 * eqv 8 D.rt (24 * k) * lam D B.wb0 (prev c z (24 * u)) +
        eqv 8 D.zt (24 * k) * lam D (B.wb1 D) (prev c z (24 * u))

omit [CharP E 2] in
theorem cut (m : ℕ) (hm : m ≤ 2 ^ 8) (F : ℕ → E) (h : ∀ t, m ≤ t → F t = 0) :
    ∑ t ∈ range (2 ^ 8), F t = ∑ t ∈ range m, F t :=
  (sum_subset (range_subset_range.2 hm) fun t _ ht => h t (by simpa using ht)).symm

omit [CharP E 2] in
theorem chi_sum : ∑ t ∈ range (2 ^ 8), chiT B D c sel z t =
    (∑ u ∈ range 10, ∑ j ∈ Ico 1 24,
        D.al 4 * eqv 8 D.rt (24 * u + j) * lam D B.wb0 (state 8 z (24 * u + j - 1)) +
      ∑ u ∈ range 10, ∑ j ∈ Ico 1 24,
        eqv 8 D.zt (24 * u + j) * lam D (B.wb1 D) (state 8 z (24 * u + j - 1)) +
      ∑ u ∈ range 10, ∑ j ∈ range 24, D.al 4 * eqv 8 D.rt (24 * u + j) * outT B D z (24 * u + j)) +
    ∑ u ∈ range 10, (D.al 4 * eqv 8 D.rt (24 * u) * lam D B.wb0 (prev c z (24 * u)) +
        eqv 8 D.zt (24 * u) * lam D (B.wb1 D) (prev c z (24 * u))) +
    (if sel then 1 else 0) * B.kr D := by
  have hk : (if sel then 1 else 0) * B.kr D = ∑ u ∈ range 10, ∑ j ∈ range 24,
      D.al 4 * eqv 8 D.rt (24 * u + j) * (if sel then B.wo 0 *
        ∑ s : Fin 64, D.lag s * Chi.bit ((RC.getD j 0).getLsbD s) else 0) := by
    cases sel
    · simp
    · simp only [if_true, one_mul, Bool8.kr, sum_range (n := 64), Chi.bit, mul_ite, mul_one, mul_zero]
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  rw [cut 240 (by norm_num) (chiT B D c sel z) fun t ht => if_neg (by omega), show (240 : ℕ) = 24 * 10 from rfl,
    sum_mul_range, hk, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.1 hu
  have h1 : ∀ j ∈ range 24, chiT B D c sel z (24 * u + j) =
      (D.al 4 * eqv 8 D.rt (24 * u + j) * lam D B.wb0 (prev c z (24 * u + j)) +
        eqv 8 D.zt (24 * u + j) * lam D (B.wb1 D) (prev c z (24 * u + j))) +
      D.al 4 * eqv 8 D.rt (24 * u + j) * outT B D z (24 * u + j) +
      D.al 4 * eqv 8 D.rt (24 * u + j) * (if sel then B.wo 0 *
        ∑ s : Fin 64, D.lag s * Chi.bit ((RC.getD j 0).getLsbD s) else 0) := fun j hj => by
    have hj := mem_range.1 hj
    rw [chiT, if_pos (by omega), show (24 * u + j) % 24 = j by omega, outT]
    ring
  have h2 : ∀ j ∈ Ico 1 24, D.al 4 * eqv 8 D.rt (24 * u + j) * lam D B.wb0 (prev c z (24 * u + j)) +
        eqv 8 D.zt (24 * u + j) * lam D (B.wb1 D) (prev c z (24 * u + j)) =
      D.al 4 * eqv 8 D.rt (24 * u + j) * lam D B.wb0 (state 8 z (24 * u + j - 1)) +
        eqv 8 D.zt (24 * u + j) * lam D (B.wb1 D) (state 8 z (24 * u + j - 1)) := fun j hj => by
    have hj := mem_Ico.1 hj
    rw [prev, if_neg (by omega)]
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (show 0 < 24 by norm_num), zero_add, sum_congr rfl h2, sum_add_distrib,
    add_zero]
  ring

theorem bool_lin : LinStmt := by
  intro K E _ _ _ _ B D i z hA
  simp only [facAt]
  rw [lhs_eq, sum_congr rfl fun t _ => per_step B D _ _ z hA t, sum_add_distrib, chi_sum,
    cut 64 (by norm_num) (genT B D (B.inSlot i) z) fun t ht => if_neg (by omega), rr_sum, wrow_sum]
  simp only [decide_eq_true_eq]
  ring

end Aggregate.Iop.Inner.BoolProof
