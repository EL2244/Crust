import Graupel.Proof.GLawGVCLem

open Finset

namespace Mldsa.LawG.VC
open Mldsa.LawG.Ad (StepC NormC zOf xiSq)
open Mldsa.LawG.VC.G (tt' Wc' th' del')

variable {P : Type} [Fintype P] {n H a2 : ℕ} {b : Bd} {x : Dat P} {c : StepC}

namespace F

lemma rle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
lemma rlt {a b : ℚ} (h : a < b) : (a : ℝ) < b := by exact_mod_cast h

lemma signs (h : OK n H a2 b x) (hc : StepLe b c) (nc : NormC P) (hNA : nc.NA = x.NA) :
    0 ≤ c.β ∧ 0 ≤ c.gam ∧ 0 ≤ c.μ1 ∧ 0 ≤ c.m1c ∧ 0 ≤ c.m2c ∧ 0 ≤ c.m1r ∧ 0 ≤ c.m2r ∧
      0 ≤ c.m1t ∧ 0 ≤ c.m2t ∧ 0 ≤ (x.mc : ℝ) ∧ 0 < nc.NA ∧ 0 < (x.sW : ℝ) ∧ 0 < (x.μχ : ℝ) ∧
      0 < (x.α1 : ℝ) ∧ 0 < (x.α2 : ℝ) ∧ 0 < (x.α3 : ℝ) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := h.signs
  refine ⟨hc.β0, hc.gam0, hc.μ0, hc.m1c0, hc.m2c0, hc.m1r0, hc.m2r0, hc.m1t0, hc.m2t0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals first | exact_mod_cast s1 | (rw [hNA]; exact_mod_cast s2) | exact_mod_cast s3 |
    exact_mod_cast s4 | exact_mod_cast s5 | exact_mod_cast s6 | exact_mod_cast s7

lemma hη1 (h : OK n H a2 b x) {η1 : ℝ} (hη : 0 ≤ η1 ∧ η1 ≤ x.η1) :
    0 ≤ η1 ∧ (1 + η1) ^ n ≤ 1 + (x.η : ℝ) ∧ (x.η : ℝ) + n * (x.mc : ℝ) ≤ 1 / 2 := by
  obtain ⟨-, h2, h3⟩ := h.hη1
  have h2' : (1 + (x.η1 : ℝ)) ^ n ≤ 1 + (x.η : ℝ) := by have := rle h2; push_cast at this; exact this
  have h3' : (x.η : ℝ) + n * (x.mc : ℝ) ≤ 1 / 2 := by have := rle h3; push_cast at this; exact this
  exact ⟨hη.1, (pow_le_pow_left₀ (by linarith [hη.1]) (by linarith [hη.2]) n).trans h2', h3'⟩

lemma μ_nonneg (h : OK n H a2 b x) : (0 : ℝ) ≤ x.μ := by
  have h1 := h.hμ.1
  have h2 := one_le_pow₀ (n := n) (by linarith [h.bs.2.2.2.1] : (1 : ℚ) ≤ 1 + b.μ1)
  exact_mod_cast (by linarith : (0 : ℚ) ≤ x.μ)

lemma hμ (h : OK n H a2 b x) (hc : StepLe b c) {m0 v0 : ℝ} (hm0 : 0 ≤ m0 ∧ m0 ≤ x.m0)
    (hv0 : 0 ≤ v0 ∧ v0 ≤ x.v0) :
    (1 + c.μ1) ^ n ≤ 1 + (x.μ : ℝ) ∧ (x.μ : ℝ) ≤ 1 / 4 ∧ 0 ≤ m0 ∧ 0 ≤ v0 ∧
      n * (2 * (x.μ : ℝ) * (1 + x.μ) * m0 + (1 + (x.μ : ℝ)) ^ 2 * v0) ≤ (x.μχ : ℝ) ^ 2 := by
  obtain ⟨h1, h2, -, -, h5⟩ := h.hμ
  have hm := μ_nonneg h
  have h1' : (1 + (b.μ1 : ℝ)) ^ n ≤ 1 + (x.μ : ℝ) := by have := rle h1; push_cast at this; exact this
  have h2' : (x.μ : ℝ) ≤ 1 / 4 := by have := rle h2; push_cast at this; exact this
  refine ⟨(pow_le_pow_left₀ (by linarith [hc.μ0]) (by linarith [hc.μ1]) n).trans h1',
    h2', hm0.1, hv0.1, ?_⟩
  have h5' : (n : ℝ) * (2 * (x.μ : ℝ) * (1 + x.μ) * x.m0 + (1 + (x.μ : ℝ)) ^ 2 * x.v0) ≤ (x.μχ : ℝ) ^ 2 := by
    exact_mod_cast h5
  refine le_trans ?_ h5'
  gcongr
  · exact hm0.2
  · exact hv0.2

lemma hω (h : OK n H a2 b x) (hc : StepLe b c) : c.ω1 ^ n ≤ (x.ω : ℝ) :=
  (pow_le_pow_left₀ (by linarith [hc.ω0]) hc.ω1 n).trans (by exact_mod_cast h.hω.1)

lemma heb (h : OK n H a2 b x) (hc : StepLe b c) : Real.exp (n * c.β) ≤ (x.eb : ℝ) := by
  obtain ⟨h1, h2⟩ := h.heb
  have h1' : (n : ℝ) * (b.β : ℝ) ≤ 1 := by exact_mod_cast h1
  have h2' : 1 + n * (b.β : ℝ) + (n * (b.β : ℝ)) ^ 2 / 2 + (n * (b.β : ℝ)) ^ 3 / 6 +
      (n * (b.β : ℝ)) ^ 4 * (5 / 96) ≤ x.eb := by have := rle h2; push_cast at this; exact this
  have hb0 : (0 : ℝ) ≤ b.β := by exact_mod_cast h.bs.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc Real.exp (n * c.β) ≤ Real.exp (n * b.β) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hc.β1 hn)
    _ ≤ 1 + n * (b.β : ℝ) + (n * (b.β : ℝ)) ^ 2 / 2 + (n * (b.β : ℝ)) ^ 3 / 6 +
          |n * (b.β : ℝ)| ^ 4 * (5 / 96) :=
        G.exp_le (by rw [abs_of_nonneg (by positivity)]; exact h1')
    _ ≤ _ := by rw [abs_of_nonneg (by positivity)]; exact h2'

lemma tc_lt (h : OK n H a2 b x) : (x.μ : ℝ) + ∑ π, (x.tc π : ℝ) < 1 := by exact_mod_cast h.tc_lt

lemma hmc (h : OK n H a2 b x) (hc : StepLe b c) :
    c.m1c * (1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ)) ≤
      (x.mc : ℝ) * (1 - x.η) * (1 - x.μ - ∑ π, (x.tc π : ℝ)) := by
  have h1 : (b.m1c : ℝ) * (1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ)) ≤
      (x.mc : ℝ) * (1 - x.η) * (1 - x.μ - ∑ π, (x.tc π : ℝ)) := by exact_mod_cast h.hmc
  have hη : (0 : ℝ) ≤ x.η := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.2
  have ht : (0 : ℝ) ≤ ∑ π, (x.tc π : ℝ) := sum_nonneg fun π _ => by exact_mod_cast (h.tc_pos π).le
  have hl := tc_lt h
  have hf : 0 ≤ (1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ)) := by
    have := μ_nonneg h; nlinarith
  calc c.m1c * (1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ))
      = c.m1c * ((1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ))) := by ring
    _ ≤ (b.m1c : ℝ) * ((1 + (x.η : ℝ)) * (1 - x.μ + ∑ π, (x.tc π : ℝ))) :=
        mul_le_mul_of_nonneg_right hc.m1c1 hf
    _ = _ := by ring
    _ ≤ _ := h1

lemma t_pos (h : OK n H a2 b x) (i : ℕ) (π : P) : (0 : ℝ) < (tt' x i π : ℚ) := by
  have := h.t_pos (min i x.ns) (mem_range.2 (by omega)) π
  unfold tt'; exact_mod_cast this

lemma t_mono (h : OK n H a2 b x) (π : P) : Monotone fun i => ((tt' x i π : ℚ) : ℝ) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold tt'
  by_cases hi : i < x.ns
  · rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ x.ns)]
    exact_mod_cast h.t_mono i (mem_range.2 hi) π
  · rw [min_eq_right (by omega : x.ns ≤ i), min_eq_right (by omega : x.ns ≤ i + 1)]

lemma W_mono (h : OK n H a2 b x) : Monotone fun i => ((Wc' x i : ℚ) : ℝ) := by
  refine monotone_nat_of_le_succ fun i => ?_
  unfold Wc'
  by_cases hi : i < x.ns
  · rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ x.ns)]
    exact_mod_cast h.W_mono i (mem_range.2 hi)
  · rw [min_eq_right (by omega : x.ns ≤ i), min_eq_right (by omega : x.ns ≤ i + 1)]

lemma W_one (h : OK n H a2 b x) : (1 : ℝ) ≤ ((Wc' x 0 : ℚ) : ℝ) := by
  unfold Wc'; rw [Nat.zero_min]; exact_mod_cast h.W_one

lemma tau_lt (h : OK n H a2 b x) : ∑ π, ((tt' x x.ns π : ℚ) : ℝ) < 1 / 2 := by
  rw [G.tau_cast x x.ns le_rfl]; have := rlt h.tau_lt; push_cast at this; exact this

lemma hdel (h : OK n H a2 b x) (nc : NormC P) (hq : ∀ π, nc.q π = x.qv π)
    (hN : ∀ π, nc.N π = x.Nq π) : ∀ i ≤ x.ns,
    ((x.eb : ℚ) : ℝ) ^ (th' x i * (th' x i + 1) / 2) / ((Wc' x i : ℚ) : ℝ) ^ th' x i +
      ∑ π, (((Wc' x i : ℚ) : ℝ) * ((x.ω : ℚ) : ℝ) ^ (2 * nc.q π) + 1) *
        (nc.N π / ((tt' x i π : ℚ) : ℝ)) ^ (2 * nc.q π) ≤ ((del' x i : ℚ) : ℝ) := by
  intro i hi
  have := h.hdel i (mem_range.2 (by omega))
  simp only [th', Wc', tt', del', min_eq_left hi, hq, hN]
  exact_mod_cast this

lemma hsW (h : OK n H a2 b x) : ((Wc' x 0 : ℚ) : ℝ) ≤ ((x.sW : ℚ) : ℝ) ^ 2 := by
  unfold Wc'; rw [Nat.zero_min]; exact_mod_cast h.hsW

lemma hξ (h : OK n H a2 b x) (hc : StepLe b c) {gb : ℝ} (hgb : 0 ≤ gb ∧ gb ≤ x.gb) (nc : NormC P)
    (hK : nc.K1 = x.K1) (hn1 : ∀ k ∈ x.K1, nc.n1 k = x.n1 k) : ∀ k ∈ nc.K1,
    Real.cosh √(c.β * k) ≤ ((x.ch k : ℚ) : ℝ) ∧ 0 < ((x.la k : ℚ) : ℝ) ∧ c.ω1 ^ 2 ≤ ((x.lam2 k : ℚ) : ℝ) ∧
      gb * (2 * ((x.ch k : ℚ) : ℝ) ^ 2 - 1) + (1 - gb) * c.ω1 ^ 2 ≤ ((x.lam2 k : ℚ) : ℝ) ∧
      0 < ((x.ξ k : ℚ) : ℝ) ∧
      xiSq n H k c.β gb c.gam c.ψ1 (x.ch k) (x.la k) (x.lam2 k) (nc.n1 k) ≤ ((x.ξ k : ℚ) : ℝ) ^ 2 := by
  intro k hk
  rw [hK] at hk
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := h.hξ k hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : (0 : ℝ) ≤ b.β := by exact_mod_cast h.bs.1
  have x1' : (b.β : ℝ) * k ≤ 1 := by exact_mod_cast x1
  have x2' : 1 + (b.β : ℝ) * k / 2 + ((b.β : ℝ) * k) ^ 2 * (5 / 96) ≤ x.ch k := by
    have := rle x2; push_cast at this; exact this
  have x4' : (b.ω1 : ℝ) ^ 2 ≤ x.lam2 k := by exact_mod_cast x4
  have x5' : (b.ω1 : ℝ) ^ 2 ≤ 2 * (x.ch k : ℝ) ^ 2 - 1 := by exact_mod_cast x5
  have x6' : (x.gb : ℝ) * (2 * (x.ch k : ℝ) ^ 2 - 1) + (1 - x.gb) * (b.ω1 : ℝ) ^ 2 ≤ x.lam2 k := by
    exact_mod_cast x6
  have hω2 : c.ω1 ^ 2 ≤ (b.ω1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hc.ω0]) hc.ω1 2
  have hgb1 : (x.gb : ℝ) ≤ 1 := by exact_mod_cast h.gb1.le
  refine ⟨?_, by exact_mod_cast x3, hω2.trans x4', ?_, by exact_mod_cast x7, ?_⟩
  · have hs : √(c.β * k) ≤ √((b.β : ℝ) * k) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc.β1 hk0)
    have hsq : √((b.β : ℝ) * k) ^ 2 = b.β * k := Real.sq_sqrt (by positivity)
    have hs1 : |√((b.β : ℝ) * k)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr x1'
    calc Real.cosh √(c.β * k) ≤ Real.cosh √((b.β : ℝ) * k) :=
          Real.cosh_le_cosh.2 (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]; exact hs)
      _ ≤ 1 + √((b.β : ℝ) * k) ^ 2 / 2 + √((b.β : ℝ) * k) ^ 4 * (5 / 96) := G.cosh_le hs1
      _ = 1 + (b.β : ℝ) * k / 2 + ((b.β : ℝ) * k) ^ 2 * (5 / 96) := by
          rw [show √((b.β : ℝ) * k) ^ 4 = (√((b.β : ℝ) * k) ^ 2) ^ 2 by ring, hsq]
      _ ≤ _ := x2'
  · have hf : 0 ≤ 2 * (x.ch k : ℝ) ^ 2 - 1 - c.ω1 ^ 2 := by linarith
    calc gb * (2 * (x.ch k : ℝ) ^ 2 - 1) + (1 - gb) * c.ω1 ^ 2
        = c.ω1 ^ 2 + gb * (2 * (x.ch k : ℝ) ^ 2 - 1 - c.ω1 ^ 2) := by ring
      _ ≤ c.ω1 ^ 2 + (x.gb : ℝ) * (2 * (x.ch k : ℝ) ^ 2 - 1 - c.ω1 ^ 2) := by
          have := mul_le_mul_of_nonneg_right hgb.2 hf
          linarith
      _ = (x.gb : ℝ) * (2 * (x.ch k : ℝ) ^ 2 - 1) + (1 - x.gb) * c.ω1 ^ 2 := by ring
      _ ≤ (x.gb : ℝ) * (2 * (x.ch k : ℝ) ^ 2 - 1) + (1 - x.gb) * (b.ω1 : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hω2 (by linarith : (0 : ℝ) ≤ 1 - (x.gb : ℝ))
          linarith
      _ ≤ _ := x6'
  · have x9' := (Rat.cast_le (K := ℝ)).2 x9
    rw [← G.xq_cast] at x9'
    push_cast at x9'
    rw [hn1 k hk]
    refine le_trans (G.xi_mono n H k hc.β0 hc.β1 hgb.1 hgb.2 hc.gam0 hc.gam1 hc.ψ0 hc.ψ1
      (by exact_mod_cast x3) (by linarith [x4', sq_nonneg (b.ω1 : ℝ)]) le_rfl (sq_nonneg _)) x9'

lemma hχ (h : OK n H a2 b x) (nc : NormC P) (hK : nc.K1 = x.K1) (hNA : nc.NA = x.NA) :
    ((x.μχ : ℚ) : ℝ) + ∑ k ∈ nc.K1, ((x.ξ k : ℚ) : ℝ) + (((x.ω : ℚ) : ℝ) * ((x.sW : ℚ) : ℝ) + 1) * nc.NA ≤
      ((x.χ : ℚ) : ℝ) := by
  rw [hK, hNA]; exact_mod_cast h.hχ

lemma hα1 (h : OK n H a2 b x) :
    ((x.χ : ℚ) : ℝ) ^ 2 ≤ ((x.α1 : ℚ) : ℝ) ^ 2 * (1 - ∑ π, ((tt' x 0 π : ℚ) : ℝ)) := by
  rw [G.tau_cast x 0 (Nat.zero_le _)]; exact_mod_cast h.hα1

lemma hL (h : OK n H a2 b x) :
    0 < ((x.Lo : ℚ) : ℝ) ∧ Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ)) ≤ 1 ∧
      ((x.Lo : ℚ) : ℝ) ≤ (1 - ∑ π, ((tt' x 0 π : ℚ) : ℝ)) *
        (1 - Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ))) ^ (a2 + 2) := by
  rw [G.tau_cast x 0 (Nat.zero_le _), show (x.η : ℝ) + n * (x.mc : ℝ) = ((x.η + n * x.mc : ℚ) : ℝ) by
    push_cast; ring, G.dsh_cast]
  obtain ⟨h1, h2, h3⟩ := h.hL
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by have := rle h3; push_cast at this; exact this⟩

end F

end Mldsa.LawG.VC
