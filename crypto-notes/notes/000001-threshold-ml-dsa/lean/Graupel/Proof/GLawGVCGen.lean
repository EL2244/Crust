import Graupel.Proof.GLawGVCF1
import Graupel.Proof.Rejection.LSpec

open Finset

namespace Mldsa.LawG.VC
open Mldsa.LawG.Ad (StepC NormC zOf xiSq)
open Mldsa.LawG.VC.G (tt' Wc' th' del')

variable {P : Type} [Fintype P] {n H a2 : ℕ} {b : Bd} {x : Dat P} {c : StepC}

namespace F

lemma mix_cast (x : Dat P) (n : ℕ) : (x.η : ℝ) + n * (x.mc : ℝ) = ((x.η + n * x.mc : ℚ) : ℝ) := by
  push_cast; ring

lemma D_cast (x : Dat P) (n i : ℕ) (hi : i ≤ x.ns) :
    Dsh (∑ π, ((tt' x i π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ)) =
      ((Dq (x.tau i) x.μ (x.η + n * x.mc) : ℚ) : ℝ) := by
  rw [G.tau_cast x i hi, mix_cast, G.dsh_cast]

lemma D0_cast (x : Dat P) : Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) 0 =
    ((Dq (x.tau 0) x.μ 0 : ℚ) : ℝ) := by
  rw [G.tau_cast x 0 (Nat.zero_le _), show (0 : ℝ) = ((0 : ℚ) : ℝ) by simp, G.dsh_cast]

lemma Dnn (h : OK n H a2 b x) : (0 : ℝ) ≤ 1 + ((Dq (x.tau 0) x.μ (x.η + n * x.mc) : ℚ) : ℝ) ∧
    (0 : ℝ) ≤ 1 + ((Dq (x.tau 0) x.μ 0 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := h.hD
  exact ⟨by have := rle h1; push_cast at this; exact this, by have := rle h2; push_cast at this; exact this⟩

lemma hsr (h : OK n H a2 b x) (hc : StepLe b c) :
    0 ≤ ((x.sr : ℚ) : ℝ) ∧ ((a2 : ℝ) + 2) * ((a2 : ℝ) + 1) / 2 *
      (1 + Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ))) ^ a2 *
      ((((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 * (1 + Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) 0)) *
      (((1 + (x.η : ℝ)) ^ 2 * c.m1r + 4 * x.η * c.m1c) * (1 + x.μ + ∑ π, (x.tc π : ℝ))) ≤
      (x.sr : ℝ) * x.Lo := by
  obtain ⟨h1, h2⟩ := h.hsr
  refine ⟨by exact_mod_cast h1, ?_⟩
  rw [D_cast x n 0 (Nat.zero_le _), D0_cast]
  have h2' := rle h2
  push_cast at h2'
  refine le_trans ?_ h2'
  obtain ⟨d1, d2⟩ := Dnn h
  have hη : (0 : ℝ) ≤ x.η := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.2
  have hα : (0 : ℝ) < x.α2 := by exact_mod_cast h.signs.2.2.2.2.2.1
  have hα1 : (0 : ℝ) < x.α1 := by exact_mod_cast h.signs.2.2.2.2.1
  have hα3 : (0 : ℝ) < x.α3 := by exact_mod_cast h.signs.2.2.2.2.2.2.1
  have hμ := μ_nonneg h
  have ht : (0 : ℝ) ≤ ∑ π, (x.tc π : ℝ) := sum_nonneg fun π _ => by exact_mod_cast (h.tc_pos π).le
  have hK : (0 : ℝ) ≤ ((a2 : ℝ) + 2) * ((a2 : ℝ) + 1) / 2 *
      (1 + ((Dq (x.tau 0) x.μ (x.η + n * x.mc) : ℚ) : ℝ)) ^ a2 *
      ((((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 * (1 + ((Dq (x.tau 0) x.μ 0 : ℚ) : ℝ))) := by
    have : (0 : ℝ) ≤ (((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 := by positivity
    positivity
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hc.m1r1 (by positivity))
    (mul_le_mul_of_nonneg_left hc.m1c1 (by positivity))) (by positivity)) hK

lemma hα3 (h : OK n H a2 b x) :
    ((n : ℝ) * (x.mc : ℝ) * (1 + (x.η : ℝ)) * (1 + (x.μ : ℝ) + ∑ π, ((tt' x 0 π : ℚ) : ℝ))) ^ 2 ≤
      ((x.α3 : ℚ) : ℝ) ^ 2 * (1 - ∑ π, ((tt' x 0 π : ℚ) : ℝ)) := by
  rw [G.tau_cast x 0 (Nat.zero_le _)]
  have := rle h.hα3; push_cast at this; exact this

lemma hσ (h : OK n H a2 b x) : (1 + (x.mc : ℝ)) ^ (a2 + 2) * (1 + (x.sr : ℝ)) ≤ (x.sig : ℝ) := by
  have := rle h.hσ; push_cast at this; exact this

lemma shells_cast (x : Dat P) (n a2 : ℕ) :
    ∑ i ∈ range x.ns, ((del' x i : ℚ) : ℝ) * (1 + ∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) *
        Dsh (∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ)) ^ 2 *
        (1 + Dsh (∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ))) ^ a2 =
      ∑ i ∈ range x.ns, ((x.del i : ℚ) : ℝ) * (1 + ((x.tau (i + 1) : ℚ) : ℝ)) *
        ((Dq (x.tau (i + 1)) x.μ (x.η + n * x.mc) : ℚ) : ℝ) ^ 2 *
        (1 + ((Dq (x.tau (i + 1)) x.μ (x.η + n * x.mc) : ℚ) : ℝ)) ^ a2 := by
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [D_cast x n (i + 1) (by omega), G.tau_cast x (i + 1) (by omega)]
  unfold del'; rw [min_eq_left hi'.le]

lemma hs0 (h : OK n H a2 b x) (hc : StepLe b c) (nc : NormC P) (hq : ∀ π, nc.q π = x.qv π)
    (hN : ∀ π, nc.N π = x.Nq π) :
    1 + ((del' x 0 : ℚ) : ℝ) + ((a2 : ℝ) + 2) * ((n : ℝ) * (((1 + (x.η : ℝ)) * c.m2c + x.mc) *
        zOf nc (x.ω : ℝ) (x.eb : ℝ) (fun π => (x.tc π : ℝ))) +
        (1 + 2 * ∑ π, ((tt' x x.ns π : ℚ) : ℝ)) * ((del' x x.ns : ℚ) : ℝ)) +
      ((a2 : ℝ) + 2) * ((a2 : ℝ) + 1) / 2 *
        (((((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) * (x.α1 + x.α3) + (((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 *
            (1 + Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) 0) *
            ((n : ℝ) * (((1 + (x.η : ℝ)) ^ 2 * c.m2r + 4 * x.η * c.m2c) *
              zOf nc (x.ω : ℝ) (x.eb : ℝ) (fun π => (x.tc π : ℝ))))) *
            (1 + Dsh (∑ π, ((tt' x 0 π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ))) ^ a2 +
          ∑ i ∈ range x.ns, ((del' x i : ℚ) : ℝ) * (1 + ∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) *
            Dsh (∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ)) ^ 2 *
            (1 + Dsh (∑ π, ((tt' x (i + 1) π : ℚ) : ℝ)) (x.μ : ℝ) ((x.η : ℝ) + n * (x.mc : ℝ))) ^ a2) ≤
      ((x.s0 : ℚ) : ℝ) := by
  rw [shells_cast, D_cast x n 0 (Nat.zero_le _), D0_cast, G.zOf_cast x nc hq hN, G.tau_cast x x.ns le_rfl]
  have e0 : ((del' x 0 : ℚ) : ℝ) = ((x.del 0 : ℚ) : ℝ) := by unfold del'; rw [Nat.zero_min]
  have en : ((del' x x.ns : ℚ) : ℝ) = ((x.del x.ns : ℚ) : ℝ) := by unfold del'; rw [min_self]
  rw [e0, en]
  have h2 := rle h.hs0
  push_cast at h2
  refine le_trans ?_ h2
  obtain ⟨d1, d2⟩ := Dnn h
  have hη : (0 : ℝ) ≤ x.η := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.2
  have hα : (0 : ℝ) < x.α2 := by exact_mod_cast h.signs.2.2.2.2.2.1
  have hα1 : (0 : ℝ) < x.α1 := by exact_mod_cast h.signs.2.2.2.2.1
  have hα3 : (0 : ℝ) < x.α3 := by exact_mod_cast h.signs.2.2.2.2.2.2.1
  have hz : (0 : ℝ) ≤ ((x.zq x.tc : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ x.zq x.tc := by
      unfold Dat.zq
      refine sum_nonneg fun π _ => ?_
      have := h.N_pos π; have := h.tc_pos π
      have := h.signs.2.2.2.2.2.2.2.1; have := h.signs.2.2.2.2.2.2.2.2.1
      positivity
    exact_mod_cast this
  have hS : (0 : ℝ) ≤ (((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 * (1 + ((Dq (x.tau 0) x.μ 0 : ℚ) : ℝ)) := by
    have : (0 : ℝ) ≤ (((x.α1 : ℚ) : ℝ) + x.α2 + x.α3) / x.α2 := by positivity
    positivity
  have hF : (0 : ℝ) ≤ (1 + ((Dq (x.tau 0) x.μ (x.η + n * x.mc) : ℚ) : ℝ)) ^ a2 := pow_nonneg d1 a2
  have m1 : (n : ℝ) * (((1 + (x.η : ℝ)) * c.m2c + x.mc) * ((x.zq x.tc : ℚ) : ℝ)) ≤
      (n : ℝ) * (((1 + (x.η : ℝ)) * (b.m2c : ℝ) + x.mc) * ((x.zq x.tc : ℚ) : ℝ)) := by
    gcongr
    exact hc.m2c1
  have m2 : (n : ℝ) * (((1 + (x.η : ℝ)) ^ 2 * c.m2r + 4 * x.η * c.m2c) * ((x.zq x.tc : ℚ) : ℝ)) ≤
      (n : ℝ) * (((1 + (x.η : ℝ)) ^ 2 * (b.m2r : ℝ) + 4 * x.η * (b.m2c : ℝ)) * ((x.zq x.tc : ℚ) : ℝ)) := by
    gcongr
    · exact hc.m2r1
    · exact hc.m2c1
  have hA : (0 : ℝ) ≤ (a2 : ℝ) + 2 := by positivity
  have hC : (0 : ℝ) ≤ ((a2 : ℝ) + 2) * ((a2 : ℝ) + 1) / 2 := by positivity
  have m3 := mul_le_mul_of_nonneg_left m2 hS
  have m4 := mul_le_mul_of_nonneg_right m3 hF
  have m5 := mul_le_mul_of_nonneg_left m1 hA
  nlinarith [mul_le_mul_of_nonneg_left m4 hC]

lemma heps (h : OK n H a2 b x) (hc : StepLe b c) (nc : NormC P) (hq : ∀ π, nc.q π = x.qv π)
    (hN : ∀ π, nc.N π = x.Nq π) :
    (1 + (x.η : ℝ)) * ((1 + (x.μ : ℝ) + 2 * ∑ π, ((tt' x x.ns π : ℚ) : ℝ)) * ((del' x x.ns : ℚ) : ℝ) +
        (∑ π, ((tt' x x.ns π : ℚ) : ℝ)) * (((x.eb : ℚ) : ℝ) ^ ((th' x x.ns + 1) * (th' x x.ns + 2) / 2) /
          ((Wc' x x.ns : ℚ) : ℝ) ^ th' x x.ns)) +
      (n : ℝ) * ((1 + (x.η : ℝ)) * (c.m1t * (1 + (x.μ : ℝ) + ∑ π, (x.tt π : ℝ)) +
        c.m2t * zOf nc (x.ω : ℝ) (x.eb : ℝ) (fun π => (x.tt π : ℝ)))) ≤ ((x.eps : ℚ) : ℝ) := by
  rw [G.zOf_cast x nc hq hN, G.tau_cast x x.ns le_rfl]
  have e1 : ((del' x x.ns : ℚ) : ℝ) = ((x.del x.ns : ℚ) : ℝ) := by unfold del'; rw [min_self]
  have e2 : th' x x.ns = x.θ x.ns := by unfold th'; rw [min_self]
  have e3 : ((Wc' x x.ns : ℚ) : ℝ) = ((x.Wc x.ns : ℚ) : ℝ) := by unfold Wc'; rw [min_self]
  rw [e1, e2, e3]
  have h2 := rle h.heps
  push_cast at h2
  refine le_trans ?_ h2
  have hη : (0 : ℝ) ≤ x.η := by exact_mod_cast h.signs.2.2.2.2.2.2.2.2.2
  have hμ := μ_nonneg h
  have ht : (0 : ℝ) ≤ ∑ π, (x.tt π : ℝ) := sum_nonneg fun π _ => by exact_mod_cast (h.tt_pos π).le
  have hz : (0 : ℝ) ≤ ((x.zq x.tt : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ x.zq x.tt := by
      unfold Dat.zq
      refine sum_nonneg fun π _ => ?_
      have := h.N_pos π; have := h.tt_pos π
      have := h.signs.2.2.2.2.2.2.2.1; have := h.signs.2.2.2.2.2.2.2.2.1
      positivity
    exact_mod_cast this
  have m1 : c.m1t * (1 + (x.μ : ℝ) + ∑ π, (x.tt π : ℝ)) + c.m2t * ((x.zq x.tt : ℚ) : ℝ) ≤
      (b.m1t : ℝ) * (1 + (x.μ : ℝ) + ∑ π, (x.tt π : ℝ)) + (b.m2t : ℝ) * ((x.zq x.tt : ℚ) : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_right hc.m1t1 (by positivity))
      (mul_le_mul_of_nonneg_right hc.m2t1 hz)
  have m2 := mul_le_mul_of_nonneg_left m1 (by positivity : (0 : ℝ) ≤ 1 + (x.η : ℝ))
  have m3 := mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

end F

noncomputable def close_of (h : OK n H a2 b x) (hc : StepLe b c) {gb η1 m0 v0 : ℝ}
    (hgb : 0 ≤ gb ∧ gb ≤ x.gb) (hη : 0 ≤ η1 ∧ η1 ≤ x.η1) (hm0 : 0 ≤ m0 ∧ m0 ≤ x.m0)
    (hv0 : 0 ≤ v0 ∧ v0 ≤ x.v0) (nc : NormC P) (hq : ∀ π, nc.q π = x.qv π)
    (hN : ∀ π, nc.N π = x.Nq π) (hK : nc.K1 = x.K1) (hn1 : ∀ k ∈ x.K1, nc.n1 k = x.n1 k)
    (hNA : nc.NA = x.NA) :
    Lb.Close n H a2 gb η1 m0 v0 c nc (x.s0 : ℝ) (x.sig : ℝ) (x.eps : ℝ) where
  η := x.η
  μ := x.μ
  μχ := x.μχ
  ω := x.ω
  eb := x.eb
  mc := x.mc
  sW := x.sW
  χ := x.χ
  α1 := x.α1
  α2 := x.α2
  α3 := x.α3
  Lo := x.Lo
  sr := x.sr
  tc π := x.tc π
  tt π := x.tt π
  ns := x.ns
  t i π := tt' x i π
  Wc i := Wc' x i
  θ := th' x
  del i := del' x i
  ch k := x.ch k
  la k := x.la k
  lam2 k := x.lam2 k
  ξ k := x.ξ k
  gb_nonneg := hgb.1
  gb_lt := hgb.2.trans_lt (by exact_mod_cast h.gb1)
  signs := F.signs h hc nc hNA
  q_pos π := by rw [hq]; exact h.q_pos π
  N_pos π := by rw [hN]; exact_mod_cast h.N_pos π
  hη1 := F.hη1 h hη
  hμ := F.hμ h hc hm0 hv0
  hω := F.hω h hc
  heb := F.heb h hc
  tc_pos π := by exact_mod_cast h.tc_pos π
  tt_pos π := by exact_mod_cast h.tt_pos π
  tc_lt := F.tc_lt h
  hmc := F.hmc h hc
  t_pos := F.t_pos h
  t_mono := F.t_mono h
  W_mono := F.W_mono h
  W_one := F.W_one h
  tau_lt := F.tau_lt h
  hdel := F.hdel h nc hq hN
  hsW := F.hsW h
  hξ := F.hξ h hc hgb nc hK hn1
  hχ := F.hχ h nc hK hNA
  hα1 := F.hα1 h
  hL := F.hL h
  hsr := F.hsr h hc
  hα3 := F.hα3 h
  hs0 := F.hs0 h hc nc hq hN
  hσ := F.hσ h
  heps := F.heps h hc nc hq hN

end Mldsa.LawG.VC
