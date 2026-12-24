import Shared.Gauss.Lemmas.Fips
import Moulin.Proof.Renyi.AdSpec2
import Moulin.Proof.Renyi.HClose2Chk
import Moulin.Proof.Renyi.HNormC

open Finset

namespace Moulin.Proof.Renyi.H2

open Moulin.Proof.Renyi.H (ncH K1 n1q)

namespace Cl

lemma exp_le {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + |x| ^ 4 * (5 / 96) := by
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  have h' := (abs_le.1 h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h'
  norm_num at h'
  linarith

lemma cosh_le {y : ℝ} (hy : |y| ≤ 1) : Real.cosh y ≤ 1 + y ^ 2 / 2 + y ^ 4 * (5 / 96) := by
  have h1 := exp_le hy
  have h2 := exp_le (x := -y) (by rwa [abs_neg])
  rw [abs_neg] at h2
  have h4 : |y| ^ 4 = y ^ 4 := by rw [pow_abs]; exact abs_of_nonneg (by positivity)
  rw [h4] at h1 h2
  rw [Real.cosh_eq]
  nlinarith

lemma n_cast : ((30 : ℕ) : ℝ) = 30 := by norm_num

lemma N_eq (π : Fin 4) : ncH.N π = ((Nq π : ℚ) : ℝ) := by
  fin_cases π <;> simp [ncH, Nq]

lemma q_eq (π : Fin 4) : ncH.q π = qv π := by fin_cases π <;> rfl

lemma NA_eq : ncH.NA = ((NAq : ℚ) : ℝ) := by simp [ncH, NAq]

lemma zOf_eq (t : Fin 4 → ℚ) :
    Ad.zOf ncH (om : ℝ) (eb : ℝ) (fun π => (t π : ℝ)) = ((zq' t : ℚ) : ℝ) := by
  simp only [Ad.zOf, zq', N_eq, q_eq]; push_cast; rfl

lemma tau_eq (i : ℕ) : ∑ π, ((tq i π : ℚ) : ℝ) = ((tau i : ℚ) : ℝ) := by
  unfold tau; push_cast; rfl

lemma rc {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h

lemma Dsh_eq' (τ m e1 e2 : ℚ) :
    Dsh (τ : ℝ) m ((e1 : ℝ) + ((30 : ℕ) : ℝ) * e2) = ((Dq τ m (e1 + 30 * e2) : ℚ) : ℝ) := by
  unfold Dsh Dq; push_cast; ring

lemma Dsh_eq0 (τ m : ℚ) : Dsh (τ : ℝ) m 0 = ((Dq τ m 0 : ℚ) : ℝ) := by
  unfold Dsh Dq; push_cast; ring

lemma zq'_nonneg (t : Fin 4 → ℚ) (ht : ∀ π, 0 < t π) : (0 : ℝ) ≤ ((zq' t : ℚ) : ℝ) := by
  have : 0 ≤ zq' t := by
    unfold zq'
    refine Finset.sum_nonneg fun π _ => ?_
    have h1 : 0 ≤ om := by unfold om; norm_num
    have h2 : 0 ≤ Nq π := by fin_cases π <;> simp [Nq] <;> positivity
    have h3 : 0 ≤ eb := by unfold eb; norm_num
    have h4 := (ht π).le
    positivity
  exact_mod_cast this

lemma eta_nonneg : (0 : ℝ) ≤ ((eta : ℚ) : ℝ) := by
  exact_mod_cast (show (0 : ℚ) ≤ eta by unfold eta; norm_num)

lemma xi_mono {β gb gam ψ β' gb' gam' ψ' ch la l2 nk : ℝ} (n H k : ℕ) (hβ : 0 ≤ β) (hβ' : β ≤ β')
    (hgb : 0 ≤ gb) (hgb' : gb ≤ gb') (hgam : 0 ≤ gam) (hgam' : gam ≤ gam') (hψ : 0 ≤ ψ)
    (hψ' : ψ ≤ ψ') (hla : 0 < la) (hl2 : 0 ≤ l2) :
    Ad.xiSq n H k β gb gam ψ ch la l2 nk ≤ Ad.xiSq n H k β' gb' gam' ψ' ch la l2 nk := by
  unfold Ad.xiSq
  have hl : 0 ≤ 1 + 1 / la := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have h1 : gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4 ≤
      gb' + (1 + 1 / la) * (17 / 16) * gam' * (β' * k) / 4 := by
    have : (1 + 1 / la) * (17 / 16) * gam * (β * k) ≤ (1 + 1 / la) * (17 / 16) * gam' * (β' * k) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hgam' (by positivity)) (by gcongr) (mul_nonneg hβ hk)
        (mul_nonneg (by positivity) (hgam.trans hgam'))
    linarith
  have h0 : 0 ≤ gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hl (by norm_num : (0 : ℝ) ≤ 17 / 16)) hgam) (mul_nonneg hβ hk)
    linarith
  have h2 : β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) ≤
      β' * ch ^ 2 * (gb' + (1 + 1 / la) * (17 / 16) * gam' * (β' * k) / 4) * (k / H) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hβ' (by positivity)) h1 h0 (by nlinarith [sq_nonneg ch])
  have h3 : (1 + 1 / la) * 17 * ψ ^ 2 ≤ (1 + 1 / la) * 17 * ψ' ^ 2 := by gcongr
  have h4 : 0 ≤ (1 + la) ^ n * l2 ^ n * n := by positivity
  have h5 := add_le_add h2 h3
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 h4) (sq_nonneg nk)

lemma s0_abs {d0 K N e m m' mc z T C S U W r r' a a' X Sg s0 : ℝ}
    (hK : 0 ≤ K) (hN : 0 ≤ N) (he : 0 ≤ e) (hz : 0 ≤ z) (hC : 0 ≤ C) (hW : 0 ≤ W) (hX : 0 ≤ X)
    (hm0 : 0 ≤ m) (hm : m ≤ m') (hr0 : 0 ≤ r) (hr : r ≤ r') (ha0 : 0 ≤ a) (ha : a ≤ a')
    (h : 1 + d0 + K * (N * (((1 + e) * m' + mc) * z) + T) +
        C * ((S * U + W * (N * (((1 + e) ^ 2 * r' ^ 2 * a' + 4 * e * m') * z))) * X + Sg) ≤ s0) :
    1 + d0 + K * (N * (((1 + e) * m + mc) * z) + T) +
        C * ((S * U + W * (N * (((1 + e) ^ 2 * r ^ 2 * a + 4 * e * m) * z))) * X + Sg) ≤ s0 := by
  have h1 : K * (N * (((1 + e) * m + mc) * z) + T) ≤ K * (N * (((1 + e) * m' + mc) * z) + T) := by
    apply mul_le_mul_of_nonneg_left _ hK
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hN
    apply mul_le_mul_of_nonneg_right _ hz
    have := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 1 + e)
    linarith
  have h2 : W * (N * (((1 + e) ^ 2 * r ^ 2 * a + 4 * e * m) * z)) ≤
      W * (N * (((1 + e) ^ 2 * r' ^ 2 * a' + 4 * e * m') * z)) := by
    apply mul_le_mul_of_nonneg_left _ hW
    apply mul_le_mul_of_nonneg_left _ hN
    apply mul_le_mul_of_nonneg_right _ hz
    have hq : (0 : ℝ) ≤ (1 + e) ^ 2 := sq_nonneg _
    have hr2 : r ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hr0 hr 2
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hr2 hq) ha ha0 (mul_nonneg hq (sq_nonneg _))
    · exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h3 : C * ((S * U + W * (N * (((1 + e) ^ 2 * r ^ 2 * a + 4 * e * m) * z))) * X + Sg) ≤
      C * ((S * U + W * (N * (((1 + e) ^ 2 * r' ^ 2 * a' + 4 * e * m') * z))) * X + Sg) := by
    apply mul_le_mul_of_nonneg_left _ hC
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_right _ hX
    linarith
  linarith

lemma sr_abs {K X W e r r' a a' b b' T sr Lo : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hW : 0 ≤ W) (he : 0 ≤ e)
    (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ r') (ha0 : 0 ≤ a) (ha : a ≤ a') (hb : b ≤ b')
    (h : K * X * W * (((1 + e) ^ 2 * r' ^ 2 * a' + 4 * e * b') * T) ≤ sr * Lo) :
    K * X * W * (((1 + e) ^ 2 * r ^ 2 * a + 4 * e * b) * T) ≤ sr * Lo := by
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hK hX) hW)
  apply mul_le_mul_of_nonneg_right _ hT
  have hq : (0 : ℝ) ≤ (1 + e) ^ 2 := sq_nonneg _
  have hr2 : r ^ 2 ≤ r' ^ 2 := pow_le_pow_left₀ hr0 hr 2
  apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hr2 hq) ha ha0 (mul_nonneg hq (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left hb (by positivity)

end Cl

set_option maxHeartbeats 4000000 in
open Moulin.Proof.Renyi.H2.Cl in
noncomputable def close2 {gb cb ρ0 : ℝ} {c : Ad.StepC} (hgb0 : 0 ≤ gb) (hgb : gb ≤ (gbq : ℝ))
    (hcb0 : 0 ≤ cb) (hcb : cb ≤ (cbq : ℝ)) (hr0 : 0 ≤ ρ0) (hr : ρ0 ≤ (r0q : ℝ)) (hc : StepB c) :
    Ad.Close2 30 84480 510 gb cb ρ0 c ncH (s0q : ℝ) (sigq : ℝ) (epsq : ℝ) where
  η1 := eta1
  η := eta
  μ := mu
  ω := om
  eb := eb
  mc := mc
  sW := sW
  χ := chi
  α1 := al1
  α2 := al2
  α3 := al3
  Lo := Lo
  sr := sr
  tc π := tcq π
  tt π := ttq π
  ns := ns
  t i π := tq i π
  Wc i := Wq i
  θ := thq
  del i := delq i
  ch k := chq k
  la k := laq k
  lam2 k := lam2q k
  ξ k := xiq k
  gb_nonneg := hgb0
  gb_lt := hgb.trans_lt (by unfold gbq; norm_num)
  cb_lt := hcb.trans_lt (by unfold cbq; norm_num)
  signs := by
    refine ⟨hc.β0, hc.gam0, hc.μ0, hc.m1c0, hc.m2c0, hc.m1r0, hc.m2r0, hc.m1t0, hc.m2t0, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show (0 : ℚ) ≤ mc by unfold mc; norm_num)
    · rw [NA_eq]; exact_mod_cast (show (0 : ℚ) < NAq by unfold NAq; norm_num)
    · exact_mod_cast c_sW.2
    · exact_mod_cast c_mu.2
    · exact_mod_cast c_al.2.2.1
    · exact_mod_cast c_al.2.2.2.1
    · exact_mod_cast c_al.2.2.2.2
  q_pos π := by fin_cases π <;> simp [ncH]
  N_pos π := by fin_cases π <;> simp [ncH]
  hη1 := by
    obtain ⟨e1, e2, e3, e4⟩ := c_eta
    have e1' : (r0q : ℝ) ≤ eta1 := by exact_mod_cast e1
    have e2' : (r0q : ℝ) * cbq ≤ eta1 * (1 - cbq) := by exact_mod_cast e2
    have e3' : (1 + (eta1 : ℝ)) ^ 30 ≤ 1 + eta := by exact_mod_cast e3
    have e4' : (eta : ℝ) + 30 * mc ≤ 1 / 2 := by have := rc e4; push_cast at this; linarith
    have hη0 : (0 : ℝ) ≤ eta1 := by exact_mod_cast (show (0 : ℚ) ≤ eta1 by unfold eta1; norm_num)
    refine ⟨hr.trans e1', ?_, e3', by push_cast; linarith⟩
    calc ρ0 * cb ≤ r0q * cbq := mul_le_mul hr hcb hcb0 (hr0.trans hr)
      _ ≤ eta1 * (1 - cbq) := e2'
      _ ≤ eta1 * (1 - cb) := mul_le_mul_of_nonneg_left (by linarith) hη0
  hμ := by
    have h' := rc c_mu.1
    push_cast at h'
    exact (pow_le_pow_left₀ (by linarith [hc.μ0]) (by linarith [hc.μ1]) 30).trans h'
  hω := by
    have h' := rc c_om.1
    push_cast at h'
    exact (pow_le_pow_left₀ (by linarith [hc.ω0]) hc.ω1 30).trans h'
  heb := by
    obtain ⟨h1, h2⟩ := c_eb
    have h1' := rc h1
    have h2' := rc h2
    push_cast at h1' h2'
    have hb0 : (0 : ℝ) ≤ bq := by exact_mod_cast (show (0 : ℚ) ≤ bq by unfold bq; norm_num)
    rw [n_cast]
    calc Real.exp (30 * c.β) ≤ Real.exp (30 * bq) := Real.exp_le_exp.2 (by linarith [hc.β1])
      _ ≤ 1 + 30 * bq + (30 * bq) ^ 2 / 2 + (30 * bq) ^ 3 / 6 + |30 * (bq : ℝ)| ^ 4 * (5 / 96) :=
          exp_le (by rw [abs_of_nonneg (by positivity)]; exact h2')
      _ ≤ eb := by rw [abs_of_nonneg (by positivity)]; exact h1'
  tc_pos π := by exact_mod_cast c_mc.2.2.1 π
  tt_pos π := by exact_mod_cast c_mc.2.2.2 π
  tc_lt := by exact_mod_cast c_mc.2.1
  hmc := by
    have h' : (m1cq : ℝ) * (1 + eta) * (1 + ∑ π, (tcq π : ℝ)) ≤ mc * (1 - eta) * (1 - ∑ π, (tcq π : ℝ)) := by
      exact_mod_cast c_mc.1
    have hs : (0 : ℝ) ≤ (1 + eta) * (1 + ∑ π, (tcq π : ℝ)) := by
      have : (0 : ℝ) ≤ eta := by exact_mod_cast (show (0 : ℚ) ≤ eta by unfold eta; norm_num)
      have : (0 : ℝ) ≤ ∑ π, (tcq π : ℝ) := sum_nonneg fun π _ => by exact_mod_cast (c_mc.2.2.1 π).le
      positivity
    calc c.m1c * (1 + eta) * (1 + ∑ π, (tcq π : ℝ)) = c.m1c * ((1 + eta) * (1 + ∑ π, (tcq π : ℝ))) := by ring
      _ ≤ m1cq * ((1 + eta) * (1 + ∑ π, (tcq π : ℝ))) := mul_le_mul_of_nonneg_right hc.m1c1 hs
      _ = _ := by ring
      _ ≤ _ := h'
  t_pos i π := by
    have := c_t.1 (min i ns) (min_le_right _ _) π
    have e : tq i π = tq (min i ns) π := by simp [tq]
    rw [e]; exact_mod_cast this
  t_mono π := by
    refine monotone_nat_of_le_succ fun i => ?_
    by_cases h : i < ns
    · exact_mod_cast c_t.2.1 i h π
    · have e1 : tq i π = tq ns π := by simp [tq, min_eq_right (not_lt.1 h)]
      have e2 : tq (i + 1) π = tq ns π := by simp [tq, min_eq_right (by omega : ns ≤ i + 1)]
      simp only [e1, e2, le_refl]
  W_mono := by
    refine monotone_nat_of_le_succ fun i => ?_
    by_cases h : i < ns
    · exact_mod_cast c_t.2.2.1 i h
    · have e1 : Wq i = Wq ns := by simp [Wq, min_eq_right (not_lt.1 h)]
      have e2 : Wq (i + 1) = Wq ns := by simp [Wq, min_eq_right (by omega : ns ≤ i + 1)]
      simp only [e1, e2, le_refl]
  W_one := by exact_mod_cast c_t.2.2.2.1
  tau_lt := by
    show ∑ π, ((tq ns π : ℚ) : ℝ) < 1 / 2
    rw [tau_eq]
    have := (Rat.cast_lt (K := ℝ)).2 c_t.2.2.2.2
    push_cast at this
    exact this
  hdel i hi := by
    have h := rc (c_del i hi)
    push_cast at h
    simp only [N_eq, Shared.Mldsa.q_eq]
    exact h
  hsW := by have h := rc c_sW.1; push_cast at h; exact h
  hξ k hk := by
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := c_xi k hk
    have hb0 : (0 : ℝ) ≤ bq := by exact_mod_cast (show (0 : ℚ) ≤ bq by unfold bq; norm_num)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have x1' := rc x1
    have x2' := rc x2
    have x3' : (0 : ℝ) < laq k := by exact_mod_cast x3
    have x4' := rc x4
    have x5' := rc x5
    have x6' := rc x6
    have x7' : (0 : ℝ) < xiq k := by exact_mod_cast x7
    have x8' := rc x8
    push_cast at x1' x2' x4' x5' x6' x8'
    have hω2 : c.ω1 ^ 2 ≤ (om1q : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hc.ω0]) hc.ω1 2
    have hω1 : (1 : ℝ) ≤ c.ω1 ^ 2 := by nlinarith [hc.ω0]
    have hgb1 : (gbq : ℝ) ≤ 1 := by exact_mod_cast (show gbq ≤ 1 by unfold gbq; norm_num)
    refine ⟨?_, x3', hω2.trans x4', ?_, x7', ?_⟩
    · have hβk : c.β * k ≤ bq * k := mul_le_mul_of_nonneg_right hc.β1 hk0
      have hs : √(c.β * k) ≤ √(bq * k) := Real.sqrt_le_sqrt hβk
      have hs0 : 0 ≤ √(c.β * k) := Real.sqrt_nonneg _
      have hsq : √((bq : ℝ) * k) ^ 2 = bq * k := Real.sq_sqrt (by positivity)
      have hs1 : |√((bq : ℝ) * k)| ≤ 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr x2'
      calc Real.cosh √(c.β * k) ≤ Real.cosh √(bq * k) :=
            Real.cosh_le_cosh.2 (by rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hs)
        _ ≤ 1 + √((bq : ℝ) * k) ^ 2 / 2 + √((bq : ℝ) * k) ^ 4 * (5 / 96) := cosh_le hs1
        _ = 1 + (bq : ℝ) * k / 2 + ((bq : ℝ) * k) ^ 2 * (5 / 96) := by
            rw [show √((bq : ℝ) * k) ^ 4 = (√((bq : ℝ) * k) ^ 2) ^ 2 by ring, hsq]
        _ ≤ chq k := x1'
    · have hf : 0 ≤ 2 * (chq k : ℝ) ^ 2 - 1 - c.ω1 ^ 2 := by linarith
      calc gb * (2 * (chq k : ℝ) ^ 2 - 1) + (1 - gb) * c.ω1 ^ 2
          = c.ω1 ^ 2 + gb * (2 * chq k ^ 2 - 1 - c.ω1 ^ 2) := by ring
        _ ≤ c.ω1 ^ 2 + gbq * (2 * chq k ^ 2 - 1 - c.ω1 ^ 2) := by gcongr
        _ = gbq * (2 * chq k ^ 2 - 1) + (1 - gbq) * c.ω1 ^ 2 := by ring
        _ ≤ gbq * (2 * chq k ^ 2 - 1) + (1 - gbq) * om1q ^ 2 := by gcongr
        _ ≤ lam2q k := x6'
    · refine le_trans (xi_mono 30 84480 k hc.β0 hc.β1 hgb0 hgb hc.gam0 hc.gam1 hc.ψ0 hc.ψ1 x3'
        (by nlinarith)) (le_of_eq_of_le ?_ x8')
      unfold Ad.xiSq xiq2
      simp only [ncH]
      push_cast
      ring
  hχ := by
    have h := rc c_chi
    push_cast at h
    rw [NA_eq]
    exact h
  hα1 := by
    show ((chi : ℚ) : ℝ) ^ 2 ≤ ((al1 : ℚ) : ℝ) ^ 2 * (1 - ∑ π, ((tq 0 π : ℚ) : ℝ))
    rw [tau_eq]
    have h := rc c_al.1
    push_cast at h
    exact h
  hL := by
    obtain ⟨l1, l2, l3⟩ := c_L
    have l1' : (0 : ℝ) < ((Lo : ℚ) : ℝ) := by exact_mod_cast l1
    have l2' := rc l2
    have l3' := rc l3
    push_cast at l2' l3'
    show (0 : ℝ) < ((Lo : ℚ) : ℝ) ∧
      Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ)) ≤ 1 ∧
      ((Lo : ℚ) : ℝ) ≤ (1 - ∑ π, ((tq 0 π : ℚ) : ℝ)) *
        (1 - Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ))) ^ (510 + 2)
    rw [tau_eq, Dsh_eq']
    push_cast
    exact ⟨l1', l2', l3'⟩
  hsr := by
    obtain ⟨s1, s2⟩ := c_sr
    have s1' : (0 : ℝ) ≤ ((sr : ℚ) : ℝ) := by exact_mod_cast s1
    have s2' := rc s2
    push_cast at s2'
    refine ⟨s1', ?_⟩
    show (((510 : ℕ) : ℝ) + 2) * (((510 : ℕ) : ℝ) + 1) / 2 *
        (1 + Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ))) ^ 510 *
        ((((al1 : ℚ) : ℝ) + ((al2 : ℚ) : ℝ) + ((al3 : ℚ) : ℝ)) / ((al2 : ℚ) : ℝ) *
          (1 + Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) 0)) *
        (((1 + ((eta : ℚ) : ℝ)) ^ 2 * ρ0 ^ 2 * c.m1r + 4 * ((eta : ℚ) : ℝ) * c.m1c) *
          (1 + ((mu : ℚ) : ℝ) + ∑ π, ((tcq π : ℚ) : ℝ))) ≤ ((sr : ℚ) : ℝ) * ((Lo : ℚ) : ℝ)
    rw [tau_eq, Dsh_eq', Dsh_eq0]
    have h1 : (0 : ℚ) ≤ 1 + Dq (tau 0) mu (eta + 30 * mc) := by decide +kernel
    have h2 : (0 : ℚ) ≤ (al1 + al2 + al3) / al2 * (1 + Dq (tau 0) mu 0) := by decide +kernel
    have h1' : (0 : ℝ) ≤ 1 + ((Dq (tau 0) mu (eta + 30 * mc) : ℚ) : ℝ) := by exact_mod_cast h1
    have h2' := rc h2
    push_cast at h2'
    have hT : (0 : ℝ) ≤ 1 + ((mu : ℚ) : ℝ) + ∑ π, ((tcq π : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ ((mu : ℚ) : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ mu by unfold mu; norm_num)
      have : (0 : ℝ) ≤ ∑ π, ((tcq π : ℚ) : ℝ) :=
        Finset.sum_nonneg fun π _ => by exact_mod_cast (c_mc.2.2.1 π).le
      linarith
    push_cast
    exact sr_abs (by positivity) (pow_nonneg h1' _) h2' eta_nonneg hT hr0 hr hc.m1r0 hc.m1r1 hc.m1c1 s2'
  hα3 := by
    show (((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ) * (1 + ((eta : ℚ) : ℝ)) * (1 + ((mu : ℚ) : ℝ) + ∑ π, ((tq 0 π : ℚ) : ℝ))) ^ 2 ≤
      ((al3 : ℚ) : ℝ) ^ 2 * (1 - ∑ π, ((tq 0 π : ℚ) : ℝ))
    rw [tau_eq, n_cast]
    have h := rc c_al.2.1
    push_cast at h
    exact h
  hs0 := by
    have h := rc c_s0
    push_cast at h
    show 1 + ((delq 0 : ℚ) : ℝ) + (((510 : ℕ) : ℝ) + 2) * (((30 : ℕ) : ℝ) * (((1 + ((eta : ℚ) : ℝ)) * c.m2c + ((mc : ℚ) : ℝ)) *
          Ad.zOf ncH ((om : ℚ) : ℝ) ((eb : ℚ) : ℝ) (fun π => ((tcq π : ℚ) : ℝ))) +
          (1 + 2 * ∑ π, ((tq ns π : ℚ) : ℝ)) * ((delq ns : ℚ) : ℝ)) +
        (((510 : ℕ) : ℝ) + 2) * (((510 : ℕ) : ℝ) + 1) / 2 *
          (((((al1 : ℚ) : ℝ) + ((al2 : ℚ) : ℝ) + ((al3 : ℚ) : ℝ)) * (((al1 : ℚ) : ℝ) + ((al3 : ℚ) : ℝ)) +
              (((al1 : ℚ) : ℝ) + ((al2 : ℚ) : ℝ) + ((al3 : ℚ) : ℝ)) / ((al2 : ℚ) : ℝ) *
                (1 + Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) 0) *
                (((30 : ℕ) : ℝ) * (((1 + ((eta : ℚ) : ℝ)) ^ 2 * ρ0 ^ 2 * c.m2r + 4 * ((eta : ℚ) : ℝ) * c.m2c) *
                  Ad.zOf ncH ((om : ℚ) : ℝ) ((eb : ℚ) : ℝ) (fun π => ((tcq π : ℚ) : ℝ))))) *
              (1 + Dsh (∑ π, ((tq 0 π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ))) ^ 510 +
            ∑ i ∈ range ns, ((delq i : ℚ) : ℝ) * (1 + ∑ π, ((tq (i + 1) π : ℚ) : ℝ)) *
              Dsh (∑ π, ((tq (i + 1) π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ)) ^ 2 *
              (1 + Dsh (∑ π, ((tq (i + 1) π : ℚ) : ℝ)) ((mu : ℚ) : ℝ) (((eta : ℚ) : ℝ) + ((30 : ℕ) : ℝ) * ((mc : ℚ) : ℝ))) ^ 510) ≤
        ((s0q : ℚ) : ℝ)
    simp only [zOf_eq, tau_eq, Dsh_eq', Dsh_eq0]
    have hz := zq'_nonneg tcq c_mc.2.2.1
    have hA : (0 : ℝ) ≤ (((al1 : ℚ) : ℝ) + ((al2 : ℚ) : ℝ) + ((al3 : ℚ) : ℝ)) / ((al2 : ℚ) : ℝ) *
        (1 + ((Dq (tau 0) mu 0 : ℚ) : ℝ)) := by
      have h2 : (0 : ℚ) ≤ (al1 + al2 + al3) / al2 * (1 + Dq (tau 0) mu 0) := by decide +kernel
      have h2' := rc h2
      push_cast at h2'
      exact h2'
    have hB : (0 : ℝ) ≤ (1 + ((Dq (tau 0) mu (eta + 30 * mc) : ℚ) : ℝ)) ^ 510 := by
      have h1 : (0 : ℚ) ≤ 1 + Dq (tau 0) mu (eta + 30 * mc) := by decide +kernel
      have h1' : (0 : ℝ) ≤ 1 + ((Dq (tau 0) mu (eta + 30 * mc) : ℚ) : ℝ) := by exact_mod_cast h1
      exact pow_nonneg h1' _
    push_cast
    exact s0_abs (by positivity) (by positivity) eta_nonneg hz (by positivity) hA hB hc.m2c0 hc.m2c1 hr0 hr
      hc.m2r0 hc.m2r1 h
  hσ := by have h := rc c_sig; push_cast at h ⊢; exact h
  heps := by
    have h := rc c_eps
    push_cast at h
    show (1 + ((eta : ℚ) : ℝ)) * ((1 + ((mu : ℚ) : ℝ) + 2 * ∑ π, ((tq ns π : ℚ) : ℝ)) * ((delq ns : ℚ) : ℝ) +
          (∑ π, ((tq ns π : ℚ) : ℝ)) * (((eb : ℚ) : ℝ) ^ ((thq ns + 1) * (thq ns + 2) / 2) / ((Wq ns : ℚ) : ℝ) ^ thq ns)) +
        ((30 : ℕ) : ℝ) * ((1 + ((eta : ℚ) : ℝ)) * (c.m1t * (1 + ((mu : ℚ) : ℝ) + ∑ π, ((ttq π : ℚ) : ℝ)) +
          c.m2t * Ad.zOf ncH ((om : ℚ) : ℝ) ((eb : ℚ) : ℝ) (fun π => ((ttq π : ℚ) : ℝ)))) ≤ ((epsq : ℚ) : ℝ)
    rw [zOf_eq, tau_eq]
    have hz := zq'_nonneg ttq c_mc.2.2.2
    have hT : (0 : ℝ) ≤ 1 + ((mu : ℚ) : ℝ) + ∑ π, ((ttq π : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ ((mu : ℚ) : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ mu by unfold mu; norm_num)
      have : (0 : ℝ) ≤ ∑ π, ((ttq π : ℚ) : ℝ) :=
        Finset.sum_nonneg fun π _ => by exact_mod_cast (c_mc.2.2.2 π).le
      linarith
    have h1 : c.m1t * (1 + ((mu : ℚ) : ℝ) + ∑ π, ((ttq π : ℚ) : ℝ)) + c.m2t * ((zq' ttq : ℚ) : ℝ) ≤
        m1tq * (1 + ((mu : ℚ) : ℝ) + ∑ π, ((ttq π : ℚ) : ℝ)) + m2tq * ((zq' ttq : ℚ) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hc.m1t1 hT) (mul_le_mul_of_nonneg_right hc.m2t1 hz)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith [eta_nonneg] :
      (0 : ℝ) ≤ 1 + ((eta : ℚ) : ℝ))) (by norm_num : (0 : ℝ) ≤ ((30 : ℕ) : ℝ))
    push_cast at h2 ⊢
    linarith [h, h2]

end Moulin.Proof.Renyi.H2
