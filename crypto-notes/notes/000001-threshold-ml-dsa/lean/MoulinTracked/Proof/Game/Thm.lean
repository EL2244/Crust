import MoulinTracked.Proof.Game.Cap
import MoulinTracked.Proof.Game.InterB
import MoulinTracked.Proof.Gradient.F
import MoulinTracked.Proof.Gradient.G
import MoulinTracked.Proof.Signs.PAvgA
import MoulinTracked.Proof.Signs.PThmXi
import MoulinTracked.Proof.Signs.PThmXi2
open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace MoulinTracked.Proof.Closing
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Renyi.Ad.XiG Moulin.Proof.Renyi.Ad.XiP MoulinTracked.Proof.Chaos.Ph2Hol Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β]
variable {Ξ : Type} [Fintype Ξ] {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

set_option maxHeartbeats 1600000 in
theorem blockAvg_cert [Nonempty D] (W : PSrc 𝔄 Ξ ι) {ρ bb Smax cap gb cb ρ0 s0 σ eps vb2 : ℝ}
    {A : ActsD Y V D} {c : StepC} {P : Type} [Fintype P] {n a2 : ℕ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hρ0 : 0 ≤ ρ0) (hJn : Fintype.card J = n) (hJ : 0 < Fintype.card J)
    (hcb : cb * (1 + ρ0) ≤ 1) (hG : GateD ρ bb Smax cap gb cb ρ0 A) (hS1 : StepOK ρ Smax cap gb ρ0 A.one c)
    (hψ : 0 < c.ψ1) (hvb0 : 0 ≤ vb2) (hvb1 : ∀ j b i, A.one.vt ρ j b i ^ 2 ≤ vb2)
    (K : CertKT W ρ gb cb ρ0 s0 σ eps vb2 c P n a2) : BlockAvg W ρ Smax cap A (a2 + 2) s0 σ eps := by
  classical
  subst hJn
  obtain ⟨C, G, hGt, hF, Nx, Ncx, Ntx, hNx, hNcx, hNtx, hGN, hGc, hGtt, d, U, hU, K1, nk, hn1, ch1, la1, lam21, ξ1, t1,
    ht1, hch1, hla1, hl11, hl21, hξ1, T2, deg, p, hph, hpe, nk2, hnk0, hnk, ch, la, lam2, t2, ht2, hch, hla, hl1, hl2,
    nbar, hnbar, hEnk, hxs, NAx, hNAx, hNA, hEN, hENc, hENt, hENA⟩ := K
  obtain ⟨sβ, sgam, -⟩ := C.signs
  have hGL := gate_lab hG hρ0 hcb
  have hS := stepOK_lab (ρ := ρ) (Smax := Smax) (cap := cap) hS1
  have hvb : ∀ j b i, (A.lab ρ Smax cap).vt ρ j b i ^ 2 ≤ vb2 := fun j b i => hvb1 j b.1 i
  have hB : Base ρ Smax gb (A.lab ρ Smax cap) :=
    ⟨h0, h1, hGL.g_pos, hGL.g_le, C.gb_lt, fun j b => (hGL.c_le j b).trans C.cb_lt.le⟩
  set X1 : ℕ → ℝ := fun k =>
    xiSqGT (Fintype.card J) (deg k) c.β vb2 gb c.gam c.ψ1 (ch k) (la k) (lam2 k) (deg k) 1 (t2 k) with hX1
  have hX1 : ∀ k ∈ T2, 0 < X1 k := fun k hk => by
    simp only [hX1, xiSqGT]
    have ht0 : 0 < t2 k := lt_trans one_pos (ht2 k hk)
    have l1 : 1 ≤ lam2 k := le_trans (one_le_pow₀ hS.one_le) (hl1 k hk)
    have hl := hla k hk
    have a1 : 0 ≤ vb2 * ch k ^ 2 * (gb + (1 + 1 / la k) * (17 / 16) * c.gam * (c.β * deg k) / 4) *
        (deg k : ℝ) * t2 k ^ (deg k - 1) := by
      have : 0 ≤ gb := C.gb_nonneg
      positivity
    have a2 : 0 < (Fintype.card J : ℝ) * ((1 + 1 / la k) * 17 * c.ψ1 ^ 2) * 1 * t2 k ^ deg k := by
      have : (0 : ℝ) < Fintype.card J := by exact_mod_cast hJ
      positivity
    have : 0 < (1 + la k) ^ Fintype.card J * lam2 k ^ Fintype.card J := by
      have : 0 < lam2 k := by linarith
      positivity
    exact mul_pos this (add_pos_of_nonneg_of_pos a1 a2)
  let Hg : 𝔄 → ℕ → (ι → ℝ) → ℝ := fun x m =>
    if Even m then FrK d U 1 (m / 2) else wick (p x (m / 2))
  let ξ : 𝔄 → ℕ → ℝ := fun x m => if Even m then ξ1 (m / 2) else √(nk2 x (m / 2) * X1 (m / 2))
  let w : ℕ → ℝ := fun m => if Even m then ξ1 (m / 2) else √(nbar (m / 2) * X1 (m / 2))
  have e2 : ∀ k, 2 * k / 2 = k := fun k => by omega
  have e3 : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  refine blockAvg_of W h0 h1 hρ0 le_rfl hcb hG hS1 C G hGt hF Nx Ncx Ntx hNx hNcx hNtx hGN hGc hGtt (T12 K1 T2)
    Hg (fun x m hm => ?_) ξ (fun x m hm => ?_) (fun x m hm => ?_) NAx hNAx (fun x => ?_) w
    (fun m hm => ?_) (fun m hm => ?_) ?_ hEN hENc hENt hENA
  · rcases mem_T12 hm with ⟨he, -⟩ | ⟨he, -⟩
    · simp only [Hg, if_pos he]; exact (specTame Ξ ι J (V × D)).2.1 d U 1 _ hU.orth
    · simp only [Hg, if_neg he]; exact (specTame Ξ ι J (V × D)).1 _
  · rcases mem_T12 hm with ⟨he, hk⟩ | ⟨he, hk⟩
    · simp only [ξ, if_pos he]; exact (hξ1 _ hk).1
    · simp only [ξ, if_neg he]; exact Real.sqrt_pos.2 (mul_pos (hnk0 x _ hk) (hX1 _ hk))
  · rcases mem_T12 hm with ⟨he, hk⟩ | ⟨he, hk⟩
    · simp only [Hg, ξ, if_pos he]
      obtain ⟨y1, y2⟩ := hξ1 _ hk
      exact pot_mono_c (specXiT Y ρ Smax gb c.β c.gam c.ω1 c.ψ1 (ch1 _) (la1 _) (lam21 _) (nk _) (t1 _) (A.lab ρ Smax cap) d U
        _ hB hU hS.vt_le hS.gam_le sβ sgam C.gb_nonneg hS.one_le hS.W_l2 hS.ψ_nonneg hS.ψ_l2
        (hch1 _ hk) (hla1 _ hk) (ht1 _ hk) (hl11 _ hk) (hl21 _ hk) (hn1 _ hk)) y2
    · simp only [Hg, ξ, if_neg he]
      have hP := specXiGT_hom (hB := hB) (hph x _ hk) (hpe x _ hk) hS.vt_le hvb hS.gam_le sβ hvb0 sgam
        C.gb_nonneg hS.one_le hS.W_l2 hS.ψ_nonneg hS.ψ_l2 (hch _ hk) (hla _ hk) (ht2 _ hk) (hl1 _ hk) (hl2 _ hk)
        (hnk x _ hk)
      rw [xiSqGT_lin] at hP
      refine pot_mono_c hP (le_of_eq ?_)
      rw [Real.sq_sqrt (mul_nonneg (hnk0 x _ hk).le (hX1 _ hk).le)]
  · refine le_of_eq_of_le ?_ (hNA x)
    congr 1; funext y; congr 1
    rw [sum_T12]
    simp only [Hg, if_pos (even_two_mul _), if_neg (not_even_two_mul_add_one _), e2, e3]
    ring
  · rcases mem_T12 hm with ⟨he, hk⟩ | ⟨he, hk⟩
    · simp only [w, if_pos he]; exact (hξ1 _ hk).1
    · simp only [w, if_neg he]; exact Real.sqrt_pos.2 (mul_pos (hnbar _ hk) (hX1 _ hk))
  · rcases mem_T12 hm with ⟨he, hk⟩ | ⟨he, hk⟩
    · simp only [ξ, w, if_pos he]
      rw [← sum_mul, W.sum_u, one_mul]
    · simp only [ξ, w, if_neg he]
      rw [Real.sq_sqrt (mul_nonneg (hnbar _ hk).le (hX1 _ hk).le)]
      simp only [Real.sq_sqrt (mul_nonneg (hnk0 _ _ hk).le (hX1 _ hk).le)]
      calc ∑ x, W.u x * (nk2 x (m / 2) * X1 (m / 2)) = (∑ x, W.u x * nk2 x (m / 2)) * X1 (m / 2) := by
            rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
        _ ≤ nbar (m / 2) * X1 (m / 2) := mul_le_mul_of_nonneg_right (hEnk _ hk) (hX1 _ hk).le
  · rw [sum_T12]
    simp only [w, if_pos (even_two_mul _), if_neg (not_even_two_mul_add_one _), e2, e3]
    exact hxs

theorem procP_apply {A₀ : Type} [MeasurableSpace A₀] (W : PSrc 𝔄 Ξ ι) (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀)
    (ch : ∀ t, HsD (A₀ × (β → 𝔄)) D ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ)
    (E : Set (HsD (A₀ × (β → 𝔄)) D ι T)) :
    procP W ρ A μ ch hch T E = ∑ Av : β → 𝔄, ENNReal.ofReal (∏ B, W.u (Av B)) *
      procF (fun B => W.S (Av B)) ρ A (μ.map fun a => (a, Av)) ch hch T E := by
  simp [procP, Finset.sum_apply, smul_eq_mul]

theorem sum_prod_leB (W : PSrc 𝔄 Ξ ι) {s0' : β → 𝔄 → ℝ} {s0 : ℝ}
    (h0 : ∀ B x, 0 ≤ s0' B x) (h : ∀ B, ∑ x, W.u x * s0' B x ≤ s0) :
    ∑ Av : β → 𝔄, (∏ B, W.u (Av B)) * ∏ B, s0' B (Av B) ≤ s0 ^ Fintype.card β := by
  have e : ∀ Av : β → 𝔄, (∏ B, W.u (Av B)) * ∏ B, s0' B (Av B) = ∏ B, W.u (Av B) * s0' B (Av B) :=
    fun Av => Finset.prod_mul_distrib.symm
  simp only [e]
  rw [sum_prod (fun B x => W.u x * s0' B x), ← Finset.card_univ, ← Finset.prod_const]
  exact prod_le_prod₀ (fun B _ => sum_nonneg fun x _ => mul_nonneg (W.u_nonneg x) (h0 B x)) fun B _ => h B

theorem concl_of_blockAvg (W : PSrc 𝔄 Ξ ι) {ρ gb cb ρ0 s0 σ eps : ℝ} {bb Smax cap : β → ℝ} {A : β → ActsD Y V D}
    {a : ℕ} (hρ : ρ ^ 2 < 1) (hρ0 : 0 ≤ ρ0) (hcb : cb * (1 + ρ0) ≤ 1) (hgb : gb < 1)
    (hG : ∀ B, GateD ρ (bb B) (Smax B) (cap B) gb cb ρ0 (A B))
    (hB : ∀ B, BlockAvg W ρ (Smax B) (cap B) (A B) a s0 σ eps) (ha : 2 ≤ a) (hσ : 1 ≤ σ) :
    Concl W ρ A a s0 σ eps := by
  choose s0' eps' hs0 heps hBP hS hE using hB
  intro A₀ _ μ _ ch hch hL T M hM E hE'
  have hC : ∀ Av : β → 𝔄, procF (fun B => W.S (Av B)) ρ A (μ.map fun a => (a, Av)) ch hch T E ≤
      ENNReal.ofReal ((∏ B, s0' B (Av B)) * σ ^ M) ^ (1 / (a : ℝ)) *
        procF (fun B => W.S (Av B)) ρ (fun B => (A B).sim) (μ.map fun a => (a, Av)) ch hch T E ^ (((a : ℝ) - 1) / a) +
      ∑ B, ENNReal.ofReal (eps' B (Av B)) := fun Av => by
    have : IsProbabilityMeasure (μ.map fun a => (a, Av)) :=
      (Measure.isProbabilityMeasure_map_iff (meas_pair Av).aemeasurable).2 inferInstance
    exact interF (Smax := Smax) (cap := cap) (fun B => W.S (Av B)) hρ (fun B => (hG B).g_nonneg) (fun B => (hG B).g_pos)
      (fun B j b => ((hG B).g_le j b).trans_lt hgb) (fun B => (hG B).nonneg) (fun B => (hG B).le_one)
      (fun B => (hG B).shut) (fun B => beL_nonneg (hG B) hρ0 hcb) ha hσ (fun B => hBP B _)
      (A₀ × (β → 𝔄)) (μ.map fun a => (a, Av)) ch hch hL T M hM E hE'
  set w : (β → 𝔄) → ℝ≥0∞ := fun Av => ENNReal.ofReal (∏ B, W.u (Av B)) with hw
  set X : (β → 𝔄) → ℝ≥0∞ := fun Av => ENNReal.ofReal ((∏ B, s0' B (Av B)) * σ ^ M) with hX
  set Yv : (β → 𝔄) → ℝ≥0∞ := fun Av =>
    procF (fun B => W.S (Av B)) ρ (fun B => (A B).sim) (μ.map fun a => (a, Av)) ch hch T E with hY
  have ha1 : (1 : ℝ) < a := by exact_mod_cast ha
  have hu0 : ∀ Av : β → 𝔄, 0 ≤ ∏ B, W.u (Av B) := fun Av => prod_nonneg fun B _ => W.u_nonneg _
  have hs00 : ∀ Av : β → 𝔄, 0 ≤ ∏ B, s0' B (Av B) :=
    fun Av => prod_nonneg fun B _ => le_trans zero_le_one (hs0 _ _)
  have hσ0 : 0 ≤ σ ^ M := pow_nonneg (le_trans zero_le_one hσ) M
  rw [procP_apply, procP_apply]
  calc ∑ Av, w Av * procF (fun B => W.S (Av B)) ρ A (μ.map fun a => (a, Av)) ch hch T E
      ≤ ∑ Av, w Av * (X Av ^ (1 / (a : ℝ)) * Yv Av ^ (((a : ℝ) - 1) / a) +
          ∑ B, ENNReal.ofReal (eps' B (Av B))) :=
        sum_le_sum fun Av _ => by gcongr; exact hC Av
    _ = ∑ Av, w Av * (X Av ^ (1 / (a : ℝ)) * Yv Av ^ (((a : ℝ) - 1) / a)) +
          ∑ Av, w Av * ∑ B, ENNReal.ofReal (eps' B (Av B)) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun Av _ => mul_add _ _ _
    _ ≤ (∑ Av, w Av * X Av) ^ (1 / (a : ℝ)) * (∑ Av, w Av * Yv Av) ^ (((a : ℝ) - 1) / a) +
          ∑ Av, w Av * ∑ B, ENNReal.ofReal (eps' B (Av B)) :=
        add_le_add (holder_w w X Yv ha1) le_rfl
    _ ≤ ENNReal.ofReal (s0 ^ Fintype.card β * σ ^ M) ^ (1 / (a : ℝ)) *
          (∑ Av, w Av * Yv Av) ^ (((a : ℝ) - 1) / a) + (Fintype.card β : ℝ≥0∞) * ENNReal.ofReal eps := by
      gcongr
      ·
        have e : ∑ Av, w Av * X Av =
            ENNReal.ofReal ((∑ Av : β → 𝔄, (∏ B, W.u (Av B)) * ∏ B, s0' B (Av B)) * σ ^ M) := by
          rw [sum_mul, ENNReal.ofReal_sum_of_nonneg fun Av _ => by
            have := hu0 Av; have := hs00 Av; positivity]
          refine sum_congr rfl fun Av _ => ?_
          rw [hw, hX, ← ENNReal.ofReal_mul (hu0 Av)]
          congr 1; ring
        rw [e]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (sum_prod_leB W (fun B x => le_trans zero_le_one (hs0 B x)) hS) hσ0)
      ·
        have e : ∑ Av, w Av * ∑ B, ENNReal.ofReal (eps' B (Av B)) =
            ∑ B : β, ENNReal.ofReal (∑ Av : β → 𝔄, (∏ B', W.u (Av B')) * eps' B (Av B)) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun B _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun Av _ => mul_nonneg (hu0 Av) (heps _ _)]
          refine sum_congr rfl fun Av _ => ?_
          rw [hw, ← ENNReal.ofReal_mul (hu0 Av)]
        rw [e]
        simp only [fun B => sum_marg (β := β) W (eps' B) B]
        refine (sum_le_sum fun B _ => ENNReal.ofReal_le_ofReal (hE B)).trans_eq ?_
        rw [sum_const, card_univ, nsmul_eq_mul]

end MoulinTracked.Proof.Closing
