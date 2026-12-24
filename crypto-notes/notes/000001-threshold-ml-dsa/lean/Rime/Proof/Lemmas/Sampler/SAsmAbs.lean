import Rime.Proof.Lemmas.Sampler.CloseCore

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.Close

theorem psiN_sub_le (n : ℕ) {r u : ℝ} (hu : 0 ≤ u) (hur : u ≤ r) : psiN n (r - u) ≤ psiN n r + n * u := by
  unfold psiN
  have : (r - u) ^ n ≤ r ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  nlinarith

theorem cs_cells {ι : Type*} (s : Finset ι) (e F K : ι → ℝ) (hF : ∀ i ∈ s, 0 < F i) (hK : ∀ i ∈ s, 0 ≤ K i) :
    (∑ i ∈ s, e i * K i) ^ 2 ≤ (∑ i ∈ s, e i ^ 2 / F i * K i) * ∑ i ∈ s, F i * K i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => e i * √(K i) / √(F i)) (fun i => √(F i) * √(K i))
  have h1 : ∑ i ∈ s, e i * √(K i) / √(F i) * (√(F i) * √(K i)) = ∑ i ∈ s, e i * K i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hf : 0 < √(F i) := Real.sqrt_pos.2 (hF i hi)
    have hk : √(K i) ^ 2 = K i := Real.sq_sqrt (hK i hi)
    field_simp
    rw [hk]
  have h2 : ∑ i ∈ s, (e i * √(K i) / √(F i)) ^ 2 = ∑ i ∈ s, e i ^ 2 / F i * K i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (hK i hi), Real.sq_sqrt (hF i hi).le]; ring
  have h3 : ∑ i ∈ s, (√(F i) * √(K i)) ^ 2 = ∑ i ∈ s, F i * K i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hF i hi).le, Real.sq_sqrt (hK i hi)]
  rw [h1, h2, h3] at h
  exact h

theorem cs_sum {ι : Type*} (s : Finset ι) (x N : ι → ℝ) (hN : ∀ i ∈ s, 0 < N i) :
    (∑ i ∈ s, x i) ^ 2 ≤ (∑ i ∈ s, N i) * ∑ i ∈ s, x i ^ 2 / N i := by
  have h := cs_cells s x N (fun _ => 1) hN (fun _ _ => zero_le_one)
  simp only [mul_one] at h
  linarith

theorem sq_add_le {a b t : ℝ} (ht : 0 < t) : (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have h : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have e : (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2 = (t * a - b) ^ 2 / t := by
    field_simp; ring
  linarith

theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (h : n * x ≤ 0.00219) : (1 + x) ^ n ≤ 1.0022 := by
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 + x) ^ n), Real.exp_le_exp, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  have h2 : Real.exp (n * x) ≤ 1 + n * x + (n * x) ^ 2 := by
    have hy : 0 ≤ (n : ℝ) * x := by positivity
    have := Real.abs_exp_sub_one_sub_id_le (x := (n : ℝ) * x) (by rw [abs_of_nonneg hy]; linarith)
    rw [abs_le] at this
    linarith [this.2]
  have hy : 0 ≤ (n : ℝ) * x := by positivity
  nlinarith

theorem lam_eta (lam Z DW SGc SPo x Se Sr zeta zN chi Tps : ℝ)
    (hlam : lam * SGc = 1 - Se + Sr) (hS1 : SGc ≤ SPo) (hS2 : SPo ≤ SGc + zeta)
    (hSPo : SPo = Z * DW + x) (hx : x ^ 2 ≤ Z * chi) (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ 1 + 1 / 2 ^ 100)
    (hDW1 : DW ≤ 1) (hDW0 : 1 - DW ≤ zN) (hchi : chi ≤ 1 / 2 ^ 100) (hchi0 : 0 ≤ chi)
    (hSe : |Se| ≤ 1 / 2 ^ 90) (hSr0 : 0 ≤ Sr) (hSr : Sr ≤ 1 / 2 ^ 96) (hz0 : 0 ≤ zeta) (hz : zeta ≤ 1 / 2 ^ 96)
    (hzN : zN ≤ 1 / 2 ^ 96)
    (hR : lam * SPo + Se = 1 + Tps) (hT0 : 0 ≤ Tps) (hT : Tps ≤ Sr + lam * zeta) :
    |x| ≤ 1 / 2 ^ 49 ∧ |lam - 1| ≤ 1 / 2 ^ 46 ∧ |lam * Z - 1| ≤ 1 / 2 ^ 46 ∧ |1 + Tps - Se - DW| ≤ 1 / 2 ^ 87 := by
  have hx2 : x ^ 2 ≤ (1 / 2 ^ 49) ^ 2 := by
    have h1 : Z * chi ≤ (1 + 1 / 2 ^ 100) * (1 / 2 ^ 100) := mul_le_mul hZ2 hchi hchi0 (by linarith)
    have h2 : (1 + 1 / 2 ^ 100 : ℝ) * (1 / 2 ^ 100) ≤ (1 / 2 ^ 49) ^ 2 := by norm_num
    linarith
  have hxa : |x| ≤ 1 / 2 ^ 49 := abs_le_of_sq_le_sq hx2 (by positivity)
  obtain ⟨hxl, hxu⟩ := abs_le.1 hxa
  obtain ⟨hSel, hSeu⟩ := abs_le.1 hSe
  have hDW : 1 - 1 / 2 ^ 96 ≤ DW := by linarith
  have hZDW1 : Z * DW ≤ 1 + 1 / 2 ^ 100 := by
    have : Z * DW ≤ Z * 1 := mul_le_mul_of_nonneg_left hDW1 (by linarith)
    linarith
  have hZDW0 : 1 - 1 / 2 ^ 96 ≤ Z * DW := by
    have : 1 * DW ≤ Z * DW := mul_le_mul_of_nonneg_right hZ1 (by linarith)
    linarith
  have hSPo1 : SPo ≤ 1 + 1 / 2 ^ 100 + 1 / 2 ^ 49 := by rw [hSPo]; linarith
  have hSPo0 : 1 - 1 / 2 ^ 96 - 1 / 2 ^ 49 ≤ SPo := by rw [hSPo]; linarith
  have hSlo : 1 - 1 / 2 ^ 96 - 1 / 2 ^ 49 - 1 / 2 ^ 96 ≤ SGc := by linarith
  have hShi : SGc ≤ 1 + 1 / 2 ^ 100 + 1 / 2 ^ 49 := by linarith
  have hSpos : (0 : ℝ) < SGc := by linarith
  have hlam_eq : lam = (1 - Se + Sr) / SGc := by rw [eq_div_iff hSpos.ne']; linarith
  have hlam1 : |lam - 1| ≤ 1 / 2 ^ 46 := by
    have e1 : lam - 1 = ((1 - Se + Sr) - SGc) / SGc := by rw [hlam_eq]; field_simp
    rw [e1, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
    have : |(1 - Se + Sr) - SGc| ≤ 1 / 2 ^ 90 + 1 / 2 ^ 96 + 1 / 2 ^ 49 + 2 / 2 ^ 96 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (1 / 2 ^ 90 + 1 / 2 ^ 96 + 1 / 2 ^ 49 + 2 / 2 ^ 96 : ℝ) ≤ 1 / 2 ^ 46 * (1 / 2) := by norm_num
    have h3 : 1 / 2 ^ 46 * (1 / 2) ≤ 1 / 2 ^ 46 * SGc := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlam1
  have hlam0 : 0 ≤ lam := by linarith
  have hT' : Tps ≤ 4 / 2 ^ 96 := by
    have : lam * zeta ≤ 3 * (1 / 2 ^ 96) := mul_le_mul (by linarith) hz hz0 (by norm_num)
    linarith
  have hlx : |lam * x| ≤ 2 / 2 ^ 49 := by
    rw [abs_mul, abs_of_nonneg hlam0]
    have : lam * |x| ≤ 2 * (1 / 2 ^ 49) := mul_le_mul (by linarith) hxa (abs_nonneg x) (by norm_num)
    linarith
  obtain ⟨hlxl, hlxu⟩ := abs_le.1 hlx
  refine ⟨hxa, hlam1, ?_, ?_⟩
  · have key : lam * Z * DW = 1 + Tps - Se - lam * x := by rw [hSPo] at hR; linarith
    have hDWp : (0 : ℝ) < DW := by linarith
    have e1 : lam * Z - 1 = ((1 + Tps - Se - lam * x) - DW) / DW := by
      rw [← key]; field_simp
    rw [e1, abs_div, abs_of_pos hDWp, div_le_iff₀ hDWp]
    have : |(1 + Tps - Se - lam * x) - DW| ≤ 1 / 2 ^ 96 + 4 / 2 ^ 96 + 1 / 2 ^ 90 + 2 / 2 ^ 49 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : (1 / 2 ^ 96 + 4 / 2 ^ 96 + 1 / 2 ^ 90 + 2 / 2 ^ 49 : ℝ) ≤ 1 / 2 ^ 46 * (1 - 1 / 2 ^ 96) := by norm_num
    have h3 : 1 / 2 ^ 46 * (1 - 1 / 2 ^ 96) ≤ 1 / 2 ^ 46 * DW := mul_le_mul_of_nonneg_left hDW (by positivity)
    linarith
  · rw [abs_le]; constructor <;> linarith

theorem num_key (chi Q : ℝ) (hchi0 : 0 ≤ chi) (hQ : Q ≤ (1 + 1 / 2 ^ 100) * (1 + 1 / 2 ^ 23) * (1 / 2 ^ 122)) :
    1.0022 * ((1 + 1 / 2 ^ 8) * ((1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132) + 257 * Q) ≤ 1.007 * chi + 2 / 2 ^ 114 := by
  have c1 : (1.0022 : ℝ) * ((1 + 1 / 2 ^ 8) * (1 + 1 / 2 ^ 46) ^ 2) ≤ 1.007 := by norm_num
  have c2 : (1.0022 : ℝ) * (1 + 1 / 2 ^ 8) * (1 / 2 ^ 132) + (1.0022 * 257) * ((1 + 1 / 2 ^ 100) *
      (1 + 1 / 2 ^ 23) * (1 / 2 ^ 122)) ≤ 2 / 2 ^ 114 := by norm_num
  have e : 1.0022 * ((1 + 1 / 2 ^ 8) * ((1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132) + 257 * Q) =
      (1.0022 * ((1 + 1 / 2 ^ 8) * (1 + 1 / 2 ^ 46) ^ 2)) * chi + 1.0022 * (1 + 1 / 2 ^ 8) * (1 / 2 ^ 132) +
        (1.0022 * 257) * Q := by ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_right c1 hchi0
  have h2 := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1.0022 * 257)
  linarith

theorem num_final (n chi rS zeta zN eps L T : ℝ) (hn : 1022 ≤ n) (hrS0 : 0 ≤ rS) (hz0 : 0 ≤ zeta)
    (hzN0 : 0 ≤ zN) (hL : 1.0022 * L ≤ 1.007 * chi + 2 / 2 ^ 114) (hT : T ≤ rS + (1 + 1 / 2 ^ 46) * zeta)
    (heps : (n + 2) / 2 * 1.007 * chi + (n + 2) / 2 ^ 114 + 1.001 * (rS + 1.0001 * zeta + zN) ≤ eps) :
    (n + 2) * (n + 1) / 2 * 1.0022 * L + (n + 2) * T + (n + 1) * zN ≤ (n + 1) * eps := by
  have hp : (0 : ℝ) ≤ (n + 2) * (n + 1) / 2 := by nlinarith
  have a1 : (n + 2) * (n + 1) / 2 * 1.0022 * L ≤ (n + 2) * (n + 1) / 2 * (1.007 * chi + 2 / 2 ^ 114) := by
    have : (n + 2) * (n + 1) / 2 * 1.0022 * L = (n + 2) * (n + 1) / 2 * (1.0022 * L) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hL hp
  have a2 : (n + 2) * T ≤ (n + 2) * (rS + (1 + 1 / 2 ^ 46) * zeta) := mul_le_mul_of_nonneg_left hT (by linarith)
  have k1 : 0 ≤ (0.001 * n - 0.999) * rS := mul_nonneg (by linarith) hrS0
  have kc : 0 ≤ 1.001 * 1.0001 * (n + 1) - (1 + 1 / 2 ^ 46) * (n + 2) := by
    have : (1 + 1 / 2 ^ 46 : ℝ) ≤ 1.0000001 := by norm_num
    nlinarith
  have k2 : 0 ≤ (1.001 * 1.0001 * (n + 1) - (1 + 1 / 2 ^ 46) * (n + 2)) * zeta := mul_nonneg kc hz0
  have k3 : 0 ≤ 0.001 * (n + 1) * zN := mul_nonneg (by linarith) hzN0
  have a4 := mul_le_mul_of_nonneg_left heps (by linarith : (0 : ℝ) ≤ n + 1)
  have e1 : (n + 2) * (n + 1) / 2 * (1.007 * chi + 2 / 2 ^ 114) + (n + 1) * (1.001 * (rS + 1.0001 * zeta + zN)) =
      (n + 1) * ((n + 2) / 2 * 1.007 * chi + (n + 2) / 2 ^ 114 + 1.001 * (rS + 1.0001 * zeta + zN)) := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
theorem abs_close (N : ℕ) (hN1 : 1022 ≤ N) (hN2 : N ≤ 16382)
    (Wn Gc Gr : Finset ℤ) (Δ : ℤ) (K P Po gNf F w e r : ℤ → ℝ)
    (lam Z chi db zN zeta eE eS rS eps : ℝ)
    (hK0 : ∀ z, 0 ≤ K z)
    (hKr : ∀ g ∈ Gr, ∑ y ∈ Wn, K (y - Δ * g) ≤ 1)
    (hKc : ∀ g ∈ Gc, ∑ y ∈ Wn, K (y - Δ * g) = 1)
    (hGc : Gc ⊆ Gr)
    (hF : ∀ g ∈ Gr, 0 < F g)
    (hPo : ∀ y ∈ Wn, Po y = ∑ g ∈ Gr, F g * K (y - Δ * g))
    (hP : ∀ y ∈ Wn, P y = ∑ g ∈ Gc, w g * K (y - Δ * g))
    (hP0 : ∀ y, 0 ≤ P y) (hPW : ∀ y ∉ Wn, P y = 0) (hPs : ∑ y ∈ Wn, P y = 1)
    (hw : ∀ g ∈ Gc, w g = lam * F g + e g - r g)
    (hr : ∀ g ∈ Gc, 0 ≤ r g)
    (hwup : ∀ g ∈ Gc, w g ≤ lam * F g + F g / 2 ^ 84)
    (he : ∀ g ∈ Gc, |e g| ≤ F g / 2 ^ 26)
    (he2 : ∑ g ∈ Gc, e g ^ 2 / F g ≤ eE)
    (he1 : ∑ g ∈ Gc, |e g| ≤ eS)
    (hrS : ∑ g ∈ Gc, r g ≤ rS)
    (hz : ∑ g ∈ Gr \ Gc, F g ≤ zeta)
    (hgN : ∀ y, 0 < gNf y)
    (hc1 : ∀ y ∈ Wn, |Po y - gNf y| ≤ db * gNf y)
    (hc2 : ∑ y ∈ Wn, (Po y - gNf y) ^ 2 / gNf y ≤ chi)
    (hZ1 : 1 ≤ Z) (hZ2 : Z ≤ 1 + 1 / 2 ^ 100)
    (hDW : ∑ y ∈ Wn, gNf y / Z ≤ 1) (hzN : 1 - ∑ y ∈ Wn, gNf y / Z ≤ zN)
    (hchi : chi ≤ 1 / 2 ^ 100) (hdb0 : 0 ≤ db) (hdb : db ≤ 1 / 2 ^ 23 - 1 / 2 ^ 30)
    (heE : eE ≤ 1 / 2 ^ 122) (heS : eS ≤ 1 / 2 ^ 90) (hrS' : rS ≤ 1 / 2 ^ 96)
    (hzeta : zeta ≤ 1 / 2 ^ 96) (hzN' : zN ≤ 1 / 2 ^ 96)
    (heps : ((N + 2 : ℕ) : ℝ) / 2 * 1.007 * chi + ((N + 2 : ℕ) : ℝ) / 2 ^ 114 +
      1.001 * (rS + 1.0001 * zeta + zN) ≤ eps) :
    Sa ((N + 2 : ℕ) : ℝ) P (fun y => gNf y / Z) ≤ ENNReal.ofReal (Real.exp ((((N + 2 : ℕ) : ℝ) - 1) * eps)) ∧
    ∀ y, P y ≤ (1 + 1 / 2 ^ 23) * (gNf y / Z) := by
  classical
  have hZ0 : 0 < Z := by linarith
  have hDpos : ∀ y, 0 < gNf y / Z := fun y => div_pos (hgN y) hZ0
  have hchi0 : 0 ≤ chi :=
    le_trans (Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hgN y).le) hc2
  have hF0 : ∀ g ∈ Gr, 0 ≤ F g := fun g hg => (hF g hg).le
  have hFc : ∀ g ∈ Gc, 0 < F g := fun g hg => hF g (hGc hg)
  have sumP : ∑ y ∈ Wn, P y = ∑ g ∈ Gc, w g := by
    rw [Finset.sum_congr rfl hP, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.mul_sum, hKc g hg, mul_one]
  set SGc := ∑ g ∈ Gc, F g with hSGc
  set Se := ∑ g ∈ Gc, e g with hSe
  set Sr := ∑ g ∈ Gc, r g with hSr
  have hlamS : lam * SGc = 1 - Se + Sr := by
    have : ∑ g ∈ Gc, w g = lam * SGc + Se - Sr := by
      rw [Finset.sum_congr rfl hw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [sumP, hPs]
  set Rest := ∑ g ∈ Gr \ Gc, F g * ∑ y ∈ Wn, K (y - Δ * g) with hRest
  have hRest0 : 0 ≤ Rest := Finset.sum_nonneg fun g hg =>
    mul_nonneg (hF0 g (Finset.sdiff_subset hg)) (Finset.sum_nonneg fun y _ => hK0 _)
  have hRest1 : Rest ≤ zeta := by
    refine le_trans (Finset.sum_le_sum fun g hg => ?_) hz
    have := hKr g (Finset.sdiff_subset hg)
    have := hF0 g (Finset.sdiff_subset hg)
    nlinarith
  set SPo := ∑ y ∈ Wn, Po y with hSPo
  have sumPo : SPo = SGc + Rest := by
    rw [hSPo, Finset.sum_congr rfl hPo, Finset.sum_comm, ← Finset.sum_sdiff hGc, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.mul_sum, hKc g hg, mul_one]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mul_sum]
  set DW := ∑ y ∈ Wn, gNf y / Z with hDWdef
  set x := ∑ y ∈ Wn, (Po y - gNf y) with hxdef
  have hSPoZ : SPo = Z * DW + x := by
    rw [hxdef, Finset.sum_sub_distrib, hDWdef, Finset.mul_sum]
    have : ∀ y ∈ Wn, Z * (gNf y / Z) = gNf y := fun y _ => by field_simp
    rw [Finset.sum_congr rfl this]; ring
  have hx : x ^ 2 ≤ Z * chi := by
    have h1 := cs_sum Wn (fun y => Po y - gNf y) gNf (fun y _ => hgN y)
    have h2 : ∑ y ∈ Wn, gNf y = Z * DW := by
      rw [hDWdef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by field_simp
    rw [h2] at h1
    have h3 : Z * DW ≤ Z := by nlinarith
    have h4 : 0 ≤ ∑ y ∈ Wn, (Po y - gNf y) ^ 2 / gNf y :=
      Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hgN y).le
    calc x ^ 2 ≤ Z * DW * ∑ y ∈ Wn, (Po y - gNf y) ^ 2 / gNf y := h1
      _ ≤ Z * chi := by nlinarith
  set E : ℤ → ℝ := fun y => ∑ g ∈ Gc, e g * K (y - Δ * g) with hEdef
  set Tp : ℤ → ℝ := fun y => ∑ g ∈ Gc, r g * K (y - Δ * g) + lam * ∑ g ∈ Gr \ Gc, F g * K (y - Δ * g)
    with hTpdef
  have hPR : ∀ y ∈ Wn, P y = lam * Po y + E y - Tp y := by
    intro y hy
    rw [hP y hy, hPo y hy, hEdef, hTpdef]
    simp only
    rw [← Finset.sum_sdiff hGc]
    have : ∑ g ∈ Gc, w g * K (y - Δ * g) =
        ∑ g ∈ Gc, (lam * (F g * K (y - Δ * g)) + e g * K (y - Δ * g) - r g * K (y - Δ * g)) :=
      Finset.sum_congr rfl fun g hg => by rw [hw g hg]; ring
    rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    ring
  have sumE : ∑ y ∈ Wn, E y = Se := by
    rw [hEdef]; simp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.mul_sum, hKc g hg, mul_one]
  set Tps := ∑ y ∈ Wn, Tp y with hTps
  have sumTp : Tps = Sr + lam * Rest := by
    rw [hTps, hTpdef]; simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := Wn)]
    congr 1
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [← Finset.mul_sum, hKc g hg, mul_one]
    · rw [hRest]; congr 1
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.mul_sum]
  have hRsum : lam * SPo + Se = 1 + Tps := by
    have : ∑ y ∈ Wn, P y = ∑ y ∈ Wn, (lam * Po y + E y - Tp y) := Finset.sum_congr rfl hPR
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sumE, hPs] at this
    rw [hSPo]; linarith
  have hSGc0 : 0 ≤ SGc := Finset.sum_nonneg fun g hg => (hFc g hg).le
  have hSe1 : |Se| ≤ 1 / 2 ^ 90 := by
    have := Finset.abs_sum_le_sum_abs e Gc
    linarith
  have hSr0 : 0 ≤ Sr := Finset.sum_nonneg hr
  have hlam0 : 0 ≤ lam := by
    by_contra hc
    have h1 : lam * SGc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hc)) hSGc0
    have := abs_le.1 hSe1
    linarith
  have hTp0y : ∀ y, 0 ≤ Tp y := fun y => add_nonneg
    (Finset.sum_nonneg fun g hg => mul_nonneg (hr g hg) (hK0 _))
    (mul_nonneg hlam0 (Finset.sum_nonneg fun g hg => mul_nonneg (hF0 g (Finset.sdiff_subset hg)) (hK0 _)))
  have hTps0 : 0 ≤ Tps := Finset.sum_nonneg fun y _ => hTp0y y
  have hTps1 : Tps ≤ Sr + lam * zeta := by rw [sumTp]; nlinarith
  obtain ⟨hxa, hlam1, heta, hs1⟩ := lam_eta lam Z DW SGc SPo x Se Sr zeta zN chi Tps hlamS
    (by rw [sumPo]; linarith) (by rw [sumPo]; linarith) hSPoZ hx hZ1 hZ2 hDW (by rw [hDWdef]; linarith)
    hchi hchi0 hSe1 hSr0 (le_trans hrS hrS') (le_trans hRest0 hRest1) hzeta hzN' hRsum hTps0 hTps1
  have heta' := abs_le.1 heta
  have hlam' := abs_le.1 hlam1
  have hs1' := abs_le.1 hs1
  set D : ℤ → ℝ := fun y => gNf y / Z with hDdef
  have hPo0 : ∀ y ∈ Wn, 0 ≤ Po y := fun y hy => by
    rw [hPo y hy]; exact Finset.sum_nonneg fun g hg => mul_nonneg (hF0 g hg) (hK0 _)
  have hFK : ∀ y ∈ Wn, ∑ g ∈ Gc, F g * K (y - Δ * g) ≤ Po y := fun y hy => by
    rw [hPo y hy]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGc fun g hg _ => mul_nonneg (hF0 g hg) (hK0 _)
  have hEabs : ∀ y ∈ Wn, |E y| ≤ Po y / 2 ^ 26 := fun y hy => by
    rw [hEdef]; simp only
    calc |∑ g ∈ Gc, e g * K (y - Δ * g)| ≤ ∑ g ∈ Gc, |e g * K (y - Δ * g)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Gc, F g / 2 ^ 26 * K (y - Δ * g) := Finset.sum_le_sum fun g hg => by
          rw [abs_mul, abs_of_nonneg (hK0 _)]; exact mul_le_mul_of_nonneg_right (he g hg) (hK0 _)
      _ = (∑ g ∈ Gc, F g * K (y - Δ * g)) / 2 ^ 26 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun g _ => by ring
      _ ≤ Po y / 2 ^ 26 := by gcongr; exact hFK y hy
  have hPup : ∀ y ∈ Wn, P y ≤ (lam + 1 / 2 ^ 84) * Po y := fun y hy => by
    rw [hP y hy]
    calc ∑ g ∈ Gc, w g * K (y - Δ * g) ≤ ∑ g ∈ Gc, (lam + 1 / 2 ^ 84) * (F g * K (y - Δ * g)) :=
          Finset.sum_le_sum fun g hg => by
            have h1 := hwup g hg
            have hk := hK0 (y - Δ * g)
            have : w g * K (y - Δ * g) ≤ (lam * F g + F g / 2 ^ 84) * K (y - Δ * g) :=
              mul_le_mul_of_nonneg_right h1 hk
            linarith
      _ = (lam + 1 / 2 ^ 84) * ∑ g ∈ Gc, F g * K (y - Δ * g) := by rw [Finset.mul_sum]
      _ ≤ (lam + 1 / 2 ^ 84) * Po y := mul_le_mul_of_nonneg_left (hFK y hy) (by positivity)
  have hPoup : ∀ y ∈ Wn, Po y ≤ (1 + db) * gNf y := fun y hy => by
    have := abs_le.1 (hc1 y hy); linarith
  have hZD : ∀ y, gNf y = Z * D y := fun y => by rw [hDdef]; field_simp
  have hpt : ∀ y, P y ≤ (1 + 1 / 2 ^ 23) * D y := by
    intro y
    by_cases hy : y ∈ Wn
    · have hc : (lam * Z + Z / 2 ^ 84) * (1 + db) ≤ 1 + 1 / 2 ^ 23 := by
        have h1 : lam * Z + Z / 2 ^ 84 ≤ 1 + 1 / 2 ^ 46 + (1 + 1 / 2 ^ 100) / 2 ^ 84 := by
          have : Z / 2 ^ 84 ≤ (1 + 1 / 2 ^ 100) / 2 ^ 84 := by gcongr
          linarith
        have h2 : 0 ≤ lam * Z + Z / 2 ^ 84 := by positivity
        calc (lam * Z + Z / 2 ^ 84) * (1 + db)
            ≤ (1 + 1 / 2 ^ 46 + (1 + 1 / 2 ^ 100) / 2 ^ 84) * (1 + (1 / 2 ^ 23 - 1 / 2 ^ 30)) :=
              mul_le_mul h1 (by linarith) (by linarith) (by positivity)
          _ ≤ 1 + 1 / 2 ^ 23 := by norm_num
      calc P y ≤ (lam + 1 / 2 ^ 84) * Po y := hPup y hy
        _ ≤ (lam + 1 / 2 ^ 84) * ((1 + db) * gNf y) := mul_le_mul_of_nonneg_left (hPoup y hy) (by positivity)
        _ = ((lam * Z + Z / 2 ^ 84) * (1 + db)) * D y := by rw [hZD y]; ring
        _ ≤ (1 + 1 / 2 ^ 23) * D y := mul_le_mul_of_nonneg_right hc (hDpos y).le
    · rw [hPW y hy]; exact mul_nonneg (by norm_num) (hDpos y).le
  set R : ℤ → ℝ := fun y => lam * Po y + E y with hRdef
  have hRP : ∀ y ∈ Wn, P y = R y - Tp y := fun y hy => by rw [hRdef, hPR y hy]
  have hTpR : ∀ y ∈ Wn, Tp y ≤ R y := fun y hy => by have := hRP y hy; have := hP0 y; linarith
  set β : ℝ := 1.118 / 2 ^ 23 with hβ
  have hRup : ∀ y ∈ Wn, R y ≤ (1 + β) * D y := fun y hy => by
    have hE := (abs_le.1 (hEabs y hy)).2
    have hc : (lam * Z + Z / 2 ^ 26) * (1 + db) ≤ 1 + β := by
      have h1 : lam * Z + Z / 2 ^ 26 ≤ 1 + 1 / 2 ^ 46 + (1 + 1 / 2 ^ 100) / 2 ^ 26 := by
        have : Z / 2 ^ 26 ≤ (1 + 1 / 2 ^ 100) / 2 ^ 26 := by gcongr
        linarith
      have h2 : 0 ≤ lam * Z + Z / 2 ^ 26 := by positivity
      calc (lam * Z + Z / 2 ^ 26) * (1 + db)
          ≤ (1 + 1 / 2 ^ 46 + (1 + 1 / 2 ^ 100) / 2 ^ 26) * (1 + (1 / 2 ^ 23 - 1 / 2 ^ 30)) :=
            mul_le_mul h1 (by linarith) (by linarith) (by positivity)
        _ ≤ 1 + β := by rw [hβ]; norm_num
    have hRy : R y = lam * Po y + E y := by rw [hRdef]
    calc R y = lam * Po y + E y := hRy
      _ ≤ (lam + 1 / 2 ^ 26) * Po y := by linarith
      _ ≤ (lam + 1 / 2 ^ 26) * ((1 + db) * gNf y) := mul_le_mul_of_nonneg_left (hPoup y hy) (by positivity)
      _ = ((lam * Z + Z / 2 ^ 26) * (1 + db)) * D y := by rw [hZD y]; ring
      _ ≤ (1 + β) * D y := mul_le_mul_of_nonneg_right hc (hDpos y).le
  have hL2y : ∀ y ∈ Wn, (R y - D y) ^ 2 / D y ≤
      (1 + 1 / 2 ^ 8) * ((lam * Po y - D y) ^ 2 / D y) + 257 * (E y ^ 2 / D y) := fun y hy => by
    have h := sq_add_le (a := lam * Po y - D y) (b := E y) (t := 1 / 2 ^ 8) (by positivity)
    have hRy : R y - D y = (lam * Po y - D y) + E y := by rw [hRdef]; ring
    rw [hRy]
    have h257 : (1 + 1 / (1 / 2 ^ 8 : ℝ)) = 257 := by norm_num
    rw [h257] at h
    have hD := hDpos y
    calc ((lam * Po y - D y) + E y) ^ 2 / D y
        ≤ ((1 + 1 / 2 ^ 8) * (lam * Po y - D y) ^ 2 + 257 * E y ^ 2) / D y := by gcongr
      _ = (1 + 1 / 2 ^ 8) * ((lam * Po y - D y) ^ 2 / D y) + 257 * (E y ^ 2 / D y) := by ring
  set C := ∑ y ∈ Wn, (Po y - gNf y) ^ 2 / gNf y with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hgN y).le
  set u := lam * Z with hu
  have hid : ∀ y ∈ Wn, (lam * Po y - D y) ^ 2 / D y = u ^ 2 / Z * ((Po y - gNf y) ^ 2 / gNf y) +
      2 * u * (u - 1) / Z * (Po y - gNf y) + (u - 1) ^ 2 * D y := fun y _ => by
    have hg := (hgN y).ne'
    rw [hu, hDdef]; field_simp; ring
  have hA : ∑ y ∈ Wn, (lam * Po y - D y) ^ 2 / D y ≤ (1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132 := by
    rw [Finset.sum_congr rfl hid, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hCdef]
    have hx' : ∑ y ∈ Wn, (Po y - gNf y) = x := by rw [hxdef]
    have hDW' : ∑ y ∈ Wn, D y = DW := by rw [hDWdef]
    rw [hx', hDW']
    have hux : 2 * u * (u - 1) / Z * x = 2 * (u - 1) * (lam * x) := by rw [hu]; field_simp
    have hlx : lam * x = 1 + Tps - Se - u * DW := by rw [hu]; rw [hSPoZ] at hRsum; linarith
    rw [hux, hlx]
    have hDW0 : 0 ≤ DW := Finset.sum_nonneg fun y _ => (hDpos y).le
    have e1 : 2 * (u - 1) * (1 + Tps - Se - u * DW) + (u - 1) ^ 2 * DW =
        2 * (u - 1) * (1 + Tps - Se - DW) - (u - 1) ^ 2 * DW := by ring
    have h1 : u ^ 2 / Z * C ≤ (1 + 1 / 2 ^ 46) ^ 2 * chi := by
      have hu2 : u ^ 2 ≤ (1 + 1 / 2 ^ 46) ^ 2 := by
        have : |u| ≤ 1 + 1 / 2 ^ 46 := by
          rw [abs_le]; constructor <;> linarith
        exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
      have hZC : C / Z ≤ chi := by
        rw [div_le_iff₀ hZ0]; nlinarith
      calc u ^ 2 / Z * C = u ^ 2 * (C / Z) := by ring
        _ ≤ (1 + 1 / 2 ^ 46) ^ 2 * chi := mul_le_mul hu2 hZC (div_nonneg hC0 hZ0.le) (by positivity)
    have h2 : 2 * (u - 1) * (1 + Tps - Se - DW) ≤ 1 / 2 ^ 132 := by
      have : |2 * (u - 1) * (1 + Tps - Se - DW)| ≤ 2 * (1 / 2 ^ 46) * (1 / 2 ^ 87) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left heta (by norm_num)) hs1 (abs_nonneg _) (by positivity)
      have h3 : 2 * (1 / 2 ^ 46 : ℝ) * (1 / 2 ^ 87) = 1 / 2 ^ 132 := by norm_num
      linarith [(abs_le.1 this).2]
    have h4 : 0 ≤ (u - 1) ^ 2 * DW := mul_nonneg (sq_nonneg _) hDW0
    linarith
  set Q : ℤ → ℝ := fun y => ∑ g ∈ Gc, e g ^ 2 / F g * K (y - Δ * g) with hQdef
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => Finset.sum_nonneg fun g hg =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hFc g hg).le) (hK0 _)
  have hEy : ∀ y ∈ Wn, E y ^ 2 / D y ≤ Z * (1 + db) * Q y := fun y hy => by
    have h1 := cs_cells Gc e F (fun g => K (y - Δ * g)) hFc (fun g _ => hK0 _)
    have h2 : E y ^ 2 ≤ Q y * Po y := by
      have hE' : E y = ∑ g ∈ Gc, e g * K (y - Δ * g) := by rw [hEdef]
      rw [hE']
      exact h1.trans (mul_le_mul_of_nonneg_left (hFK y hy) (hQ0 y))
    have hD := hDpos y
    rw [div_le_iff₀ hD]
    calc E y ^ 2 ≤ Q y * Po y := h2
      _ ≤ Q y * ((1 + db) * gNf y) := mul_le_mul_of_nonneg_left (hPoup y hy) (hQ0 y)
      _ = Z * (1 + db) * Q y * D y := by rw [hZD y]; ring
  have hQs : ∑ y ∈ Wn, Q y ≤ eE := by
    rw [hQdef]; simp only
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun g hg => ?_)) he2
    rw [← Finset.mul_sum, hKc g hg, mul_one]
  have hB : ∑ y ∈ Wn, E y ^ 2 / D y ≤ Z * (1 + db) * eE := by
    calc ∑ y ∈ Wn, E y ^ 2 / D y ≤ ∑ y ∈ Wn, Z * (1 + db) * Q y := Finset.sum_le_sum hEy
      _ = Z * (1 + db) * ∑ y ∈ Wn, Q y := by rw [Finset.mul_sum]
      _ ≤ Z * (1 + db) * eE := mul_le_mul_of_nonneg_left hQs (by positivity)
  have hL2 : ∑ y ∈ Wn, (R y - D y) ^ 2 / D y ≤
      (1 + 1 / 2 ^ 8) * ((1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132) + 257 * (Z * (1 + db) * eE) := by
    calc ∑ y ∈ Wn, (R y - D y) ^ 2 / D y
        ≤ ∑ y ∈ Wn, ((1 + 1 / 2 ^ 8) * ((lam * Po y - D y) ^ 2 / D y) + 257 * (E y ^ 2 / D y)) :=
          Finset.sum_le_sum hL2y
      _ = (1 + 1 / 2 ^ 8) * ∑ y ∈ Wn, (lam * Po y - D y) ^ 2 / D y + 257 * ∑ y ∈ Wn, E y ^ 2 / D y := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hpow : (1 + β) ^ N ≤ 1.0022 := by
    apply one_add_pow_le hβ0
    have : (N : ℝ) ≤ 16382 := by exact_mod_cast hN2
    rw [hβ]; nlinarith
  set ψ : ℤ → ℝ := fun y => ((N : ℝ) + 2) * ((N : ℝ) + 1) / 2 * 1.0022 * ((R y - D y) ^ 2 / D y) +
    ((N : ℝ) + 2) * Tp y with hψdef
  have hψ : ∀ y ∈ Wn, D y * psiN (N + 2) (P y / D y) ≤ ψ y := fun y hy => by
    have hD := hDpos y
    have hTp := hTp0y y
    have hR0 : 0 ≤ R y := le_trans hTp (hTpR y hy)
    have hu0 : 0 ≤ Tp y / D y := div_nonneg hTp hD.le
    have hur : Tp y / D y ≤ R y / D y := div_le_div_of_nonneg_right (hTpR y hy) hD.le
    have e1 : P y / D y = R y / D y - Tp y / D y := by rw [hRP y hy, sub_div]
    have h1 := psiN_sub_le (N + 2) hu0 hur
    have h2 := psiN_le_quad (div_nonneg hR0 hD.le) N
    have h3 : (max 1 (R y / D y)) ^ N ≤ 1.0022 := by
      refine le_trans (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) ?_ N) hpow
      refine max_le (by linarith) ?_
      rw [div_le_iff₀ hD]; exact hRup y hy
    have h4 : 0 ≤ (R y / D y - 1) ^ 2 := sq_nonneg _
    have h5 : (((N : ℝ) + 2) * ((N : ℝ) + 1) / 2) * (R y / D y - 1) ^ 2 * (max 1 (R y / D y)) ^ N ≤
        (((N : ℝ) + 2) * ((N : ℝ) + 1) / 2) * (R y / D y - 1) ^ 2 * 1.0022 :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity) h4)
    rw [e1]
    have hDne : D y ≠ 0 := hD.ne'
    have e2 : D y * ((((N : ℝ) + 2) * ((N : ℝ) + 1) / 2) * (R y / D y - 1) ^ 2 * 1.0022) =
        ((N : ℝ) + 2) * ((N : ℝ) + 1) / 2 * 1.0022 * ((R y - D y) ^ 2 / D y) := by
      have : R y / D y - 1 = (R y - D y) / D y := by field_simp
      rw [this, div_pow]; field_simp
    have e3 : D y * (((N + 2 : ℕ) : ℝ) * (Tp y / D y)) = ((N : ℝ) + 2) * Tp y := by
      rw [show ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 by push_cast; ring]; field_simp
    calc D y * psiN (N + 2) (R y / D y - Tp y / D y)
        ≤ D y * (psiN (N + 2) (R y / D y) + ((N + 2 : ℕ) : ℝ) * (Tp y / D y)) :=
          mul_le_mul_of_nonneg_left h1 hD.le
      _ ≤ D y * ((((N : ℝ) + 2) * ((N : ℝ) + 1) / 2) * (R y / D y - 1) ^ 2 * 1.0022 +
            ((N + 2 : ℕ) : ℝ) * (Tp y / D y)) := by
          gcongr; exact h2.trans h5
      _ = ψ y := by rw [mul_add, e2, e3]
  have hzN0 : 0 ≤ zN := le_trans (by linarith) hzN
  have hrS0 : 0 ≤ rS := le_trans hSr0 hrS
  have hzeta0 : 0 ≤ zeta := le_trans hRest0 hRest1
  refine ⟨sa_le N Wn P D hDpos hP0 hPW hPs ψ hψ zN hzN eps ?_, hpt⟩
  have hZdb : Z * (1 + db) * eE ≤ (1 + 1 / 2 ^ 100) * (1 + 1 / 2 ^ 23) * (1 / 2 ^ 122) := by
    have heE0 : 0 ≤ eE := le_trans (Finset.sum_nonneg fun g hg => div_nonneg (sq_nonneg _) (hFc g hg).le) he2
    have hdb1 : 1 + db ≤ 1 + 1 / 2 ^ 23 := by linarith only [hdb]
    have h1 : Z * (1 + db) ≤ (1 + 1 / 2 ^ 100) * (1 + 1 / 2 ^ 23) := mul_le_mul hZ2 hdb1 (by linarith only [hdb0]) (by norm_num)
    exact mul_le_mul h1 heE (by linarith only [heE0]) (by positivity)
  have hkey := num_key chi (Z * (1 + db) * eE) hchi0 hZdb
  have hT : Tps ≤ rS + (1 + 1 / 2 ^ 46) * zeta := by
    rw [sumTp]
    have : lam * Rest ≤ (1 + 1 / 2 ^ 46) * zeta :=
      mul_le_mul (by linarith only [hlam'.2]) hRest1 hRest0 (by positivity)
    linarith only [this, hrS]
  have hn : (1022 : ℝ) ≤ N := by exact_mod_cast hN1
  have heps' : ((N : ℝ) + 2) / 2 * 1.007 * chi + ((N : ℝ) + 2) / 2 ^ 114 + 1.001 * (rS + 1.0001 * zeta + zN) ≤ eps := by
    have := heps; push_cast at this; exact this
  have hfin := num_final (N : ℝ) chi rS zeta zN eps
    ((1 + 1 / 2 ^ 8) * ((1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132) + 257 * (Z * (1 + db) * eE)) Tps
    hn hrS0 hzeta0 hzN0 hkey hT heps'
  have hsum' : ∑ y ∈ Wn, ψ y ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1) / 2 * 1.0022 *
      ((1 + 1 / 2 ^ 8) * ((1 + 1 / 2 ^ 46) ^ 2 * chi + 1 / 2 ^ 132) + 257 * (Z * (1 + db) * eE)) +
      ((N : ℝ) + 2) * Tps := by
    rw [hψdef]; simp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hTps]
    have hp : (0 : ℝ) ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1) / 2 * 1.0022 := by positivity
    linarith only [mul_le_mul_of_nonneg_left hL2 hp]
  have hN1' : ((N : ℝ) + 1) = ((N : ℕ) : ℝ) + 1 := rfl
  linarith only [hsum', hfin]

end Rime.Lemmas.Sampler.S.Asm
