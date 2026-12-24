import QuantumEngine.RateStepEpochs
import QuantumEngine.KeyedBlocks
/-! Cut without undoing, and the entry. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section scalar
open Real Polynomial
theorem ampw_poly (p : ℝ[X]) {n : ℕ} (hn : p.natDegree < n) (c θ : ℝ) (g : ℕ) :
    ‖ampw (fun j => p.coeff j / c) n θ g‖ ^ 2 = ‖aeval (cis (2 * (θ - π * g / n))) p‖ ^ 2 / c ^ 2 := by
  have e2 : ampw (fun j => p.coeff j / c) n θ g = ((c⁻¹ : ℝ) : ℂ) * cis θ * aeval (cis (2 * (θ - π * g / n))) p := by
    rw [aeval_eq_sum_range' hn, ampw, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : cis ((2 * j + 1) * θ) * (root n ^ g) ^ j = cis θ * cis (2 * (θ - π * g / n)) ^ j := by
      simp only [root, cis_pow, ← cis_add]; congr 1; ring
    rw [mul_assoc, this, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul]; ring
  rw [e2]
  simp only [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
def dir (N1 : ℕ) : ℝ[X] := ∑ j ∈ range (N1 + 1), X ^ j
theorem dir_coeff (N1 j : ℕ) : (dir N1).coeff j = if j < N1 + 1 then 1 else 0 := by
  simp only [dir, finset_sum_coeff, coeff_X_pow, sum_ite_eq, Finset.mem_range]
theorem dir_deg (N1 : ℕ) : (dir N1).natDegree ≤ N1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by rw [dir_coeff, if_neg (by omega)]
/-- The normaliser of the window: the sum of squared coefficients of Chebyshev of degree N times the sum of N₁ + 1 powers; cdW divides by its square root. -/
def cdN (Δ : ℝ) (N N1 : ℕ) : ℝ := ∑ j ∈ range (N + N1 + 1), (chP (cos Δ)⁻¹ N * dir N1).coeff j ^ 2
def cdW (Δ : ℝ) (N N1 j : ℕ) : ℝ := (chP (cos Δ)⁻¹ N * dir N1).coeff j / √(cdN Δ N N1)
theorem cd_deg (β : ℝ) (N N1 : ℕ) : (chP β N * dir N1).natDegree ≤ N + N1 :=
  natDegree_mul_le.trans (add_le_add (chP_deg _ _) (dir_deg _))
theorem cdW_top (Δ : ℝ) {N N1 j : ℕ} (h : N + N1 < j) : cdW Δ N N1 j = 0 := by
  rw [cdW, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cd_deg _ _ _) h), zero_div]
variable {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ < π / 2) {N N1 : ℕ} (hN : N ≤ 8 * (N1 + 1))
include h0 h1 hN
theorem cdN_low : (N1 + 1) * exp (2 * N * Δ) / 36 ≤ cdN Δ N N1 := by
  have e := chP_cis (cos Δ)⁻¹ 0 N
  have e1 := aeval_eq_sum_range' (Nat.lt_succ_of_le (cd_deg (cos Δ)⁻¹ N N1)) (1 : ℂ)
  simp only [cis, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, cos_zero, mul_one, one_mul] at e
  rw [map_mul, e, show aeval (1 : ℂ) (dir N1) = N1 + 1 by simp [dir]] at e1
  simp only [one_pow, Complex.real_smul, mul_one] at e1
  have e' : (Chebyshev.T ℝ N).eval (cos Δ)⁻¹ * (N1 + 1) = ∑ j ∈ range (N + N1 + 1), (chP (cos Δ)⁻¹ N * dir N1).coeff j := by
    exact_mod_cast e1
  have cs := sq_sum_le_card_mul_sum_sq (s := range (N + N1 + 1)) (f := fun j => (chP (cos Δ)⁻¹ N * dir N1).coeff j)
  have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (T_peak h0 h1 N) 2) (sq_nonneg ((N1 : ℝ) + 1))
  rw [← e', card_range, ← cdN, mul_pow] at cs
  have c0 : 0 ≤ cdN Δ N N1 := sum_nonneg fun _ _ => sq_nonneg _
  have q := mul_le_mul_of_nonneg_right (show ((N + N1 + 1 : ℕ) : ℝ) ≤ 9 * (N1 + 1) by exact_mod_cast (by omega)) c0
  rw [show 2 * N * Δ = N * Δ + N * Δ by ring, exp_add]
  exact le_of_mul_le_mul_left (a := (N1 : ℝ) + 1) (by linarith) (by positivity)
theorem cdW_sq {n : ℕ} (hn : N + N1 < n) : ∑ j ∈ range n, cdW Δ N N1 j ^ 2 = 1 := by
  have p : 0 < cdN Δ N N1 := lt_of_lt_of_le (by positivity) (cdN_low h0 h1 hN)
  rw [← sum_subset (range_subset_range.2 hn) fun j _ hj => by rw [cdW_top _ (by simpa using hj)]; simp]
  simp only [cdW, div_pow, sq_sqrt p.le, ← sum_div]
  exact div_self p.ne'
theorem cd_far {n : ℕ} (hn : N + N1 < n) (n2 : 2 ≤ n) (θ : ℝ) (s : Finset ℕ) (hs : s ⊆ range n)
    (far : ∀ g ∈ s, |cos (θ - π * g / n)| ≤ cos Δ) : ∑ g ∈ s, ‖ampw (cdW Δ N N1) n θ g‖ ^ 2 ≤ n * (36 * exp (-(2 * N * Δ))) := by
  have c : 0 < cos Δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩
  have l := cdN_low h0 h1 hN
  have p : 0 < cdN Δ N N1 := lt_of_lt_of_le (by positivity) l
  have t : ∑ g ∈ range n, ‖ampw (fun j => (dir N1).coeff j / 1) n θ g‖ ^ 2 = n * (N1 + 1) := by
    simp only [ampw, parseval (root_prim n2) (cis_norm _), norm_mul, cis_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_one, dir_coeff]
    rw [← sum_subset (range_subset_range.2 (show N1 + 1 ≤ n by omega)) fun j _ hj => by
      rw [if_neg (by simpa using hj)]; simp, sum_congr rfl (g := fun _ => (1 : ℝ)) fun j hj => by
      rw [if_pos (Finset.mem_range.1 hj), one_pow]]
    simp
  refine (sum_le_sum (g := fun g => ‖ampw (fun j => (dir N1).coeff j / 1) n θ g‖ ^ 2 / cdN Δ N N1) fun g hg => ?_).trans ?_
  · have t := Chebyshev.abs_eval_T_real_le_one N (x := (cos Δ)⁻¹ * cos (θ - π * g / n)) (by
      rw [abs_mul, abs_of_pos (inv_pos.2 c), inv_mul_le_iff₀ c, mul_one]; exact far g hg)
    refine (ampw_poly _ (lt_of_le_of_lt (cd_deg _ _ _) hn) _ θ g).trans_le ?_
    rw [ampw_poly _ (lt_of_le_of_lt (dir_deg _) (by omega)), sq_sqrt p.le, map_mul, chP_cis, one_pow, div_one]
    simp only [norm_mul, norm_pow, cis_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) t)) p.le
  · rw [← sum_div, div_le_iff₀ p]
    refine ((sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _).trans_eq t).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left l (by positivity))) (Nat.cast_nonneg n)
    rw [exp_neg]; field_simp
omit h0 h1 hN in
/-- g1_low under the condition 4m²σ₁(1 − σ₁) ≥ 1, σ₁ ≤ σ. -/
theorem g1_low' {m : ℕ} {σ σ1 : ℝ} (h0 : σ1 ≤ σ) (h1 : σ ≤ 1) (h : 1 ≤ 4 * m ^ 2 * (σ1 * (1 - σ1))) : 1 / 4 ≤ g1 m σ * σ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases le_total (1 / 2) σ with l | l
  · exact g1_low h1 (by nlinarith [mul_le_mul l (show 1 ≤ (m : ℝ) ^ 2 by nlinarith) one_pos.le (by linarith)])
  have h2 := h.trans (mul_le_mul_of_nonneg_left (show σ1 * (1 - σ1) ≤ σ * (1 - σ) by nlinarith) (by positivity))
  have σ0 : 0 ≤ σ := by
    by_contra c; push Not at c
    nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℝ) ^ 2 by positivity) (show 0 ≤ -σ * (1 - σ) by nlinarith)]
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle σ0 h1
  have s0 : 0 ≤ sin (2 * θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have k : 1 ≤ m * sin (2 * θ) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [sin_two_mul, mul_pow, mul_pow, mul_pow, cos_sq']; linarith
  have s : 0 < sin (2 * θ) := s0.lt_of_ne fun e => by rw [← e] at k; norm_num at k
  have c := csum_closed m θ
  rw [g1_trig hm, le_sub_comm, div_le_iff₀ (by positivity)]
  by_contra q; push Not at q; nlinarith [sin_le_one (4 * m * θ)]
end scalar

open Classical
/-- The flagged share of the plane of eigenvalue σ. -/
def share (w : ℕ → ℝ) (θc : ℝ) (n : ℕ) (σ : ℝ) : ℝ := ∑ g ∈ range n, if Fl θc n g then pln σ (peC w n g σ) else 0
/-- The share with cdW at the mid angle: nonnegative, at least 1 − 36·exp(−N(θ2−θ1)) when σ ≤ sin²θ1, and at most 36·exp(−N(θ2−θ1)) when sin²θ2 ≤ σ. -/
theorem share_spec {θ1 θ2 : ℝ} (h0 : 0 ≤ θ1) (h12 : θ1 ≤ θ2) (h2 : θ2 ≤ Real.pi / 2) {N N1 n : ℕ} (hN : N ≤ 8 * (N1 + 1))
    (hn : N + N1 < n) (n2 : 2 ≤ n) {σ : ℝ} (s0 : 0 ≤ σ) (s1 : σ ≤ 1) :
    0 ≤ share (cdW ((θ2 - θ1) / 2) N N1) ((θ1 + θ2) / 2) n σ ∧
    (σ ≤ Real.sin θ1 ^ 2 → 1 - 36 * Real.exp (-(N * (θ2 - θ1))) ≤ share (cdW ((θ2 - θ1) / 2) N N1) ((θ1 + θ2) / 2) n σ) ∧
    (Real.sin θ2 ^ 2 ≤ σ → share (cdW ((θ2 - θ1) / 2) N N1) ((θ1 + θ2) / 2) n σ ≤ 36 * Real.exp (-(N * (θ2 - θ1)))) := by
  have p := Real.pi_pos
  have n0 : (0 : ℝ) < n := by positivity
  have d0 : 0 ≤ (θ2 - θ1) / 2 := by linarith
  have d1 : (θ2 - θ1) / 2 < Real.pi / 2 := by linarith
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle s0 s1
  have far : ∀ s ⊆ range n, (∀ g ∈ s,
      (θ + (θ2 - θ1) / 2 ≤ (θ1 + θ2) / 2 ∧ Real.sin ((θ1 + θ2) / 2) ^ 2 ≤ Real.sin (Real.pi * g / n) ^ 2) ∨
      ((θ1 + θ2) / 2 + (θ2 - θ1) / 2 ≤ θ ∧ Real.sin (Real.pi * g / n) ^ 2 ≤ Real.sin ((θ1 + θ2) / 2) ^ 2)) →
      ∑ g ∈ s, pln (Real.sin θ ^ 2) (peC (cdW ((θ2 - θ1) / 2) N N1) n g (Real.sin θ ^ 2))
        ≤ 36 * Real.exp (-(N * (θ2 - θ1))) := fun s hs h => by
    have b1 := cd_far d0 d1 hN hn n2 θ s hs fun g hg => cos_far t0 t1 (by linarith) (by linarith) d0 (h g hg)
    have b2 := cd_far d0 d1 hN hn n2 (-θ) s hs fun g hg => by
      rw [← Real.cos_neg, show -(-θ - Real.pi * g / n) = θ - -(Real.pi * g / n) by ring]
      exact cos_far (θc := (θ1 + θ2) / 2) t0 t1 (by linarith) (by linarith) d0 (by rw [Real.sin_neg, neg_sq]; exact h g hg)
    rw [show 2 * (N : ℝ) * ((θ2 - θ1) / 2) = N * (θ2 - θ1) by ring] at b1 b2
    simp only [pln_pe, ← sum_div, sum_add_distrib]
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [share, ← sum_filter]
  refine ⟨sum_nonneg fun g _ => by rw [pln_pe]; positivity, fun h => ?_, fun h => far _ (filter_subset _ _) fun g hg =>
    Or.inr ⟨by linarith [angle_le (by linarith) h2 t0 t1 h], (mem_filter.1 hg).2⟩⟩
  have a := far ((range n).filter fun g => ¬ Fl ((θ1 + θ2) / 2) n g) (filter_subset _ _) fun g hg =>
    Or.inl ⟨by linarith [angle_le t0 t1 h0 (by linarith) h], (not_le.1 (mem_filter.1 hg).2).le⟩
  have b := pln_tot n2 (cdW_sq d0 d1 hN hn) θ
  rw [← sum_filter_add_sum_filter_not _ (Fl ((θ1 + θ2) / 2) n)] at b
  linarith

/-- Parameters of the entry: the cut between e₁ = e + e₀ and e₂, the tries, and one Dephase. -/
structure EU where
  (e e2 lam θ1 θ2 δ η : ℝ)
  (N N1 n m C nD : ℕ)
structure EU.Hyp (Q : EU) (P : UP) : Prop where
  e0 : 0 < Q.e
  lam : 0 < Q.lam
  θ0 : 0 ≤ Q.θ1
  θ12 : Q.θ1 ≤ Q.θ2
  θ2 : Q.θ2 ≤ Real.pi / 2
  e1 : Q.e + P.e0 ≤ P.ν * Real.sin Q.θ1 ^ 2
  e2 : P.ν * Real.sin Q.θ2 ^ 2 ≤ Q.e2
  dir : Q.N ≤ 8 * (Q.N1 + 1)
  len : Q.N + Q.N1 < Q.n
  two : 2 ≤ Q.n
  err : 36 * Real.exp (-(Q.N * (Q.θ2 - Q.θ1))) ≤ Q.δ
  δ1 : Q.δ ≤ 1
  m0 : 0 < Q.m
  deph : DPar P.ν P.e0 Q.η Q.nD P.n'
namespace EU
variable (Q : EU) (P : UP) (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F) (ψ : E) (rest : G)
def est : E →ₗ[ℂ] Reg (Fin Q.n) F := pe ι Y (cdW ((Q.θ2 - Q.θ1) / 2) Q.N Q.N1) Q.n
def kept : E →ₗ[ℂ] Reg (Fin Q.n) F := flag ((Q.θ1 + Q.θ2) / 2) Q.n ∘ₗ Q.est ι Y
/-- Measure the register of Cut and run Dephase. -/
def back : Prog (Reg (Fin Q.n) F) E Unit := (Prog.meas (fun _ : Fin Q.n => ()) QuantumRewinding.cmp).bind fun _ =>
  (dph ι Y P.ν Q.nD P.n' P.R).bind fun _ => Prog.one () 1
/-- Amp towards the flag. -/
def amp : Prog ℂ (Reg (Fin Q.n) F) Unit := ampP (pr (Q.est ι Y ψ) rest) (pin ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n) Q.m Q.C
variable {Q P ι Y ψ rest} (h : Q.Hyp P) (hι : ι† ∘ₗ ι = 1) (hY : Proj Y)
theorem κ_piso : PIso ((pin : Reg (Fin Q.n) F →ₗ[ℂ] Pr (Reg (Fin Q.n) F) G) ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n) :=
  piso_of (Θ := flag ((Q.θ1 + Q.θ2) / 2) Q.n) (gram_eq (flag_proj _ _) fun x => by
    show ‖pr (flag ((Q.θ1 + Q.θ2) / 2) Q.n x) (0 : G)‖ ^ 2 = _
    simp [pr_norm]) (by rw [comp_assoc]; exact congrArg _ (flag_proj _ _).idem)
theorem κ_adj : (pin ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n)† (pr (Q.est ι Y ψ) rest) = Q.kept ι Y ψ := by
  rw [adjoint_comp, comp_apply, pin_adj, sym_adj (flag_proj _ _).sym]; rfl
include hι hY
theorem kept_fn : IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => (share (cdW ((Q.θ2 - Q.θ1) / 2) Q.N Q.N1) ((Q.θ1 + Q.θ2) / 2) Q.n σ : ℝ))
    ((Q.est ι Y)† ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n ∘ₗ Q.est ι Y) := pe_fn hι hY _ _ (Fl ((Q.θ1 + Q.θ2) / 2) Q.n)
include h
theorem est_norm (x : E) : ‖Q.est ι Y x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← ev_gram', est, pe_iso hι hY h.two (cdW_sq (by linarith [h.θ12]) (by linarith [h.θ0, h.θ2, Real.pi_pos]) h.dir h.len),
    ev_one]
variable (lo : ∀ v, P.e0 * ‖v‖ ^ 2 ≤ P.ν * ev (ι† ∘ₗ Y ∘ₗ ι) v)
include lo
/-- The test-vector bound with Cut: a test vector Ξ for the part of ψ in Θ bounds the flagged weight below. -/
theorem kept_low {Θ : E →ₗ[ℂ] E} (hΘ : Proj Θ) (c : Commute Θ (ι† ∘ₗ Y ∘ₗ ι)) (Ξ : E) {γ : ℝ}
    (t1 : ‖Θ ψ‖ ^ 2 ≤ (⟪Ξ, Θ ψ⟫_ℂ).re)
    (t2 : P.ν * ev (ι† ∘ₗ Y ∘ₗ ι) Ξ + (Q.lam - P.e0) * ‖Ξ‖ ^ 2 ≤ Q.lam * ‖Θ ψ‖ ^ 2 + γ) :
    (1 - Q.δ) * ((‖Θ ψ‖ ^ 2 - γ / Q.e) / (1 + Q.e / Q.lam)) ≤ ‖Q.kept ι Y ψ‖ ^ 2 := by
  have hX := (X_pos (ι := ι) hY).sym
  have f := kept_fn (Q := Q) hι hY
  have l0 := h.lam
  have e0 := h.e0
  have ν0 : 0 ≤ P.ν := by linarith [h.deph.ν2]
  have δ1 := sub_nonneg.2 h.δ1
  have a : ‖Q.kept ι Y (Θ ψ)‖ ^ 2 ≤ ‖Q.kept ι Y ψ‖ ^ 2 := by
    have p : Pos ((Q.est ι Y)† ∘ₗ flag ((Q.θ1 + Q.θ2) / 2) Q.n ∘ₗ Q.est ι Y) := X_pos (flag_proj _ _)
    have cm : Commute Θ _ := fn_comm hX f c
    simp only [kept, comp_apply, ← (flag_proj _ _).ev_eq]
    rw [← ev_conj, ← ev_conj (Q.est ι Y)]
    have := p.nonneg ((1 - Θ) ψ)
    rw [ev_comm hΘ.compl ((Commute.one_left _).sub_left cm).eq, sub_mul, one_mul, ev_sub, ← ev_comm hΘ cm.eq] at this
    linarith
  refine le_trans ?_ a
  generalize Θ ψ = χ at *
  have p0 : Pos ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι) - (P.e0 : ℂ) • 1) := ⟨(sym_rsmul hX _).sub (sym_rsmul sym_one _), fun v => by
    rw [ev_sub, ev_smul, ev_smul, ev_one]; exact sub_nonneg.2 (lo v)⟩
  have r : IsFn (ι† ∘ₗ Y ∘ₗ ι) (fun σ => ((Q.lam / (Q.lam + (P.ν * σ - P.e0)) : ℝ) : ℂ)) (ridge Q.lam _) := fun σ v hv =>
    ridge_fn p0 l0 _ v (by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hv, smul_smul, Module.End.one_apply, ← sub_smul]
      push_cast; rfl)
  have d := ridge_dual p0 l0 χ (((Q.lam / (Q.lam + Q.e) : ℝ) : ℂ) • Ξ)
  rw [r.ev hX, re_smul_left, nsmul, ev_vsmul, ev_sub, ev_smul, ev_smul, ev_one] at d
  have k : (1 - Q.δ) * (∑ i, Q.lam / (Q.lam + (P.ν * el hX i - P.e0)) * co hX χ i - Q.lam / (Q.lam + Q.e) * ‖χ‖ ^ 2)
      ≤ Q.e / (Q.lam + Q.e) * ‖Q.kept ι Y χ‖ ^ 2 := by
    rw [kept, comp_apply, ← (flag_proj _ _).ev_eq, ← ev_conj, f.ev hX, ← sum_co hX, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have m := el_mem (piso_of hι rfl) hY i
    obtain ⟨f0, f1, -⟩ := share_spec h.θ0 h.θ12 h.θ2 h.dir h.len h.two m.1 m.2
    have u := lo (eb hX i)
    rw [eb_norm, mul_one, ← el_eq] at u
    rw [← sub_mul, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (co_nonneg _ _ _)
    rcases le_total (el hX i) (Real.sin Q.θ1 ^ 2) with k | k
    · refine (mul_le_mul_of_nonneg_left (c := Q.e / (Q.lam + Q.e)) ?_ δ1).trans ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [f1 k, h.err]) (by positivity)))
      rw [sub_le_iff_le_add, ← add_div, add_comm Q.e, div_self (by positivity)]
      exact (div_le_one (by linarith)).2 (by linarith)
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos δ1 (sub_nonpos.2 (div_le_div_of_nonneg_left l0.le (by positivity)
        (by linarith [h.e1, mul_le_mul_of_nonneg_left k ν0])))) (by positivity)
  refine le_of_mul_le_mul_left (le_trans ?_ k) (show 0 < Q.e / (Q.lam + Q.e) by positivity)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (sub_le_sub_right d _)) δ1
  have b1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ Q.lam / (Q.lam + Q.e) by positivity)
  have b2 := mul_le_mul_of_nonneg_left t2 (show 0 ≤ (Q.lam / (Q.lam + Q.e)) ^ 2 / Q.lam by positivity)
  have e1 : Q.e / (Q.lam + Q.e) * ((‖χ‖ ^ 2 - γ / Q.e) / (1 + Q.e / Q.lam)) = Q.lam / (Q.lam + Q.e) * ‖χ‖ ^ 2
      - (Q.lam / (Q.lam + Q.e)) ^ 2 / Q.lam * (Q.lam * ‖χ‖ ^ 2 + γ) := by field_simp; ring
  have e2 : ∀ x y : ℝ, (Q.lam / (Q.lam + Q.e)) ^ 2 / Q.lam * (x + (Q.lam - P.e0) * y)
      = (Q.lam / (Q.lam + Q.e)) ^ 2 * y + (Q.lam / (Q.lam + Q.e)) ^ 2 * (x - P.e0 * y) / Q.lam := fun x y => by
    field_simp; ring
  rw [e2] at b2
  linarith
theorem back_spec : (∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, (ι† ∘ₗ Y ∘ₗ ι) v ∈ 𝒦) → ∀ k, ∀ v ∈ 𝒦,
      (Q.back P ι Y).K k (Q.kept ι Y v) ∈ 𝒦) ∧ ∀ v, (Q.back P ι Y).wt (Q.kept ι Y v) ≤ ‖Q.kept ι Y v‖ ^ 2 ∧
    ‖Q.kept ι Y v‖ ^ 2 - (Q.back P ι Y).wt (Q.kept ι Y v)
      + (Q.back P ι Y).ex (fun _ y => ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) y) (Q.kept ι Y v)
      ≤ (Q.e2 + (2 * Q.η + (3 / 4) ^ P.R)) * ‖Q.kept ι Y v‖ ^ 2 + Q.δ * ‖v‖ ^ 2 := by
  have a := fun g : Fin Q.n => dph_after hι hY P.R h.deph lo (K := QuantumRewinding.cmp g ∘ₗ Q.kept ι Y)
    (x := fun σ => if Fl ((Q.θ1 + Q.θ2) / 2) Q.n g then peC (cdW ((Q.θ2 - Q.θ1) / 2) Q.N Q.N1) Q.n g σ else 0) fun σ v hv => by
      have t : ∀ j, (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v)
          + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := fun j => by rw [← rot_pow (piso_of hι rfl) hY hv (1, 1) j]; simp
      show (if Fl ((Q.θ1 + Q.θ2) / 2) Q.n g then (1 : F →ₗ[ℂ] F) else 0) (peK _ (Rot ι Y) Q.n g (ι v)) = _
      split_ifs
      · simp only [Module.End.one_apply (M := F), peK, peC, LinearMap.smul_apply, LinearMap.sum_apply, t, smul_add, smul_smul,
          Finset.sum_add_distrib, ← Finset.sum_smul]
      · simp
  refine ⟨fun 𝒦 hK k v hv => (a k.1).1 𝒦 hK k.2.1 v hv, fun v => ?_⟩
  have hX := (X_pos (ι := ι) hY).sym
  have ν0 : 0 ≤ P.ν := by linarith [h.deph.ν2]
  have n1 : ‖Q.kept ι Y v‖ ^ 2 = ∑ g, ‖(QuantumRewinding.cmp g ∘ₗ Q.kept ι Y) v‖ ^ 2 := reg_norm _
  have b1 := sum_le_sum fun g (_ : g ∈ univ) => ((a g).2 v).1
  have b2 := sum_le_sum fun g (_ : g ∈ univ) => ((a g).2 v).2.1
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_comm] at b2
  rw [← n1] at b1 b2
  simp only [back, Prog.wt, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply]
  refine ⟨b1, b2.trans ?_⟩
  rw [add_mul Q.e2, add_right_comm]
  refine add_le_add ?_ le_rfl
  rw [kept, comp_apply, ← (flag_proj _ _).ev_eq, ← ev_conj, (kept_fn hι hY).ev hX, ← sum_co hX, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have m := el_mem (piso_of hι rfl) hY i
  obtain ⟨f0, -, f2⟩ := share_spec h.θ0 h.θ12 h.θ2 h.dir h.len h.two m.1 m.2
  have c := co_nonneg hX v i
  have e2 : 0 ≤ Q.e2 := le_trans (by positivity) h.e2
  have δ0 : 0 ≤ Q.δ := le_trans (by positivity) h.err
  rw [← mul_sum, ← sum_mul, show (∑ g : Fin Q.n, pln (el hX i) (if Fl ((Q.θ1 + Q.θ2) / 2) Q.n g then
    peC (cdW ((Q.θ2 - Q.θ1) / 2) Q.N Q.N1) Q.n g (el hX i) else 0))
    = share (cdW ((Q.θ2 - Q.θ1) / 2) Q.N Q.N1) ((Q.θ1 + Q.θ2) / 2) Q.n (el hX i) by
      rw [share, Finset.sum_range]; exact sum_congr rfl fun g _ => by split_ifs <;> simp [pln]]
  rcases le_total (el hX i) (Real.sin Q.θ2 ^ 2) with k | k
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left k ν0).trans h.e2)) (mul_nonneg f0 c)) (by positivity)
  · exact le_add_of_nonneg_of_le (mul_nonneg e2 (mul_nonneg f0 c)) ((mul_le_of_le_one_left (mul_nonneg f0 c)
      (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right ((f2 k).trans h.err) c))
omit lo
variable (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1)
include u
theorem s_unit : ‖pr (Q.est ι Y ψ) rest‖ = 1 := unit_of (by rw [pr_norm, est_norm h hι hY, u])
theorem kept_le : ‖Q.kept ι Y ψ‖ ^ 2 ≤ 1 := by
  rw [← κ_adj (rest := rest)]; exact good_le (s_unit h hι hY u) κ_piso
theorem amp_ex (f : Reg (Fin Q.n) F → ℝ) (hf : ∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) (c : ℂ) :
    (Q.amp ι Y ψ rest).ex (fun _ x => f x) c = ‖c‖ ^ 2 * (gain Q.m (‖Q.kept ι Y ψ‖ ^ 2) Q.C * f (Q.kept ι Y ψ)) := by
  rw [← κ_adj (rest := rest)]; exact ampP_ex (s_unit h hι hY u) κ_piso h.m0 f hf Q.C c
theorem amp_out (k) (c : ℂ) : ∃ a : ℂ, (Q.amp ι Y ψ rest).K k c = Q.kept ι Y (a • ψ) := by
  obtain ⟨a, e⟩ := ampP_out (s_unit h hι hY u) κ_piso Q.m Q.C k c
  exact ⟨a, e.trans (by rw [κ_adj, map_smul])⟩
end EU

end QueryEngine
