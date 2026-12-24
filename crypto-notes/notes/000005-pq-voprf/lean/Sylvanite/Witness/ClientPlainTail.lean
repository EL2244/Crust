import Sylvanite.Witness.ClientRates
import Sylvanite.Witness.ClientAlgebra
import Sylvanite.Proof.Math.Live.SubGLaws
import Sylvanite.Proof.Math.Live.SubGNum
import Sylvanite.Proof.Math.Live.AttemptNorm
/-! Under a key with one scaled row, a ciphertext with typical secrets shows its point. -/
open ENNReal Matrix
namespace Sylvanite.Witness
open Params Suite Seeding Privacy Live Seeds _root_.Sylvanite.Neg
open _root_.Sylvanite.Comp hiding pure bind

theorem dGauss_upper {s : ℝ} (h4 : 4 ≤ s) (c : ℝ) {Z σ : ℝ} (hZ : 0 ≤ Z) (hσ : σ ^ 2 = 1) :
    Pr (dGauss s c) (fun x => Z ≤ σ * (x - c))
      ≤ ENNReal.ofReal (2 * Real.exp (-(Z ^ 2 / (2 * (s ^ 2 / (2 * Real.pi)))))) := by
  have hs : 0 < s := by linarith
  have := Real.pi_pos
  set v := s ^ 2 / (2 * Real.pi) with hv
  have v0 : 0 < v := by positivity
  have e1 := TailKnob.eps_four
  have e0 := eps1_nonneg 4
  refine (pr_le_ex_exp _ _ (fun x : ℤ => Z / v * σ * (x - c) + -(Z ^ 2 / v)) fun a ha => ?_).trans ?_
  · have : Z / v * Z ≤ Z / v * (σ * (a - c)) := mul_le_mul_of_nonneg_left ha (by positivity)
    have e : Z / v * Z = Z ^ 2 / v := by ring
    linarith
  · simp only [ofReal_exp_add, ex_mul_const]
    rw [ex_exp_dGauss hs, mul_right_comm, ← ofReal_exp_add, mul_comm 2 (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' (le_of_eq ?_) ?_
    · congr 2; rw [← hv, mul_pow, hσ]; field_simp; ring
    · have p : 0 < 1 - eps1 4 := by linarith [show (1 : ℝ) / 2 ^ 58 < 1 / 3 by norm_num]
      refine (mul_le_mul' (tsum_rho_one_dim (by norm_num) h4 _).2
        (ENNReal.inv_le_inv.2 (tsum_rho_one_dim (by norm_num) h4 _).1)).trans ?_
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [show (1 : ℝ) / 2 ^ 58 < 1 / 3 by norm_num]

theorem dGaussVec_max {ι : Type} [Fintype ι] {s : ℝ} (h4 : 4 ≤ s) (c : ι → ℝ) {Z v : ℚ} (hZ : 0 ≤ Z)
    (hv : s ^ 2 / (2 * Real.pi) ≤ v) :
    Pr (dGaussVec (fun _ => s) c) (fun x => ∃ i, (Z : ℝ) ≤ |x i - c i|)
      ≤ ENNReal.ofReal (Fintype.card ι * (4 * expUp (-(Z ^ 2 / (2 * v))) : ℚ)) := by
  classical
  have := Real.pi_pos
  have v0 : 0 < s ^ 2 / (2 * Real.pi) := by positivity
  have v1 : (0 : ℚ) < v := by exact_mod_cast v0.trans_le hv
  have hZ' : (0 : ℝ) ≤ Z := by exact_mod_cast hZ
  rw [dGaussVec_eq_piPMF fun _ => by linarith]
  refine (Pr_exists_le _ _).trans ((Finset.sum_le_card_nsmul _ _
    (ENNReal.ofReal (4 * expUp (-(Z ^ 2 / (2 * v))) : ℚ)) fun i _ => pr_piPMF_le _ i fun x => ?_).trans_eq ?_)
  · simp only [Function.update_self]
    refine (Pr_mono _ (F := fun a : ℤ => (Z : ℝ) ≤ 1 * (a - c i) ∨ (Z : ℝ) ≤ -1 * (a - c i)) fun a _ h => by
      simpa [le_abs] using h).trans ((Pr_or ..).trans ((add_le_add (dGauss_upper h4 _ hZ' (by norm_num))
        (dGauss_upper h4 _ hZ' (by norm_num))).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := exp_le_expUp (e := -(Z ^ 2 / (2 * v))) (neg_nonpos.2 (by positivity))
    have : Real.exp (-(Z ^ 2 / (2 * (s ^ 2 / (2 * Real.pi))))) ≤ Real.exp (-(Z ^ 2 / (2 * v))) := by gcongr
    push_cast at *; linarith
  · rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

variable {S : Suite}

/-- All coefficients of `w` and `β` are at most `a` and `b`. -/
def Typical (a b : ℕ) (c : S.Enc) : Prop :=
  (∀ γ i k, |coeff (c.w γ i) k| ≤ a) ∧ ∀ γ i k, |coeff (c.β γ i) k| ≤ b

/-- The secrets of an attempt are typical except with probability `δ`. -/
def Typically (S : Suite) (a b : ℕ) (δ : ℝ≥0∞) : Prop :=
  ∀ h xs, Pr (S.encCoins h xs) (fun o => ∃ c, o = some c ∧ ¬ Typical a b c) ≤ δ

theorem coset_max {P : Params} {s : ℝ} (h4 : 4 ≤ s) {δ} (hδ : ∀ i, |δ i| ≤ 1 / 2) (μ) {b : ℕ} (hb : 0 < b) {v : ℚ}
    (hv : s ^ 2 / (2 * Real.pi) ≤ v) :
    Pr ((full P).gauss s δ μ) (fun β => ¬ ∀ γ i k, |coeff (β γ i) k| ≤ (∑ k, |coeff P.t k|) * b)
      ≤ ENNReal.ofReal (Fintype.card (Idx P P.Col) * (4 * expUp (-((b - 1 / 2) ^ 2 / (2 * v))) : ℚ)) := by
  obtain ⟨β₀, hβ⟩ := (full P).surj μ
  have hp : (0 : ℝ) < P.p := by exact_mod_cast (full P).p_pos
  rw [(full P).gauss_eq_map (by linarith) δ hβ, Pr_map]
  refine (Pr_mono _ fun n _ hn => ?_).trans (dGaussVec_max h4 _ (Z := b - 1 / 2)
    (by have : (1 : ℚ) ≤ b := by exact_mod_cast hb
        linarith) hv)
  by_contra hc
  refine hn fun γ i k => ?_
  set β := (full P).T n + β₀
  have h1 : ∀ x, |(full P).T' β x| ≤ (P.p : ℤ) * b := fun x => by
    have e := (full P).T'_shift n β₀ x
    have h := not_le.1 (not_exists.1 hc x)
    have := abs_le.1 (hδ x)
    have := abs_lt.1 h
    have : |((full P).T' β x : ℝ) / P.p| ≤ b := by
      change |((full P).T' β x : ℝ) / (full P).p| ≤ b
      rw [e, abs_le]; push_cast at *; constructor <;> linarith
    rw [abs_div, abs_of_pos hp, div_le_iff₀' hp] at this
    exact_mod_cast this
  have h2 := abs_coeff_incl_mul_le P.hN P.t (tz' P * β γ i) (fun j => by
    have := h1 (γ, i, j); rwa [show (full P).T' β (γ, i, j) = coeff (tz' P * β γ i) j from coeffs_apply ..] at this) k
  change |coeff (P.tz * (tz' P * β γ i)) k| ≤ _ at h2
  rw [← mul_assoc, tz_mul_tz', ← Int.cast_natCast, coeff_intCast_mul, abs_mul, Int.cast_id, Nat.abs_cast,
    mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 (by exact_mod_cast (full P).p_pos)

theorem typically {sβ sr sw : ℝ} {ctr} {εw εβ εr : ℝ≥0∞} (hS : Samplers S sβ sr sw ctr εw εβ εr)
    (hctr : ∀ δ ∈ ctr.support, ∀ i, |δ i| ≤ 1 / 2) (hβ : 4 ≤ sβ) (hw : 4 ≤ sw) {vβ vw : ℚ}
    (h1 : sβ ^ 2 / (2 * Real.pi) ≤ vβ) (h2 : sw ^ 2 / (2 * Real.pi) ≤ vw) {a b l : ℕ} (hb : 0 < b)
    (hl : ∑ k, |coeff S.P.t k| = l) :
    Typically S a (l * b)
      (ENNReal.ofReal (Fintype.card (Idx S.P (Fin S.P.m)) * (4 * expUp (-(a ^ 2 / (2 * vw))) : ℚ)) + εw +
        (ENNReal.ofReal (Fintype.card (Idx S.P S.P.Col) * (4 * expUp (-((b - 1 / 2) ^ 2 / (2 * vβ))) : ℚ)) + εβ)) := by
  intro h xs
  rw [encCoins]
  refine Pr_bind_le_add _ _ _ (fun w : Vec S.P (Fin S.P.m) => ¬ ∀ γ i k, |coeff (w γ i) k| ≤ (a : ℤ)) ((hS.w _).1.trans
    (add_le_add ?_ le_rfl)) fun w hw => ?_
  · rw [gaussOn, Pr_map]
    refine (Pr_mono _ fun x _ hx => ?_).trans (dGaussVec_max hw 0 (Z := a) (by positivity) h2)
    by_contra hc
    refine hx fun γ i k => ?_
    have := not_le.1 (not_exists.1 hc (γ, i, k))
    rw [← coeffs_apply _ (γ, i, k), AddEquiv.apply_symm_apply]
    simp only [Pi.zero_apply, sub_zero] at this
    exact_mod_cast this.le
  split_ifs
  · exact (pr_eq_zero (by simp [Pure.pure])).le.trans zero_le
  refine (Pr_bind_le_add (ε := 0) _ _ _ (fun β : Vec S.P S.P.Col => ¬ ∀ γ i k, |coeff (β γ i) k| ≤ (∑ k, |coeff S.P.t k|) * b)
    ((hS.β _ _).1.trans (add_le_add (Pr_bind_le _ _ _ fun δ hδ => coset_max hβ (hctr δ hδ) _ hb h1) le_rfl))
    fun β hβ => (pr_eq_zero ?_).le).trans_eq (add_zero _)
  rintro o ho ⟨c, rfl, e⟩
  simp only [Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Option.some.injEq] at ho
  obtain ⟨_, -, _, -, _, -, rfl⟩ := ho
  exact e ⟨not_not.1 hw, by simpa [hl] using not_not.1 hβ⟩

/-- The ciphertext has typical secrets that evaluate `x` in slot `j`. -/
def Shows (a b : ℕ) (j : S.P.Slot) (K : S.P.FullKey) (ct : S.P.Ct) (x : S.P.F) : Prop :=
  ∃ c : S.Enc, Typical a b c ∧ c.ct K = ct ∧ S.P.slots c.w j ≠ 0 ∧
    S.P.slots (fun γ i => c.β γ (0, i)) j * x = S.P.slots c.w j

theorem Shows.unique {a b : ℕ} {j : S.P.Slot} {Δ : ℤ} {E : ℤ}
    (hE : E = a + (∑ k, |coeff S.P.t k|) * S.P.compErr S.P.dv) (h1 : 2 * E < Δ) (h2 : Δ * (2 * b) + 2 * E < S.P.q)
    {A ct x x'} (h : Shows a b j ⟨badKey S.P (S.P.slotPos j).1.2 fun _ => Δ, A⟩ ct x)
    (h' : Shows a b j ⟨badKey S.P (S.P.slotPos j).1.2 fun _ => Δ, A⟩ ct x') : x = x' := by
  set γ := (S.P.slotPos j).1.1 with hγ
  set col := (S.P.slotPos j).1.2 with hcol
  have phase : ∀ c : S.Enc, Typical a b c → ∃ ε : S.P.Rz, (∀ k, |coeff (c.w γ col + S.P.tz * ε) k| ≤ E) ∧
      S.P.tq * (c.ct ⟨badKey S.P col fun _ => Δ, A⟩).v γ col
        = S.P.red ((Δ : S.P.Rz) * c.β γ (0, col) + (c.w γ col + S.P.tz * ε)) := fun c hc => by
    obtain ⟨ε, h1, h2⟩ := decompressR_compressR S.P.dv (((badKey S.P col fun _ => Δ).Bᵀ *ᵥ (S.P.red ∘ c.r γ)
      + (badKey S.P col fun _ => Δ).V *ᵥ (S.P.red ∘ c.β γ) + S.P.tinv • (S.P.red ∘ c.w γ)) col)
    refine ⟨ε, fun k => ?_, ?_⟩
    · have h3 := abs_coeff_incl_mul_le S.P.hN S.P.t ε h1 k
      change |coeff (S.P.tz * ε) k| ≤ _ at h3
      have h4 := hc.1 γ col k
      have h5 := abs_add_le (coeff (c.w γ col) k) (coeff (S.P.tz * ε) k)
      rw [map_add, Pi.add_apply]; linarith
    · have ht := tq_mul_tinv S.P
      simp only [Suite.Enc.ct, encrypt, Ct.v, h2]
      simp only [badKey, transpose_zero, zero_mulVec, mulVec, dotProduct, of_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_def, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_intCast, Pi.zero_apply]
      rw [show S.P.red S.P.tz = S.P.tq from rfl]
      linear_combination (S.P.red (c.w γ col) + (Δ : S.P.Rq) * S.P.red (c.β γ (0, col))) * ht
  obtain ⟨c, hc, rfl, n, m⟩ := h
  obtain ⟨c', hc', e, -, m'⟩ := h'
  obtain ⟨ε, p, r⟩ := phase c hc
  obtain ⟨ε', p', r'⟩ := phase c' hc'
  have z : S.P.red ((Δ : S.P.Rz) * (c.β γ (0, col) - c'.β γ (0, col))
      + (c.w γ col + S.P.tz * ε - (c'.w γ col + S.P.tz * ε'))) = 0 := by
    rw [e, r] at r'
    have := sub_eq_zero.2 r'
    rw [← map_sub] at this
    rw [← this]; congr 1; ring
  have both : ∀ k, coeff (c.β γ (0, col) - c'.β γ (0, col)) k = 0 ∧
      coeff (c.w γ col + S.P.tz * ε - (c'.w γ col + S.P.tz * ε')) k = 0 := fun k => by
    have d := congrFun (congrArg coeff z) k
    rw [coeff_map, map_zero, Pi.zero_apply, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
      map_add, Pi.add_apply, coeff_intCast_mul, Int.cast_id] at d
    have b1 : |coeff (c.β γ (0, col) - c'.β γ (0, col)) k| ≤ 2 * b := by
      rw [map_sub, Pi.sub_apply]
      linarith [abs_sub (coeff (c.β γ (0, col)) k) (coeff (c'.β γ (0, col)) k), hc.2 γ (0, col) k, hc'.2 γ (0, col) k]
    have b2 : |coeff (c.w γ col + S.P.tz * ε - (c'.w γ col + S.P.tz * ε')) k| ≤ 2 * E := by
      rw [map_sub, Pi.sub_apply]
      linarith [abs_sub (coeff (c.w γ col + S.P.tz * ε) k) (coeff (c'.w γ col + S.P.tz * ε') k), p k, p' k]
    generalize coeff (c.β γ (0, col) - c'.β γ (0, col)) k = u at *
    generalize coeff (c.w γ col + S.P.tz * ε - (c'.w γ col + S.P.tz * ε')) k = y at *
    have p0 : 0 < Δ := by linarith [abs_nonneg y]
    have m : |Δ * u| = Δ * |u| := by rw [abs_mul, abs_of_pos p0]
    have z := Int.eq_zero_of_abs_lt_dvd d (by have := abs_add_le (Δ * u) y; nlinarith)
    have : |Δ * u| = |y| := by rw [eq_neg_of_add_eq_zero_left z, abs_neg]
    have : |u| < 1 := lt_of_mul_lt_mul_left (by linarith : Δ * |u| < Δ * 1) p0.le
    obtain rfl : u = 0 := Int.abs_lt_one_iff.1 this
    exact ⟨rfl, by simpa using z⟩
  have hβ : c.β γ (0, col) = c'.β γ (0, col) := sub_eq_zero.1 (Neg.ext fun k => (both k).1.trans (by simp))
  have hw := congrArg (piSlot (S.P.slotPos j).2) (show _ = 0 from Neg.ext fun k => (both k).2.trans (by simp))
  simp only [map_sub, map_add, piSlot_tz_mul, add_zero, map_zero] at hw
  simp only [slots_eq, ← hγ, ← hcol] at n m m'
  rw [← hβ, ← sub_eq_zero.1 hw] at m'
  exact mul_left_cancel₀ (fun z => n (by rw [← m, z, zero_mul])) (m.trans m'.symm)

end Sylvanite.Witness
