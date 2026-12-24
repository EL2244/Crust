import Graupel.Acyclic.Certificate.Proof.Rare
import Graupel.Acyclic.Certificate.Witness.Spec
import Graupel.Proof.RealWitHost
/-! # Graupel with no key cycle: a draw within all bounds, and a key outside the three bounds -/
noncomputable section
namespace Graupel.Acyclic.Certificate
open Classical Finset Real Common Graupel.Proof Graupel.Proof.Rows Graupel.Proof.Noise Graupel.Proof.Noise.Tail
open Graupel.Reshare.Range (chance_eq chance_mono chance_exists_le chance_or)
open scoped ENNReal

theorem sparse_apply (z : ℤ) : sparseTernary z = ∑ i : Fin 32, if z = if i = 0 then 1 else if i = 1 then -1 else 0 then 32⁻¹ else 0 := by
  rw [sparseTernary, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
theorem sparse_zero : sparseTernary 0 = .ofReal (15 / 16) := by
  rw [sparse_apply, ← sum_filter, sum_const, show #{i : Fin 32 | (0 : ℤ) = if i = 0 then 1 else if i = 1 then -1 else 0} = 30 by decide,
    nsmul_eq_mul, ← ENNReal.ofReal_toReal (a := _ * _) (by finiteness)]
  norm_num
theorem zero_rare : Reshare.Range.chance (partsOf sparseTernary) (· = 0) ≤ .ofReal (1 / 100) := by
  rw [Reshare.Range.chance, show {v : Parts | v = 0} = {0} from rfl, PMF.toOuterMeasure_apply_singleton]
  simp only [partsOf, coefficientsOf, each_apply, Pi.zero_apply, sparse_zero, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 80 ≤ _ by norm_num)).trans (by norm_num))
theorem met : Met := by
  by_contra no
  have zero : Reshare.Range.chance keyGenDist (fun κ => ∃ j, κ.sk.1 j = 0) ≤ 39 * .ofReal (1 / 100) := by
    have : Reshare.Range.chance keyGenDist (fun κ => ∃ j, κ.sk.1 j = 0) = Reshare.Range.chance chainKeys fun x => ∃ j, x j = 0 := by
      simp only [chance_eq, keyGen_mean, mean_const, skSecrets, mean_bind', mean_pure']
    exact this.trans_le ((chance_exists_le _ _ _ fun j => (chance_at _ j (· = 0)).trans_le zero_rare).trans_eq (by simp))
  have all := (chance_mono keyGenDist (E := fun _ => True) fun κ m _ => (not_and_or.1 fun h => no ⟨κ, m, h⟩).imp_right
    fun h => by simpa only [not_forall, not_not] using h).trans ((chance_or ..).trans (add_le_add rare zero))
  refine Actual.Wit.always (p := keyGenDist) (E := fun _ => True) (fun _ => trivial) (e := 2 ^ (-130.9 : ℝ) + 39 * (1 / 100)) ?_
    (all.trans_eq ?_)
  · have := rpow_le_rpow_of_exponent_le one_le_two (show (-130.9 : ℝ) ≤ -1 by norm_num)
    rw [rpow_neg_one] at this
    linarith
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- Signs that line up the parts f of 61,440 numbers. -/
theorem lined (f : ℂ →L[ℝ] ℝ) (b : Fin 4 → Fin 15360 → ℂ) : ∃ v ∈ (partsOf sparseTernary).support,
    f (∑ a, ∑ k, v a k • b a k) = ∑ a, ∑ k, |f (b a k)| := by
  refine ⟨fun a k => if 0 ≤ f (b a k) then 1 else -1, ?_, ?_⟩
  · simp only [PMF.mem_support_iff, partsOf, coefficientsOf, each_apply, prod_ne_zero_iff, mem_univ, forall_true_left]
    intro a k
    split_ifs
    · exact (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩
    · exact (PMF.mem_support_map_iff ..).2 ⟨1, PMF.mem_support_uniformOfFintype _, rfl⟩
  · simp only [map_sum, map_zsmul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [one_smul, abs_of_nonneg h]
    · rw [neg_smul, one_smul, abs_of_neg (not_le.1 h)]
theorem large (σ : Emb) : ∃ v ∈ (partsOf sparseTernary).support, 30720 ≤ ‖σ (RingSk.element v)‖ := by
  let b (a : Fin 4) (k : Fin 15360) : ℂ := σ RingSk.zeta5 ^ 2 ^ a.val * (σ (RingSk.ofOk RingOk.X) ^ (k.val % 256) *
    σ (RingSk.ofOk RingOk.zeta7) ^ 3 ^ (k.val / 2560) * σ (RingSk.ofOk RingOk.zeta11) ^ 2 ^ (k.val / 256 % 10))
  have value (v : Parts) : σ (RingSk.element v) = ∑ a, ∑ k, v a k • b a k := map_value σ ..
  have root {y : RingSk} {n : ℕ} (h : IsPrimitiveRoot y n) (pos : n ≠ 0) : ‖σ y‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h.pow_eq_one, map_one]) pos
  have unit (a k) : ‖b a k‖ = 1 := by
    simp only [b, norm_mul, norm_pow, root zeta5_prim (by decide), root upX_prim (by decide), root up7_prim (by decide),
      root up11_prim (by decide), one_pow, mul_one]
  have both : (61440 : ℝ) ≤ ∑ a, ∑ k, |(b a k).re| + ∑ a, ∑ k, |(b a k).im| := by
    simp only [← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => sum_le_sum fun k _ => (unit a k).ge.trans (Complex.norm_le_abs_re_add_abs_im _))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rcases le_total (∑ a, ∑ k, |(b a k).im|) (∑ a, ∑ k, |(b a k).re|) with h | h
  · obtain ⟨v, m, e⟩ := lined Complex.reCLM b
    refine ⟨v, m, le_trans ?_ (Complex.re_le_norm _)⟩
    rw [value]; simp only [Complex.reCLM_apply] at e; linarith
  · obtain ⟨v, m, e⟩ := lined Complex.imCLM b
    refine ⟨v, m, le_trans ?_ (Complex.im_le_norm _)⟩
    rw [value]; simp only [Complex.imCLM_apply] at e; linarith
theorem left : Left := by
  let σ := emb (0, 0, 0)
  obtain ⟨v, m, big⟩ := large σ
  have sq : (30720 : ℝ) ^ 2 ≤ ‖σ (RingSk.element v)‖ ^ 2 := pow_le_pow_left₀ (by norm_num) big 2
  have one (p : Emb → Prop) [DecidablePred p] (h : p σ) : (30720 : ℝ) ^ 2 ≤ ∑ τ with p τ, ‖τ (RingSk.element v)‖ ^ 2 :=
    sq.trans (single_le_sum (f := fun τ : Emb => ‖τ (RingSk.element v)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_filter.2 ⟨mem_univ _, h⟩))
  exact ⟨v, m, ⟨σ, lt_of_lt_of_le (by norm_num [smax]) big⟩, ⟨σ, lt_of_lt_of_le (by norm_num [ex]) (one _ rfl)⟩,
    lt_of_lt_of_le (by norm_num [etot]) (one _ (.inl ((emb5 _).trans (pow_one _))))⟩
end Graupel.Acyclic.Certificate
