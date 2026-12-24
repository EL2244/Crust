import Sylvanite.Proof.Math.Protocol.Decrypt
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Games
/-! A uniform matrix A has no short relation Aᵀ a + b = 0 modulo q, except with probability 2^(-n N). -/
open Matrix ENNReal Polynomial
namespace Sylvanite
open _root_.Sylvanite.Neg

theorem Neg.isDomain (k : ℕ) : IsDomain (Neg ℤ (2 ^ k)) := by
  have h : (X ^ 2 ^ k + 1 : ℤ[X]) = cyclotomic (2 ^ (k + 1)) ℤ := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [Finset.sum_range_succ, add_comm]
  refine AdjoinRoot.isDomain_of_prime ?_
  rw [h]
  exact (cyclotomic.irreducible (by positivity)).prime

/-- An element with coefficients below q that vanishes modulo q is zero. -/
theorem Neg.eq_zero_of_cast {q N : ℕ} [NeZero N] {a : Neg ℤ N} (h : cast (ZMod q) a = 0)
    (hs : ∀ i, coeff a i ^ 2 < (q : ℤ) ^ 2) : a = 0 := by
  ext i
  have : (q : ℤ) ∣ coeff a i := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using congrArg (coeff · i) h
  simpa using Int.eq_zero_of_abs_lt_dvd this (abs_lt_of_sq_lt_sq (hs i) (by positivity))

/-- A value of an additive map has probability at most `1 / |I|` if `I` injects into its image. -/
theorem Pr_addHom_le {G H I : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype I]
    [Nonempty I] (φ : G →+ H) (e : I → G) (he : Function.Injective (φ ∘ e)) (c : H) :
    Pr (PMF.uniformOfFintype G) (φ · = c) ≤ (Fintype.card I : ℝ≥0∞)⁻¹ := by
  classical
  have key : (Finset.univ.filter fun g => φ g = c).card * Fintype.card I ≤ Fintype.card G := by
    rw [← Finset.card_univ (α := I), ← Finset.card_product, ← Finset.card_univ (α := G)]
    refine Finset.card_le_card_of_injOn (fun z => z.1 + e z.2) (fun _ _ => by simp) ?_
    rintro ⟨g, i⟩ hg ⟨g', i'⟩ hg' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hg hg' h
    have : i = i' := he (by
      have := congrArg φ h
      rw [map_add, map_add, hg.1, hg'.1] at this
      exact add_left_cancel this)
    subst this
    rw [add_right_cancel h]
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  have hG : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have hI : (Fintype.card I : ℝ≥0∞) ≠ 0 := by simp
  rw [ENNReal.div_le_iff hG (by simp), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl hI) (.inl (by simp))]
  simp only [Set.mem_ofPred_eq]
  exact_mod_cast key

namespace Params
variable {P : Params}

/-- No nonzero pair of squared norm at most F has Aᵀ a + b = 0 modulo q. -/
def NoShort (F : ℤ) (A : P.MatA) : Prop :=
  ∀ a b : Fin P.n → P.Rz, nsqV a + nsqV b ≤ F → Aᵀ *ᵥ (P.red ∘ a) + P.red ∘ b = 0 → a = 0 ∧ b = 0

theorem Pr_mulVec_le [IsDomain P.Rz] {F : ℤ} {M : ℕ} [NeZero M]
    (hM : F * (P.N * (M : ℤ) ^ 2) < (P.q : ℤ) ^ 2) {a : Fin P.n → P.Rz} (ha : a ≠ 0)
    (hF : nsqV a ≤ F) (c : Fin P.n → P.Rq) :
    Pr (PMF.uniformOfFintype P.MatA) (fun A => Aᵀ *ᵥ (P.red ∘ a) = c) ≤
      ((M : ℝ≥0∞) ^ (P.n * P.N))⁻¹ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  let φ : P.MatA →+ (Fin P.n → P.Rq) :=
    AddMonoidHom.mk' (fun A => Aᵀ *ᵥ (P.red ∘ a)) fun A B => by rw [transpose_add, add_mulVec]
  let z : (Fin P.N → Fin M) → P.Rz := fun x => ofCoeff fun k => ((x k : ℕ) : ℤ)
  let e : (Fin P.n → Fin P.N → Fin M) → P.MatA := fun x =>
    Matrix.of fun r j => if r = i then P.red (z (x j)) else 0
  have hφ : ∀ x j, φ (e x) j = P.red (a i * z (x j)) := fun x j => by
    simp [φ, e, mulVec, dotProduct, mul_comm]
  have := Pr_addHom_le φ e (fun x y h => by
    funext j
    have h1 : P.red (a i * (z (x j) - z (y j))) = 0 := by
      rw [mul_sub, map_sub, ← hφ, ← hφ]; exact sub_eq_zero.2 (congrFun h j)
    have hz : nsq (z (x j) - z (y j)) ≤ P.N * (M : ℤ) ^ 2 := by
      have : ∀ k, coeff (z (x j) - z (y j)) k ^ 2 ≤ (M : ℤ) ^ 2 := fun k => by
        have h1 := (x j k).2
        have h2 := (y j k).2
        simp only [z, map_sub, coeff_ofCoeff, Pi.sub_apply]
        exact sq_le_sq' (by omega) (by omega)
      simpa [nsq] using Finset.sum_le_sum (s := Finset.univ) fun k _ => this k
    have h2 := Neg.eq_zero_of_cast h1 fun k => lt_of_le_of_lt ((coeff_mul_sq_le _ _ k).trans
      (mul_le_mul ((nsq_le_nsqV a i).trans hF) hz (nsq_nonneg _)
        ((nsqV_nonneg a).trans hF))) hM
    have h3 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hi)
    funext k
    have := congrArg (Neg.coeff · k) h3
    simp only [z, coeff_ofCoeff, Nat.cast_inj] at this
    exact Fin.ext this) c
  refine this.trans (le_of_eq ?_)
  simp [← pow_mul, mul_comm]

theorem Pr_not_noShort [IsDomain P.Rz] {F : ℤ} {B : ℕ} (hB : F ≤ (B : ℤ) ^ 2)
    (hq : F * (P.N * (2 * (2 * B + 1) ^ 2) ^ 2) < (P.q : ℤ) ^ 2) :
    Pr (PMF.uniformOfFintype P.MatA) (fun A => ¬ NoShort F A) ≤ (2 ^ (P.n * P.N))⁻¹ := by
  classical
  let K := 2 * B + 1
  let box : Finset (Fin P.n → Fin P.N → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-B : ℤ) B
  have hbox : box.card = K ^ (P.n * P.N) := by
    have : (B + 1 + B : ℤ).toNat = K := by omega
    simp [box, this, ← pow_mul, mul_comm]
  have mem : ∀ a : Fin P.n → P.Rz, nsqV a ≤ F → (fun i => coeff (a i)) ∈ box := fun a h => by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i k => abs_le.1 (abs_coeff_le ((nsq_le_nsqV a i).trans (h.trans hB)) k)
  have : NeZero (2 * K ^ 2) := ⟨by positivity⟩
  let E : (Fin P.n → Fin P.N → ℤ) × (Fin P.n → Fin P.N → ℤ) → P.MatA → Prop := fun z A =>
    (fun i => ofCoeff (z.1 i)) ≠ (0 : Fin P.n → P.Rz) ∧ nsqV (fun i => ofCoeff (z.1 i)) ≤ F ∧
      Aᵀ *ᵥ (P.red ∘ fun i => ofCoeff (z.1 i)) = -(P.red ∘ fun i => ofCoeff (z.2 i))
  have hN : (1 : ℤ) ≤ P.N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P.N)
  refine le_trans (Nizk.Pr_mono' _ (F := fun A => ∃ z ∈ box ×ˢ box, E z A) fun A h => ?_) ?_
  · simp only [NoShort, not_forall] at h
    obtain ⟨a, b, hF, h0, hne⟩ := h
    have ha := (le_add_of_nonneg_right (nsqV_nonneg b)).trans hF
    have hb := (le_add_of_nonneg_left (nsqV_nonneg a)).trans hF
    refine ⟨(fun i => coeff (a i), fun i => coeff (b i)), Finset.mem_product.2 ⟨mem a ha, mem b hb⟩,
      ?_, by simpa using ha, by simpa using eq_neg_of_add_eq_zero_left h0⟩
    simp only [ofCoeff_coeff]
    intro h
    obtain rfl : a = 0 := h
    refine hne ⟨rfl, funext fun i => Neg.eq_zero_of_cast (q := P.q) ?_ fun k => ?_⟩
    · have e : (P.red ∘ (0 : Fin P.n → P.Rz)) = 0 := by funext j; simp
      simpa [e] using congrFun h0 i
    · have h1 := (sq_coeff_le_nsq _ k).trans ((nsq_le_nsqV b i).trans hb)
      have h2 : (1 : ℤ) ≤ P.N * (2 * (2 * B + 1) ^ 2) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by nlinarith [sq_nonneg (B : ℤ), Int.natCast_nonneg B]))
      exact lt_of_le_of_lt (h1.trans (le_mul_of_one_le_right ((nsqV_nonneg b).trans hb) h2)) hq
  refine (Nizk.Pr_exists_mem_le_card _ _ E (ε := (((2 * K ^ 2 : ℕ) : ℝ≥0∞) ^ (P.n * P.N))⁻¹)
    fun z _ => ?_).trans (le_of_eq ?_)
  · by_cases h : (fun i => ofCoeff (z.1 i)) ≠ (0 : Fin P.n → P.Rz) ∧
        nsqV (fun i => (ofCoeff (z.1 i) : P.Rz)) ≤ F
    · exact (Nizk.Pr_mono' _ fun A hA => hA.2.2).trans
        (Pr_mulVec_le (by simpa [K] using hq) h.1 h.2 _)
    · exact (pr_eq_zero fun A _ hA => h ⟨hA.1, hA.2.1⟩).trans_le bot_le
  · have hK : ((K : ℝ≥0∞) ^ 2) ^ (P.n * P.N) ≠ 0 := by simp [K]
    have hK' : ((K : ℝ≥0∞) ^ 2) ^ (P.n * P.N) ≠ ⊤ := by simp
    rw [Finset.card_product, hbox]
    push_cast
    rw [← mul_pow, ← sq, mul_pow, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel hK hK', mul_one]

end Params
end Sylvanite
