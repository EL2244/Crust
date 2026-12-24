import Mathlib
import DiscreteGaussianTails
set_option linter.unusedSectionVars false
open Real

namespace GaussianConvolution
open IntegerGaussian Matrix
theorem w_sum (a c : ℝ) (ha : 0 < a) (h : eps a < 1) : Summable fun n : ℤ => w a c n := by
  by_contra s
  have := smooth a c ha
  rw [Z, tsum_eq_zero_of_not_summable s] at this; norm_num at this; linarith
noncomputable def gs {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := exp (-π * (v ⬝ᵥ Q *ᵥ v))
def re {ι : Type} (x : ι → ℤ) : ι → ℝ := fun i => x i

/-- smoothing of Z^n under any positive form with diagonal ≤ a₀ (coordinate by coordinate, Schur complements) -/
theorem smoothN (a₀ ε : ℝ) (hε : eps a₀ ≤ ε) (h1 : ε < 1) (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (sy : ∀ i j, Q i j = Q j i)
    (pd : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ Q *ᵥ v) (dg : ∀ i, Q i i ≤ a₀) :
    ∃ κ > 0, ∀ c : Fin n → ℝ, Summable (fun x => gs Q (re x - c)) ∧
      (1 - ε)^n * κ ≤ ∑' x, gs Q (re x - c) ∧ ∑' x, gs Q (re x - c) ≤ (1 + ε)^n * κ := by
  induction n with
  | zero => exact ⟨1, one_pos, fun c => ⟨.of_finite, by simp [gs], by simp [gs]⟩⟩
  | succ n ih =>
    have a0 : 0 < Q 0 0 := by simpa using pd (Pi.single 0 1) (by simp)
    set S : Matrix (Fin n) (Fin n) ℝ := fun i j => Q i.succ j.succ - Q 0 i.succ * Q 0 j.succ / Q 0 0 with hS
    have key : ∀ (x : ℝ) (v : Fin n → ℝ), (Fin.cons x v : Fin (n+1) → ℝ) ⬝ᵥ Q *ᵥ (Fin.cons x v) =
        Q 0 0 * (x + (∑ j, Q 0 j.succ * v j) / Q 0 0)^2 + v ⬝ᵥ S *ᵥ v := by
      intro x v
      have e1 : v ⬝ᵥ S *ᵥ v = ∑ i, v i * ∑ j, Q i.succ j.succ * v j - (∑ j, Q 0 j.succ * v j)^2 / Q 0 0 := by
        rw [pow_two, Finset.sum_mul_sum]
        simp only [dotProduct, mulVec, hS, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ i : Fin n, v i * (Q i.succ 0 * x) = x * ∑ j, Q 0 j.succ * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sy]; ring
      rw [e1]
      simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Finset.sum_add_distrib, e2]
      field_simp; ring
    obtain ⟨κ, k0, hk⟩ := ih S (fun i j => by simp only [hS]; rw [sy i.succ]; ring)
      (fun v hv => by
        have := pd (Fin.cons (-((∑ j, Q 0 j.succ * v j) / Q 0 0)) v) (fun h => hv (by ext i; simpa using congrFun h i.succ))
        rw [key] at this; simpa using this)
      (fun i => by
        have : 0 ≤ Q 0 i.succ * Q 0 i.succ / Q 0 0 := div_nonneg (mul_self_nonneg _) a0.le
        simp only [hS]; linarith [dg i.succ])
    have s0 := sqrt_pos.2 a0
    have e0 := (eps_mono a0 (dg 0)).trans hε
    refine ⟨κ / √(Q 0 0), by positivity, fun c => ?_⟩
    obtain ⟨s, l, u⟩ := hk fun i => c i.succ
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n+1) → ℤ) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
    let m : (Fin n → ℤ) → ℝ := fun y => c 0 - (∑ j : Fin n, Q 0 j.succ * (re y - (fun i => c i.succ) : Fin n → ℝ) j) / Q 0 0
    have f : ∀ y x, gs Q (re (e (y, x)) - c) = gs S (re y - fun i => c i.succ) * w (Q 0 0) (m y) x := by
      intro y x
      have : re (e (y, x)) - c = Fin.cons (x - c 0) (re y - fun i => c i.succ) := by
        ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [re, e, Fin.consEquiv]
      rw [this, gs, key, gs, w, ← exp_add]; congr 1; simp only [m]; ring
    have zb : ∀ y, (1 - ε) / √(Q 0 0) ≤ Z (Q 0 0) (m y) ∧ Z (Q 0 0) (m y) ≤ (1 + ε) / √(Q 0 0) := fun y => by
      have := abs_le.1 ((smooth _ (m y) a0).trans e0)
      rw [div_le_iff₀ s0, le_div_iff₀ s0]; constructor <;> linarith [this.1, this.2]
    have g0 : ∀ y, 0 ≤ gs S (re y - fun i => c i.succ) := fun _ => (exp_pos _).le
    have si : ∀ y, Summable fun x => gs Q (re (e (y, x)) - c) := fun y => by
      simp only [f]; exact (w_sum _ _ a0 (by linarith)).mul_left _
    have ti : ∀ y, ∑' x, gs Q (re (e (y, x)) - c) = gs S (re y - fun i => c i.succ) * Z (Q 0 0) (m y) := fun y => by
      simp only [f, tsum_mul_left, Z]
    have so : Summable fun y => gs S (re y - fun i => c i.succ) * Z (Q 0 0) (m y) :=
      (s.mul_right _).of_nonneg_of_le (fun y => mul_nonneg (g0 y) (tsum_nonneg fun _ => (exp_pos _).le))
        fun y => mul_le_mul_of_nonneg_left (zb y).2 (g0 y)
    have sp : Summable fun p => gs Q (re (e p) - c) :=
      (summable_prod_of_nonneg fun _ => (exp_pos _).le).2 ⟨si, so.congr fun y => (ti y).symm⟩
    refine ⟨e.summable_iff.1 sp, ?_⟩
    rw [← e.tsum_eq, sp.tsum_prod' si]; simp only [ti]
    have p1 : 0 ≤ (1 - ε) / √(Q 0 0) := div_nonneg (by linarith) s0.le
    have p2 : 0 ≤ (1 + ε) / √(Q 0 0) := p1.trans ((zb 0).1.trans (zb 0).2)
    constructor
    · refine le_trans ?_ ((s.mul_right _).tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (zb y).1 (g0 y)) so)
      rw [tsum_mul_right]; exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right l p1)
    · refine (so.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (zb y).2 (g0 y)) (s.mul_right _)).trans ?_
      rw [tsum_mul_right]; exact (mul_le_mul_of_nonneg_right u p2).trans (le_of_eq (by ring))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- unnormalised mass at e of e' + B e'', e' of weight ρ_(√Σ', m), e'' of weight ρ_s -/
noncomputable def cv {n : ℕ} (s : ℝ) (A' : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ) (m : ι → ℝ) (e : ι → ℤ) : ℝ :=
  ∑' x : Fin n → ℤ, gs ((1 / s^2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (re x) * gs A' (re (e - B *ᵥ x) - m)

theorem convN {n : ℕ} (s ε : ℝ) (hs : 0 < s) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (Sg : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ)
    (Br : Matrix ι (Fin n) ℝ) (hB : Br = B.map Int.cast) (pd : Sg.PosDef) (ge : (Sg - (2 * s^2) • (Br * Brᵀ)).PosSemidef) :
    ∃ κ > 0, ∀ m e, Summable (fun x : Fin n → ℤ => gs ((1 / s^2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (re x) *
        gs (Sg - s^2 • (Br * Brᵀ))⁻¹ (re (e - B *ᵥ x) - m)) ∧
      (1 - ε)^n * κ * gs Sg⁻¹ (re e - m) ≤ cv s (Sg - s^2 • (Br * Brᵀ))⁻¹ B m e ∧
      cv s (Sg - s^2 • (Br * Brᵀ))⁻¹ B m e ≤ (1 + ε)^n * κ * gs Sg⁻¹ (re e - m) := by
  set S' := Sg - s^2 • (Br * Brᵀ) with hS'
  have pd' : S'.PosDef := by
    have : S' = (1/2:ℝ) • (Sg + (Sg - (2 * s^2) • (Br * Brᵀ))) := by rw [hS']; module
    rw [this]; exact (pd.add_posSemidef ge).smul (by norm_num)
  have i1 : Sg * Sg⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 pd.isUnit)
  have i2 : S' * S'⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 pd'.isUnit)
  have i3 : S'⁻¹ * S' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 pd'.isUnit)
  have pA := pd'.inv.posSemidef
  generalize S'⁻¹ = A' at *
  generalize Sg⁻¹ = A at *
  have At : A'ᵀ = A' := by simpa using pA.isHermitian.eq
  have sA : ∀ a b, a ⬝ᵥ A' *ᵥ b = b ⬝ᵥ A' *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, At, dotProduct_comm]
  have adj : ∀ (x : Fin n → ℝ) (y : ι → ℝ), x ⬝ᵥ Brᵀ *ᵥ y = (Br *ᵥ x) ⬝ᵥ y := fun x y => by
    rw [dotProduct_mulVec, vecMul_transpose]
  have nn : ∀ (v : Fin n → ℝ), 0 ≤ v ⬝ᵥ v := fun v => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set Q : Matrix (Fin n) (Fin n) ℝ := (1 / s^2) • 1 + Brᵀ * A' * Br with hQ
  have qf : ∀ v, v ⬝ᵥ Q *ᵥ v = 1 / s^2 * (v ⬝ᵥ v) + (Br *ᵥ v) ⬝ᵥ A' *ᵥ (Br *ᵥ v) := fun v => by
    simp only [hQ, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, adj]
  have up : ∀ v, s^2 * ((Br *ᵥ v) ⬝ᵥ A' *ᵥ (Br *ᵥ v)) ≤ v ⬝ᵥ v := fun v => by
    set y := A' *ᵥ (Br *ᵥ v) with hy
    have a := ge.dotProduct_mulVec_nonneg y
    have b : Sg - (2 * s^2) • (Br * Brᵀ) = S' - s^2 • (Br * Brᵀ) := by rw [hS']; module
    have c : S' *ᵥ y = Br *ᵥ v := by rw [hy, mulVec_mulVec, i2, one_mulVec]
    rw [b, star_trivial, sub_mulVec, c, smul_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_comm y,
      dotProduct_comm y, ← adj, ← adj, smul_eq_mul] at a
    have d := nn (v - s^2 • (Brᵀ *ᵥ y))
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (Brᵀ *ᵥ y) v] at d
    rw [← adj]; nlinarith [mul_nonneg (sq_nonneg s) a]
  obtain ⟨κ, k0, hk⟩ := smoothN (2 / s^2) ε hε h1 n Q
    (fun i j => by
      have : Qᵀ = Q := by simp [hQ, At, Matrix.mul_assoc]
      exact congrFun (congrFun this j) i)
    (fun v hv => by
      have a := pA.dotProduct_mulVec_nonneg (Br *ᵥ v)
      have b : 0 < v ⬝ᵥ v := lt_of_le_of_ne (nn v) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
      rw [star_trivial] at a
      rw [qf]; positivity)
    (fun i => by
      have a := qf (Pi.single i 1)
      have b := up (Pi.single i 1)
      have c : (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
      have d : (Pi.single i 1 : Fin n → ℝ) ⬝ᵥ Q *ᵥ Pi.single i 1 = Q i i := by simp
      rw [c] at a b; rw [← d, a, le_div_iff₀ (by positivity)]
      field_simp; linarith)
  refine ⟨κ, k0, fun m e => ?_⟩
  set y := A *ᵥ (re e - m) with hy
  obtain ⟨sm, l, u⟩ := hk (s^2 • (Brᵀ *ᵥ y))
  have f : ∀ x : Fin n → ℤ, gs ((1 / s^2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (re x) * gs A' (re (e - B *ᵥ x) - m) =
      gs Q (re x - s^2 • (Brᵀ *ᵥ y)) * gs A (re e - m) := fun x => by
    have E : re e - m = S' *ᵥ y + s^2 • (Br *ᵥ (Brᵀ *ᵥ y)) := by
      rw [hS', sub_mulVec, smul_mulVec, ← mulVec_mulVec, sub_add_cancel, hy, mulVec_mulVec, i1, one_mulVec]
    obtain ⟨d, hd⟩ : ∃ d, re x = d + s^2 • (Brᵀ *ᵥ y) := ⟨re x - _, (sub_add_cancel _ _).symm⟩
    have r : re (e - B *ᵥ x) - m = S' *ᵥ y - Br *ᵥ d := by
      have : re (e - B *ᵥ x) - m = (re e - m) - Br *ᵥ re x := by
        ext i; simp [re, hB, mulVec, dotProduct]; ring
      rw [this, E, hd, mulVec_add, mulVec_smul]; abel
    have c : A' *ᵥ (S' *ᵥ y) = y := by rw [mulVec_mulVec, i3, one_mulVec]
    simp only [gs, ← exp_add, qf, ← hy, r]
    rw [hd, add_sub_cancel_right, E]
    congr 1
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, sA (S' *ᵥ y) (Br *ᵥ d), c, smul_mulVec, one_mulVec, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← adj _ y, dotProduct_comm (Brᵀ *ᵥ y) d]
    field_simp; ring
  have g0 : 0 ≤ gs A (re e - m) := (exp_pos _).le
  simp only [cv, f, tsum_mul_right]
  exact ⟨sm.mul_right _, mul_le_mul_of_nonneg_right l g0, mul_le_mul_of_nonneg_right u g0⟩

/-- total mass of cv = product of the two normalisers, so cv/∑cv is the law of e' + B e'' -/
theorem mass {n : ℕ} (s : ℝ) (A' : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ) (m : ι → ℝ)
    (sm : ∀ e, Summable fun x : Fin n → ℤ => gs ((1 / s^2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (re x) * gs A' (re (e - B *ᵥ x) - m)) :
    ∑' e, ENNReal.ofReal (cv s A' B m e) =
      (∑' x : Fin n → ℤ, ENNReal.ofReal (gs ((1 / s^2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (re x))) *
        ∑' e' : ι → ℤ, ENNReal.ofReal (gs A' (re e' - m)) := by
  have g0 : ∀ {κ : Type} [Fintype κ] (Q : Matrix κ κ ℝ) v, 0 ≤ gs Q v := fun _ _ => (exp_pos _).le
  simp only [cv, fun e => ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (g0 _ _) (g0 _ _)) (sm e), ENNReal.ofReal_mul (g0 _ _)]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
  congr 1; ext x
  rw [ENNReal.tsum_mul_left]; congr 1
  exact (Equiv.subRight (B *ᵥ x)).tsum_eq fun e' => ENNReal.ofReal (gs A' (re e' - m))

/-- The covariance condition of the hint reduction for any ring (M = multiplication matrix of the ρ's): noise (y,e) of widths (s2, 2s),
B = [-M; I] is killed by the hint map [I|M], and convN applies once s2 ≥ 2s‖M‖. -/
theorem hint_reduction_ring {n : ℕ} (s s2 β : ℝ) (hs : 0 < s) (h2 : 0 < s2) (M : Matrix ι (Fin n) ℝ)
    (hM : ∀ b, (Mᵀ *ᵥ b) ⬝ᵥ (Mᵀ *ᵥ b) ≤ β^2 * (b ⬝ᵥ b)) (h : 4 * s^2 * β^2 ≤ s2^2) :
    let Sg : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℝ := diagonal (Sum.elim (fun _ => s2^2) fun _ => (2 * s)^2)
    let B : Matrix (ι ⊕ Fin n) (Fin n) ℝ := fromRows (-M) 1
    Sg.PosDef ∧ (Sg - (2 * s^2) • (B * Bᵀ)).PosSemidef ∧ fromCols (1 : Matrix ι ι ℝ) M * B = 0 := by
  intro Sg B
  refine ⟨PosDef.diagonal (by rintro (i | i) <;> simp <;> positivity), posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun t => ?_⟩,
    by simp [B, fromCols_mul_fromRows]⟩
  · simp [IsHermitian, Sg]
  · obtain ⟨b, a, rfl⟩ : ∃ b a, t = Sum.elim b a := ⟨t ∘ .inl, t ∘ .inr, by simp⟩
    have e : Bᵀ *ᵥ Sum.elim b a = a - Mᵀ *ᵥ b := by
      simp [B, transpose_fromRows, neg_mulVec]; abel
    have e2 : Sum.elim b a ⬝ᵥ Sg *ᵥ Sum.elim b a = s2^2 * (b ⬝ᵥ b) + 4 * s^2 * (a ⬝ᵥ a) := by
      simp only [Sg, dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [star_trivial, sub_mulVec, dotProduct_sub, e2, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec,
      ← mulVec_transpose, e, smul_eq_mul]
    have h1 := hM b
    generalize Mᵀ *ᵥ b = c at *
    have k : (a - c) ⬝ᵥ (a - c) ≤ 2 * (a ⬝ᵥ a) + 2 * (c ⬝ᵥ c) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + c i)]
    have nn : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg s), mul_le_mul_of_nonneg_right h nn, mul_le_mul_of_nonneg_left h1 (sq_nonneg s)]
end GaussianConvolution
#print axioms GaussianConvolution.smoothN
#print axioms GaussianConvolution.convN
#print axioms GaussianConvolution.mass
#print axioms GaussianConvolution.hint_reduction_ring
