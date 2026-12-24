import Refine.Glaze.Proof.Nonce.Bounds
/-! # The centres against exact arithmetic -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

open _root_.Glaze (Elt times Checked)
open Matrix
variable {l k : ℕ} {t : Rest} {n : List R}

theorem product_comm (a b : R) : intProduct a b = intProduct b a := by
  refine congrArg Vector.ofFn (funext fun i => ?_)
  rw [← Equiv.sum_comp (Equiv.subLeft i)]
  refine sum_congr rfl fun e _ => ?_
  have : i - e ≤ i ↔ e ≤ i := by
    have := i.isLt; have := e.isLt
    rw [Fin.le_def, Fin.le_def, Fin.val_sub]; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, this]
  split_ifs <;> ring
theorem times_real (a b : R) (c d : ℝ) (i : Fin 256) : (times (real a c) *ᵥ real b d) i = ((intProduct a b)[i] : ℤ) / (c * d) := by
  simp only [mulVec, dotProduct, times, real, intProduct, Fin.getElem_fin, Vector.getElem_ofFn]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring
theorem times_adjoint (a : R) (c : ℝ) : (times (real a c))ᵀ = times (real (adjoint a) c) := by
  ext i e
  have get (m : Fin 256) : (adjoint a)[m] = if m = 0 then a[0] else -a[-m] := by
    rw [get_fin, adjoint, ofFn_get _ _ m.isLt]
  simp only [transpose_apply, times, real, get, neg_sub]
  rcases lt_trichotomy i e with h | rfl | h
  · rw [if_pos h.le, if_neg (not_le.2 h), if_neg (sub_ne_zero.2 h.ne)]; push_cast; ring
  · simp
  · rw [if_neg (not_le.2 h), if_pos h.le, if_neg (sub_ne_zero.2 h.ne')]; push_cast; ring
/-- A product with a vector whose entries are at most M in size. -/
theorem times_bound (a : Elt) (A M : ℝ) (hA : 0 ≤ A) (h : ∑ e, a e ^ 2 ≤ A ^ 2) (v : Elt) (hv : ∀ e, |v e| ≤ M) (i : Fin 256) :
    |(times a *ᵥ v) i| ≤ 16 * A * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv 0)
  refine abs_le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq univ (times a i) v).trans ?_) (by positivity)
  have h1 : ∑ e, times a i e ^ 2 = ∑ e, a e ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.subLeft i) fun e => a e ^ 2]
    refine sum_congr rfl fun e _ => ?_
    rw [times, Equiv.subLeft_apply]
    split_ifs <;> ring
  have h2 : ∑ e, v e ^ 2 ≤ 256 * M ^ 2 := by
    refine (sum_le_card_nsmul _ _ (M ^ 2) fun e _ => ?_).trans (by simp)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv e) 2
  rw [h1]
  calc _ ≤ A ^ 2 * (256 * M ^ 2) := mul_le_mul h h2 (by positivity) (by positivity)
    _ = _ := by ring
theorem times_le (a : R) (c A M : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (h : (Glaze.sq a.toList : ℝ) ≤ (c * A) ^ 2) (v : Elt)
    (hv : ∀ e, |v e| ≤ M) (i : Fin 256) : |(times (real a c) *ᵥ v) i| ≤ 16 * A * M := by
  refine times_bound _ A M hA ?_ v hv i
  rw [sq_range, ← Fin.sum_univ_eq_sum_range (fun e => a[e]! ^ 2)] at h
  simp only [real, div_pow, get_fin]
  rw [← sum_div, div_le_iff₀ (by positivity)]
  push_cast at h
  linarith
theorem cut_near (x d : ℤ) (hd : 0 < d) : |((x.tdiv d : ℤ) : ℝ) - x / d| ≤ 1 := by
  have e := Int.mul_tdiv_add_tmod x d
  have h1 := Int.tmod_lt_of_pos x hd
  have h2 := Int.lt_tmod_of_pos x hd
  have d' : (0 : ℝ) < d := by exact_mod_cast hd
  have e' : (x : ℝ) = d * (x.tdiv d : ℤ) + (x.tmod d : ℤ) := by exact_mod_cast e.symm
  have h1 : ((x.tmod d : ℤ) : ℝ) < d := by exact_mod_cast h1
  have h2 : -(d : ℝ) < (x.tmod d : ℤ) := by exact_mod_cast h2
  rw [show ((x.tdiv d : ℤ) : ℝ) - x / d = -((x.tmod d : ℤ) / d) by rw [e']; field_simp; ring, abs_neg, abs_div, abs_of_pos d',
    div_le_one d', abs_le]
  exact ⟨h2.le, h1.le⟩
theorem weighed_near (h : KeyIn l k t) (i : Fin 256) : |real (weighed l k t n) (2 ^ 96) i - exactW l k t n i| ≤ 3 / 2 ^ 96 := by
  obtain ⟨p1, p2, p0⟩ := h.positive
  have hs := h.scale.1
  have one (a b : ℕ) (v : ℕ × ℕ) (p : 0 < v.1) (hv : ∀ j ∈ Ico a b, t.var l j = v) : |(cut t n a b v i : ℝ) - 2 ^ 96 * ∑ j ∈ Ico a b,
      ((((t.var l j).2 : ℝ) / (t.var l j).1) • (times (real t.x[j]! t.scale))ᵀ *ᵥ real n[j]! 1) i| ≤ 1 := by
    have n1 : (0 : ℤ) < v.1 := by omega
    convert cut_near (part t n a b i * (v.2 * 2 ^ 96)) (v.1 * t.scale) (by positivity) using 3
    · rfl
    rw [part]
    push_cast
    rw [sum_mul, sum_div, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hv j hj, Pi.smul_apply, times_adjoint, times_real, smul_eq_mul]
    ring
  have c1 := abs_le.1 (one 0 l t.v₁ p1 fun _ => var_one)
  rw [exactW, Finset.sum_apply, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le l) (Nat.le_add_right l k),
    real, get_fin, weighed, ofFn_get _ _ i.isLt, Int.cast_add, abs_le]
  split_ifs with e
  · have c2 := abs_le.1 (one l (l + k) t.v₂ p2 fun _ => var_same e)
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  · have := (h.wide.resolve_left e).2
    have c2 := abs_le.1 (one l (l + 1) t.v₀ p0 fun _ => var_at)
    have c3 := abs_le.1 (one (l + 1) (l + k) t.v₂ p2 fun _ => var_two)
    rw [← sum_Ico_consecutive _ (Nat.le_succ l) (by omega : l + 1 ≤ l + k), Int.cast_add]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

theorem shift_near (h : KeyIn l k t) (g : List ℤ) (i : Fin 256) : |(t.scale : ℝ) * (real (shift l k t g n) (2 ^ 80) i) -
    (times (real t.inverse (2 ^ 96 / t.scale)) *ᵥ (fun e => g[e.val]! / 2 ^ 80) -
      times (real t.phi (2 ^ 96 / t.scale)) *ᵥ exactW l k t n) i| ≤ t.scale / 2 ^ 80 + 27 / 2 ^ 75 := by
  have hs : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have e1 : (fun e : Fin 256 => (g[e.val]! : ℝ) / 2 ^ 80) = real (lifted g) (2 ^ 96) := funext fun e => by
    rw [real, get_fin, lifted, ofFn_get _ _ e.isLt]; push_cast; ring
  have e2 : exactW l k t n = real (weighed l k t n) (2 ^ 96) - (real (weighed l k t n) (2 ^ 96) - exactW l k t n) := by abel
  have h1 := times_le t.phi (2 ^ 96 / t.scale) (9 * 2 ^ 17) (3 / 2 ^ 96) (by positivity) (by positivity) (by
    have : (t.scale : ℝ) ^ 2 * Glaze.sq t.phi.toList ≤ (9 * 2 ^ 113) ^ 2 := by exact_mod_cast h.phi
    rw [show ((2 : ℝ) ^ 96 / t.scale * (9 * 2 ^ 17)) ^ 2 = (9 * 2 ^ 113) ^ 2 / t.scale ^ 2 by field_simp, le_div_iff₀ (by positivity)]
    linarith) (real (weighed l k t n) (2 ^ 96) - exactW l k t n) (weighed_near h) i
  rw [e1, e2, mulVec_sub, Pi.sub_apply, Pi.sub_apply, times_real, times_real, real, get_fin, get_fin, get_fin, shift_get _ i.isLt,
    product_comm t.inverse, product_comm t.phi]
  have h2 : |(2 ^ 96 * (wide t.inverse (lifted g))[i.val]! - (intProduct (lifted g) t.inverse)[i.val]! : ℝ)| ≤ 2 ^ 103 := by
    exact_mod_cast wide_near t.inverse (lifted g) i i.isLt
  have h3 : |(2 ^ 96 * (wide t.phi (weighed l k t n))[i.val]! - (intProduct (weighed l k t n) t.phi)[i.val]! : ℝ)| ≤ 2 ^ 103 := by
    exact_mod_cast wide_near t.phi (weighed l k t n) i i.isLt
  have h4 := roundedUp_near ((wide t.inverse (lifted g))[i.val]! - (wide t.phi (weighed l k t n))[i.val]!) 16 (by norm_num)
  generalize roundedUp _ 16 = u at *
  generalize (wide t.inverse (lifted g))[i.val]! = a at *
  generalize (wide t.phi (weighed l k t n))[i.val]! = b at *
  generalize (intProduct (lifted g) t.inverse)[i.val]! = A at *
  generalize (intProduct (weighed l k t n) t.phi)[i.val]! = B at *
  generalize (times _ *ᵥ (_ - exactW l k t n)) i = z at *
  have h4 : |(2 ^ 16 * u - (a - b) : ℝ)| ≤ 2 ^ 15 := by exact_mod_cast h4
  have : |(u / 2 ^ 80 - (A - B) / 2 ^ 192 : ℝ)| ≤ 1 / 2 ^ 80 := by
    rw [abs_le] at *
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  rw [show (t.scale : ℝ) * (u / 2 ^ 80) - (A / (2 ^ 96 / t.scale * 2 ^ 96) - (B / (2 ^ 96 / t.scale * 2 ^ 96) - z)) =
    t.scale * (u / 2 ^ 80 - (A - B) / 2 ^ 192) - z by field_simp; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ (h1.trans (by norm_num)))
  rw [abs_mul, abs_of_pos (by positivity), div_eq_mul_one_div (t.scale : ℝ)]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem near : Near := by
  intro l k t g n h _ j hj i
  have hs : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have h1 := times_le t.x[j]! t.scale (2 ^ 11) _ (by positivity) (by positivity) (by exact_mod_cast (h.rest j hj).2) _
    (shift_near (n := n) h g) i
  have h2 := roundedUp_near (intProduct (shift l k t g n) t.x[j]!)[i.val]! 16 (by norm_num)
  have e : (fun i => (t.scale : ℝ) * real (shift l k t g n) (2 ^ 80) i) = real (shift l k t g n) (2 ^ 80 / t.scale) :=
    funext fun i => by rw [real, real]; field_simp
  rw [get_fin, centres_get hj _ i.isLt, exact, Pi.add_apply, real, get_fin]
  generalize times (real t.inverse _) *ᵥ _ - _ = E at *
  rw [show (fun i => (t.scale : ℝ) * real (shift l k t g n) (2 ^ 80) i - E i) = real (shift l k t g n) (2 ^ 80 / t.scale) - E by
    rw [← e]; rfl, mulVec_sub, Pi.sub_apply, times_real, get_fin, product_comm,
    show (t.scale : ℝ) * (2 ^ 80 / t.scale) = 2 ^ 80 by field_simp] at h1
  generalize roundedUp _ 16 = u at *
  generalize (intProduct (shift l k t g n) t.x[j]!)[i.val]! = P at *
  have h2 : |(2 ^ 16 * u - P : ℝ)| ≤ 2 ^ 15 := by exact_mod_cast h2
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem times_sub (a b : Elt) : times (a - b) = times a - times b := by
  ext i e
  simp only [times, Matrix.sub_apply, Pi.sub_apply]
  split_ifs <;> ring
theorem asModel : AsModel := by
  rintro l k t n M c φ g ε₁ ε₂ G h hn hp ⟨p1, p2, ⟨ι, hi, h1⟩, h2⟩ hg noise p
  have hs : (1 : ℝ) ≤ t.scale := by exact_mod_cast h.scale.1
  have row (v : Elt) : (M.matrix *ᵥ v) p = (times (real t.x[p.divNat.val]! t.scale) *ᵥ v) p.modNat := by rw [← hp]; rfl
  have hW (e : Fin 256) : |exactW l k t n e| ≤ 2 ^ 8 := by
    have a := abs_le.1 (weighed_near (n := n) h e)
    have b : |(((weighed l k t n)[e.val]! : ℤ) : ℝ)| ≤ 2 ^ 101 := by exact_mod_cast weighed_le h hn e e.isLt
    rw [real, get_fin] at a
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have b1 := times_bound (real t.inverse (2 ^ 96 / t.scale) - ι) ε₁ G p1 h1 (fun e => g e.castSucc) fun e => hg _
  have b2 := times_bound (real t.phi (2 ^ 96 / t.scale) - φ) ε₂ _ p2 h2 _ hW
  have b3 := times_le t.x[p.divNat.val]! t.scale (2 ^ 11) _ (by positivity) (by positivity)
    (by exact_mod_cast (h.rest _ p.divNat.isLt).2) (times (real t.inverse (2 ^ 96 / t.scale) - ι) *ᵥ (fun e => g e.castSucc) -
      times (real t.phi (2 ^ 96 / t.scale) - φ) *ᵥ exactW l k t n) (fun e => (abs_sub _ _).trans (add_le_add (b1 e) (b2 e))) p.modNat
  have e : (M.party c).nonce g noise p = ((M.matrix * (times M.kappa)⁻¹) *ᵥ fun e => g e.castSucc) p +
    (real n[p.divNat.val]! 1 p.modNat - (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p) := rfl
  rw [e, ← mulVec_mulVec, ← hi, row, row, exact]
  simp only [times_sub, sub_mulVec, mulVec_sub, Pi.sub_apply, Pi.add_apply] at b3 ⊢
  rw [abs_le] at b3 ⊢
  constructor <;> linarith [b3.1, b3.2]

theorem weighted : Weighted := by
  intro l k t n M hp hd
  have inv : M.cov₀⁻¹ = diagonal fun i => (M.dev i.divNat ^ 2)⁻¹ := inv_eq_left_inv (by
    rw [Checked.cov₀, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (pow_ne_zero 2 (hd _).1.ne')))
  funext e
  rw [inv, exactW, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun j => ((((t.var l j).2 : ℝ) / (t.var l j).1) •
    (times (real t.x[j]! t.scale))ᵀ *ᵥ real n[j]! 1) e), ← mulVec_mulVec]
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : (finProdFinEquiv (j, i)).divNat = j := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, i))
  have b : (finProdFinEquiv (j, i)).modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, i))
  rw [Finset.sum_eq_single (finProdFinEquiv (j, i)) (fun _ _ h => by rw [diagonal_apply_ne' _ h, zero_mul])
    (fun h => (h (Finset.mem_univ _)).elim), diagonal_apply_eq, Checked.matrix, a, b, hp, (hd j).2, inv_div]
  ring

theorem fills : Fills := by
  intro r M c φ hd hφ h L
  have unit : IsUnit M.cov₀.det := by
    rw [Checked.cov₀, det_diagonal]
    exact (prod_ne_zero_iff.2 fun i _ => pow_ne_zero 2 (hd _).ne').isUnit
  have sym : M.cov₀ᵀ = M.cov₀ := diagonal_transpose _
  have l1 := nonsing_inv_mul _ unit
  have l2 := mul_nonsing_inv _ unit
  have lift : (M.party c).lift * (M.party c).liftᵀ = M.matrix * ((times M.kappa)⁻¹ * ((times M.kappa)⁻¹)ᵀ) * M.matrixᵀ := by
    show M.matrix * (times M.kappa)⁻¹ * (M.matrix * (times M.kappa)⁻¹)ᵀ = _
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have tr : Lᵀ = 1 - M.cov₀⁻¹ * (M.matrix * times φ * M.matrixᵀ) := by
    simp only [L, transpose_sub, transpose_one, transpose_mul, transpose_transpose, transpose_nonsing_inv, sym, hφ, Matrix.mul_assoc]
  rw [lift, ← h, tr]
  simp only [L]
  generalize M.cov₀⁻¹ = D at *
  generalize M.cov₀ = S at *
  have e : M.matrix * (2 • times φ - times φ * (M.matrixᵀ * D * M.matrix) * times φ) * M.matrixᵀ =
      2 • (M.matrix * times φ * M.matrixᵀ) - M.matrix * times φ * M.matrixᵀ * D * (M.matrix * times φ * M.matrixᵀ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e]
  generalize M.matrix * times φ * M.matrixᵀ = T
  rw [sub_mul, one_mul, mul_assoc T D S, l1, mul_one, sub_mul, mul_sub, mul_sub, mul_one, mul_one, ← mul_assoc S, l2, one_mul,
    ← mul_assoc T, two_smul]
  abel

theorem joins : Joins := by
  intro l k t n M c φ g ε₁ ε₂ G h hn hp hd hs hφ he hg L
  refine ⟨fills _ M c φ (fun p => (hd p).1) hφ he, fun p => ?_⟩
  have a := near l k t g n h hn.1 _ p.divNat.isLt p.modNat
  have b := asModel l k t n M c φ (WithLp.toLp 2 fun e => ((g[e.val]! : ℤ) : ℝ) / 2 ^ 80) ε₁ ε₂ G h hn hp hs (fun e => hg e e.isLt) p
  have e : (L *ᵥ fun p => real n[p.divNat.val]! 1 p.modNat) = fun p => real n[p.divNat.val]! 1 p.modNat -
      (M.matrix *ᵥ (times φ *ᵥ exactW l k t n)) p := by
    rw [weighted l k t n M hp hd, mulVec_mulVec, mulVec_mulVec, sub_mulVec, one_mulVec]
    simp only [Matrix.mul_assoc]
    rfl
  rw [e]
  exact (abs_sub_le _ _ _).trans (add_le_add a b)

end Refine.Glaze.Nonce
