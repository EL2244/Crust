import Mathlib
/-! The algebra of trial decryption (Lemma 8, Theorem 1), and a rank bound that compares linear tests for equality and for inequality. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
open Finset Matrix BigOperators
namespace TrialDecryptCores

/-! ## Rank bound (one field) -/
section RankBound
variable {F : Type*} [Field F] {X Y : Type*} [Fintype X] [Fintype Y]

/-- a test `⟨W_x, φ_y⟩` with C coordinates has rank ≤ C ... -/
theorem rank_le_of_factor {C : Type*} [Fintype C] (M : Matrix X Y F) (W : X → C → F)
    (φ : Y → C → F) (h : ∀ x y, M x y = ∑ c, W x c * φ y c) : M.rank ≤ Fintype.card C := by
  classical
  have : M = (Matrix.of W) * (Matrix.of φ)ᵀ := by
    ext x y; simp [Matrix.mul_apply, h]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- ... and every matrix is such a test with exactly rank-many coordinates. -/
theorem exists_factor_rank (M : Matrix X Y F) :
    ∃ (W : X → Fin M.rank → F) (φ : Y → Fin M.rank → F), ∀ x y, M x y = ∑ c, W x c * φ y c := by
  classical
  let U : Submodule F (X → F) := LinearMap.range M.mulVecLin
  let b : Module.Basis (Fin M.rank) F U := Module.finBasis F U
  have hcol : ∀ y, (fun x => M x y) ∈ U := fun y => ⟨Pi.single y 1, by ext x; simp⟩
  refine ⟨fun x c => (b c : X → F) x, fun y c => b.repr ⟨_, hcol y⟩ c, fun x y => ?_⟩
  have h1 := congrArg (fun u : U => (u : X → F) x) (b.sum_repr ⟨_, hcol y⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  rw [← h1]; exact sum_congr rfl fun c _ => mul_comm _ _

theorem rank_hadamard_prod_le {J : Type*} [Fintype J] (M : J → Matrix X Y F) :
    (Matrix.of fun x y => ∏ i, M i x y).rank ≤ ∏ i, (M i).rank := by
  classical
  choose W φ h using fun i => exists_factor_rank (M i)
  have := rank_le_of_factor (C := ∀ i, Fin (M i).rank) (Matrix.of fun x y => ∏ i, M i x y)
    (fun x c => ∏ i, W i x (c i)) (fun y c => ∏ i, φ i y (c i)) (fun x y => by
      simp only [Matrix.of_apply, ← prod_mul_distrib]
      rw [prod_congr rfl fun i _ => h i x y, Finset.prod_univ_sum]
      simp)
  simpa using this

/-- If the AND of J nonzero-patterns is equality on X, then `|X| ≤ ∏ rank`. -/
theorem and_pattern_rank {J : Type*} [Fintype J] (M : J → Matrix X X F)
    (h : ∀ x y, (∀ i, M i x y ≠ 0) ↔ x = y) : Fintype.card X ≤ ∏ i, (M i).rank := by
  classical
  refine le_trans (le_of_eq ?_) (rank_hadamard_prod_le M)
  have hd : (Matrix.of fun x y => ∏ i, M i x y) = Matrix.diagonal fun x => ∏ i, M i x x := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have : ¬ ∀ i, M i x y ≠ 0 := fun hh => hxy ((h x y).mp hh)
      push Not at this
      obtain ⟨i, hi⟩ := this
      simp only [Matrix.of_apply, Matrix.diagonal_apply_ne _ hxy]
      exact prod_eq_zero (mem_univ i) hi
  rw [hd, Matrix.rank_of_isUnit]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun x _ => prod_ne_zero_iff.mpr fun i _ => (h x x).mpr rfl i

/-- The same bound as tests: `⟨W_i(x), φ_i(y)⟩ ≠ 0` with C_i coordinates. -/
theorem and_pattern_tests {J : Type*} [Fintype J] (C : J → ℕ) (W φ : ∀ i, X → Fin (C i) → F)
    (h : ∀ x y, (∀ i, ∑ c, W i x c * φ i y c ≠ 0) ↔ x = y) : Fintype.card X ≤ ∏ i, C i := by
  refine (and_pattern_rank (fun i => Matrix.of fun x y => ∑ c, W i x c * φ i y c) h).trans ?_
  refine prod_le_prod' fun i _ => ?_
  simpa using rank_le_of_factor (Matrix.of fun x y => ∑ c, W i x c * φ i y c) (W i) (φ i)
    (fun _ _ => rfl)

/-- Inequality has rank ≤ 2 when X embeds in the field, which holds when |X| ≤ |F|. -/
theorem ineq_rank_le_two (ι : X → F) (hι : Function.Injective ι) :
    ∃ M : Matrix X X F, (∀ x y, M x y ≠ 0 ↔ x ≠ y) ∧ M.rank ≤ 2 := by
  refine ⟨Matrix.of fun x y => ι x - ι y, fun x y => by simp [sub_eq_zero, hι.eq_iff], ?_⟩
  simpa using rank_le_of_factor (C := Fin 2) (Matrix.of fun x y => ι x - ι y)
    (fun x => ![ι x, 1]) (fun y => ![1, -ι y]) (fun x y => by simp [sub_eq_add_neg])

/-- ... and not less once |X| ≥ 2. -/
theorem ineq_rank_ge_two (M : Matrix X X F) (h : ∀ x y, M x y ≠ 0 ↔ x ≠ y) (x y : X)
    (hxy : x ≠ y) : 2 ≤ M.rank := by
  by_contra hlt
  obtain ⟨W, φ, hf⟩ := exists_factor_rank M
  have hxx : M x x = 0 := by by_contra hh; exact (h x x).mp hh rfl
  have h1 := (h x y).mpr hxy
  have h2 := (h y x).mpr hxy.symm
  rw [hf] at hxx h1 h2
  have : Subsingleton (Fin M.rank) := Fin.subsingleton_iff_le_one.mpr (by omega)
  obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero h1
  rw [Fintype.sum_subsingleton _ c] at hxx h2
  rcases mul_eq_zero.mp hxx with h0 | h0
  · exact hc (by simp [h0])
  · exact h2 (by simp [h0])
end RankBound

/-- Inequality is one test with two coordinates when X embeds in the projective line over F (so |X| ≤ |F| + 1). -/
theorem ineq_two_tests {F X : Type*} [Field F] (ι : X → Option F) (hι : Function.Injective ι) :
    ∃ W φ : X → Fin 2 → F, ∀ x y, (∑ c, W x c * φ y c ≠ 0) ↔ x ≠ y := by
  refine ⟨fun x => (ι x).elim ![1, 0] (fun a => ![a, 1]),
    fun y => (ι y).elim ![0, -1] (fun a => ![1, -a]), fun x y => ?_⟩
  rw [← hι.ne_iff]
  cases hx : ι x <;> cases hy : ι y <;> simp [hx, hy, add_neg_eq_zero]

/-! ## Trial decryption: the identity and its worst-case bound -/
section TrialDecryptLeaf
variable {R : Type*} [CommRing R] {ρ L : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype L]

/-- General identity at the leaf j = z. `μ l` stands for `b·μ_(z_l)`; `y` is the leaf value,
`y'` what the wallet subtracts (non-membership: τ p; lookup: P_(i,a); decision tree: 0); in the lookup `f` absorbs `-e'_a`. -/
theorem td_identity {W : Type*} [AddCommGroup W] (Win : R →+ W)
    (B : L → Matrix ρ ρ R) (μ : L → R) (v e c : L → ρ → R) (s lam root y y' : ρ → R) (f D : W)
    (hroot : root = y + ∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ v l - lam)
    (hc : ∀ l, c l = s ᵥ* (B l - μ l • (1 : Matrix ρ ρ R)) + e l)
    (hD : D = Win (s ⬝ᵥ (root - y')) + f) :
    D - Win (∑ l, c l ⬝ᵥ v l) =
      Win (s ⬝ᵥ (y - y')) + (f - Win (∑ l, e l ⬝ᵥ v l + s ⬝ᵥ lam)) := by
  have h1 : ∑ l, c l ⬝ᵥ v l =
      s ⬝ᵥ (∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ v l) + ∑ l, e l ⬝ᵥ v l := by
    rw [dotProduct_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [hc, add_dotProduct, dotProduct_mulVec]
  rw [hD, h1, hroot]
  simp only [dotProduct_sub, dotProduct_add, map_add, map_sub]
  abel

/-- On a false input (`y = y'`) the tested value is `f - Win(eV + s lam)`. -/
theorem td_false_input {W : Type*} [AddCommGroup W] (Win : R →+ W)
    (B : L → Matrix ρ ρ R) (μ : L → R) (v e c : L → ρ → R) (s lam root y : ρ → R) (f D : W)
    (hroot : root = y + ∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ v l - lam)
    (hc : ∀ l, c l = s ᵥ* (B l - μ l • (1 : Matrix ρ ρ R)) + e l)
    (hD : D = Win (s ⬝ᵥ (root - y)) + f) :
    D - Win (∑ l, c l ⬝ᵥ v l) = f - Win (∑ l, e l ⬝ᵥ v l + s ⬝ᵥ lam) := by
  rw [td_identity Win B μ v e c s lam root y y f D hroot hc hD]; simp

/-- negacyclic convolution of integer coefficient vectors -/
def nconv {d : ℕ} [NeZero d] (x y : Fin d → ℤ) (k : Fin d) : ℤ :=
  ∑ j, x j * ((if j ≤ k then 1 else -1) * y (k - j))

/-- the ring element with integer coefficients x, ξ the class of X -/
def ev {d : ℕ} (ξ : R) (x : Fin d → ℤ) : R := ∑ j, (x j : R) * ξ ^ (j : ℕ)

theorem ev_mul {d : ℕ} [NeZero d] (ξ : R) (hξ : ξ ^ d = -1) (x y : Fin d → ℤ) :
    ev ξ x * ev ξ y = ev ξ (nconv x y) := by
  unfold ev nconv
  simp only [Int.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight j)
    (fun k : Fin d => ((x j * ((if j ≤ k then 1 else -1) * y (k - j)) : ℤ) : R) * ξ ^ (k : ℕ))]
  refine sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hi := i.2; have hj := j.2
  by_cases hlt : (i : ℕ) + j < d
  · have hv : ((i + j : Fin d) : ℕ) = i + j := by rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
    have : j ≤ i + j := by rw [Fin.le_def, hv]; omega
    simp only [this, ↓reduceIte]
    rw [hv]; push_cast; ring
  · have hv : ((i + j : Fin d) : ℕ) = i + j - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have : ¬ j ≤ i + j := by rw [Fin.le_def, hv]; omega
    have hp : ξ ^ (j : ℕ) * ξ ^ (i : ℕ) = - ξ ^ ((i : ℕ) + j - d) := by
      rw [← pow_add, show (j : ℕ) + i = d + (i + j - d) by omega, pow_add, hξ]; ring
    simp only [this, ↓reduceIte]
    rw [hv]; push_cast
    linear_combination ((x j : R) * (y i : R)) * hp

/-- Cauchy–Schwarz: a coefficient of `Σ_i x_i y_i` is an inner product with a signed rotation. -/
theorem nconv_sq_le {d : ℕ} [NeZero d] {T : Type*} [Fintype T] (x y : T → Fin d → ℤ) (k : Fin d) :
    (∑ i, nconv (x i) (y i) k) ^ 2 ≤ (∑ i, ∑ j, x i j ^ 2) * (∑ i, ∑ j, y i j ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (T × Fin d)) (fun p => x p.1 p.2)
    (fun p => (if p.2 ≤ k then 1 else -1) * y p.1 (k - p.2))
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft k) (fun j => y i j ^ 2)]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- End to end for one released coefficient: in any ring with `ξ^d = -1` and a coefficient map
to `ZMod q`, with `|e|₂ ≤ Be`, `|V|₂ ≤ Bv`, `|s|₂ ≤ Bs`, `|lam|₂ ≤ Bl`, `|f| ≤ Bf`, on a false input
the tested value has an integer representative of size ≤ `Be·Bv + Bs·Bl + Bf`. -/
theorem td_false_input_bound {d q : ℕ} [NeZero d] (ξ : R) (hξ : ξ ^ d = -1) (k : Fin d)
    (co : R →+ ZMod q) (hco : ∀ x : Fin d → ℤ, co (ev ξ x) = (x k : ZMod q))
    (B : L → Matrix ρ ρ R) (μ : L → R) (c : L → ρ → R) (root y : ρ → R) (D : ZMod q)
    (v e : L → ρ → Fin d → ℤ) (s lam : ρ → Fin d → ℤ) (f : ℤ) (Be Bv Bs Bl Bf : ℝ)
    (hBe : 0 ≤ Be) (hBv : 0 ≤ Bv) (hBs : 0 ≤ Bs) (hBl : 0 ≤ Bl)
    (hroot : root = y + ∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ (fun r => ev ξ (v l r))
      - fun r => ev ξ (lam r))
    (hc : ∀ l, c l = (fun r => ev ξ (s r)) ᵥ* (B l - μ l • (1 : Matrix ρ ρ R))
      + fun r => ev ξ (e l r))
    (hD : D = co ((fun r => ev ξ (s r)) ⬝ᵥ (root - y)) + (f : ZMod q))
    (hen : ((∑ l, ∑ r, ∑ j, e l r j ^ 2 : ℤ) : ℝ) ≤ Be ^ 2)
    (hvn : ((∑ l, ∑ r, ∑ j, v l r j ^ 2 : ℤ) : ℝ) ≤ Bv ^ 2)
    (hsn : ((∑ r, ∑ j, s r j ^ 2 : ℤ) : ℝ) ≤ Bs ^ 2)
    (hln : ((∑ r, ∑ j, lam r j ^ 2 : ℤ) : ℝ) ≤ Bl ^ 2)
    (hf : |(f : ℝ)| ≤ Bf) :
    ∃ n : ℤ, D - co (∑ l, c l ⬝ᵥ fun r => ev ξ (v l r)) = (n : ZMod q) ∧
      |(n : ℝ)| ≤ Be * Bv + Bs * Bl + Bf := by
  rw [td_false_input co B μ _ _ c _ _ root y _ D hroot hc hD]
  have key : ∀ (a X Y : ℤ) (BX BY : ℝ), 0 ≤ BX → 0 ≤ BY → 0 ≤ X → 0 ≤ Y →
      a ^ 2 ≤ X * Y → (X : ℝ) ≤ BX ^ 2 → (Y : ℝ) ≤ BY ^ 2 → |(a : ℝ)| ≤ BX * BY := by
    intro a X Y BX BY hBX hBY hX0 hY0 h hX hY
    have h2 : ((a ^ 2 : ℤ) : ℝ) ≤ ((X * Y : ℤ) : ℝ) := Int.cast_le.mpr h
    rw [Int.cast_mul, Int.cast_pow] at h2
    have h1 : (a : ℝ) ^ 2 ≤ (BX * BY) ^ 2 := by
      rw [mul_pow]
      exact h2.trans (mul_le_mul hX hY (by exact_mod_cast hY0) (sq_nonneg _))
    exact abs_le_of_sq_le_sq' h1 (mul_nonneg hBX hBY) |> abs_le.mpr
  have hcs1 := nconv_sq_le (fun p : L × ρ => e p.1 p.2) (fun p : L × ρ => v p.1 p.2) k
  simp only [Fintype.sum_prod_type] at hcs1
  have hcs2 := nconv_sq_le s lam k
  refine ⟨f - (∑ l, ∑ r, nconv (e l r) (v l r) k + ∑ r, nconv (s r) (lam r) k), ?_, ?_⟩
  · simp only [dotProduct, ev_mul ξ hξ, map_add, map_sum, hco]
    push_cast; ring
  · have ha := key _ _ _ Be Bv hBe hBv (by positivity) (by positivity) hcs1 hen hvn
    have hb := key _ _ _ Bs Bl hBs hBl (by positivity) (by positivity) hcs2 hsn hln
    rw [Int.cast_sub, Int.cast_add]
    obtain ⟨ha1, ha2⟩ := abs_le.mp ha
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    obtain ⟨hf1, hf2⟩ := abs_le.mp hf
    exact abs_le.mpr ⟨by linarith, by linarith⟩
end TrialDecryptLeaf

/-! ## The ring hypotheses are met; the Toeplitz map of the packed masks -/
section RingAndToeplitz
open Polynomial in
/-- `R_q = Z_q[X]/(X^d+1)` satisfies the hypotheses of `td_false_input_bound`. -/
theorem ring_instance (d q : ℕ) [NeZero d] [Fact (1 < q)] (k : Fin d) :
    (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])) ^ d = -1 ∧
    ∃ co : AdjoinRoot (X ^ d + C 1 : (ZMod q)[X]) →+ ZMod q,
      ∀ x : Fin d → ℤ, co (ev (AdjoinRoot.root _) x) = (x k : ZMod q) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hm : (X ^ d + C 1 : (ZMod q)[X]).Monic := monic_X_pow_add_C 1 hd
  constructor
  · have h := AdjoinRoot.mk_self (f := (X ^ d + C 1 : (ZMod q)[X]))
    rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at h
    exact eq_neg_of_add_eq_zero_left h
  · refine ⟨((lcoeff (ZMod q) k) ∘ₗ AdjoinRoot.modByMonicHom hm).toAddMonoidHom, fun x => ?_⟩
    have h1 : ev (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])) x =
        AdjoinRoot.mk _ (∑ j : Fin d, C ((x j : ℤ) : ZMod q) * X ^ (j : ℕ)) := by
      unfold ev
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_intCast]
    have h2 : (∑ j : Fin d, C ((x j : ℤ) : ZMod q) * X ^ (j : ℕ)).degree <
        (X ^ d + C 1 : (ZMod q)[X]).degree := by
      rw [degree_X_pow_add_C (Nat.pos_of_ne_zero hd)]
      exact degree_sum_fin_lt _
    rw [h1]
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk,
      lcoeff_apply]
    rw [(modByMonic_eq_self_iff hm).mpr h2, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single k (fun j _ hj => if_neg fun hh => hj (Fin.ext hh).symm) (by simp)]
    simp

open Polynomial in
/-- In `R_q`, multiplying by `X^(2d-i) = X^(-i)` shifts coefficients down by `i` when `t + i < d`. -/
theorem shift_coeff (d q : ℕ) [NeZero d] [Fact (1 < q)] (t i : ℕ) (hti : t + i < d)
    (r : AdjoinRoot (X ^ d + C 1 : (ZMod q)[X])) :
    ((lcoeff (ZMod q) t).comp (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d))))
        (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ (2 * d - i) * r) =
      ((lcoeff (ZMod q) (t + i)).comp
        (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d)))) r := by
  have hm : (X ^ d + C 1 : (ZMod q)[X]).Monic := monic_X_pow_add_C 1 (NeZero.ne d)
  have hξ : (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])) ^ d = -1 :=
    (ring_instance d q ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩).1
  have hcoef : ∀ m n : ℕ, m < d →
      ((lcoeff (ZMod q) n).comp (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d))))
        (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ m) = if n = m then 1 else 0 := by
    intro m n hmd
    rw [LinearMap.comp_apply, lcoeff_apply, ← AdjoinRoot.mk_X, ← map_pow,
      AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr ?_, coeff_X_pow]
    rw [degree_X_pow, degree_X_pow_add_C (Nat.pos_of_ne_zero (NeZero.ne d))]
    exact_mod_cast hmd
  have key : ((lcoeff (ZMod q) t).comp
        (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d)))).comp
        (LinearMap.mulLeft (ZMod q) (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ (2 * d - i))) =
      (lcoeff (ZMod q) (t + i)).comp
        (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d))) := by
    refine (AdjoinRoot.powerBasis' hm).basis.ext fun j => ?_
    have hj : (j : ℕ) < d := by
      have := j.2
      simp only [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_add_C] at this
      exact this
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, ← pow_add, hcoef j (t + i) hj]
    by_cases hij : i ≤ (j : ℕ)
    · have h1 : AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ (2 * d - i + (j : ℕ)) =
          AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ ((j : ℕ) - i) := by
        rw [show 2 * d - i + (j : ℕ) = d + d + ((j : ℕ) - i) by omega, pow_add, pow_add, hξ]
        ring
      rw [h1, hcoef ((j : ℕ) - i) t (by omega)]
      split_ifs <;> first | rfl | omega
    · have h1 : AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ (2 * d - i + (j : ℕ)) =
          -AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X]) ^ (d - i + (j : ℕ)) := by
        rw [show 2 * d - i + (j : ℕ) = d + (d - i + (j : ℕ)) by omega, pow_add, hξ]
        ring
      rw [h1, map_neg, hcoef (d - i + (j : ℕ)) t (by omega), if_neg (by omega),
        if_neg (by omega), neg_zero]
  exact LinearMap.congr_fun key r

/-- If some α_i ≠ 0 (i < u), the Toeplitz map
`κ ↦ (t ↦ Σ_(i<u) α_i κ_(t+i))_(t<k)` is onto F^k (it reads only κ_0..κ_(k+u-2)). -/
theorem toeplitz_window_onto {F : Type*} [Field F] (u : ℕ) (α : ℕ → F) (h : ∃ i < u, α i ≠ 0)
    (k : ℕ) (y : ℕ → F) : ∃ κ : ℕ → F, ∀ t < k, ∑ i ∈ range u, α i * κ (t + i) = y t := by
  induction u with
  | zero => obtain ⟨i, hi, -⟩ := h; omega
  | succ u ihu =>
    by_cases hu : α u = 0
    · obtain ⟨i, hi, hne⟩ := h
      have hiu : i ≠ u := fun hh => hne (hh ▸ hu)
      obtain ⟨κ, hκ⟩ := ihu ⟨i, by omega, hne⟩
      exact ⟨κ, fun t ht => by rw [sum_range_succ, hu, zero_mul, add_zero, hκ t ht]⟩
    · clear ihu h
      induction k with
      | zero => exact ⟨0, fun t ht => by omega⟩
      | succ k ih =>
        obtain ⟨κ, hκ⟩ := ih
        refine ⟨Function.update κ (k + u) ((α u)⁻¹ * (y k - ∑ i ∈ range u, α i * κ (k + i))),
          fun t ht => ?_⟩
        rcases (Nat.lt_succ_iff.mp ht).lt_or_eq with hlt | heq
        · rw [← hκ t hlt]
          refine sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          rw [Function.update_of_ne (by omega)]
        · subst heq
          rw [sum_range_succ, Function.update_self, sum_congr rfl (g := fun i => α i * κ (t + i))
            (fun i hi => by have := mem_range.mp hi; rw [Function.update_of_ne (by omega)])]
          field_simp; ring
end RingAndToeplitz

section PackedRows
/-- All α_i vanish iff the tag is a member of the row (I any interpolant of the row). -/
theorem row_tag_member_iff {F U : Type*} [Field F] (row : Finset (F × (U → F))) (I : U → F → F)
    (hI : ∀ τ ∈ row, ∀ i, I i τ.1 = τ.2 i) (t1 : F) (t2 : U → F) :
    ((∏ τ ∈ row, (t1 - τ.1)) = 0 ∧ ∀ i, t2 i - I i t1 = 0) ↔ (t1, t2) ∈ row := by
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨τ, hτ, h1⟩ := prod_eq_zero_iff.mp h0
    have e1 : t1 = τ.1 := sub_eq_zero.mp h1
    have e2 : t2 = τ.2 := by
      funext i
      have := sub_eq_zero.mp (h i)
      rw [this, e1, hI τ hτ i]
    rw [e1, e2]; exact hτ
  · intro h
    exact ⟨prod_eq_zero h (sub_self t1), fun i => sub_eq_zero.mpr (hI _ h i).symm⟩

/-- Digit split: with `q ≤ g²` and `2|a| ≤ q`, `a = w0 + g w1` with `2|w0| ≤ g` and `2|w1| ≤ g+1`. -/
theorem digit_split (q g a : ℤ) (hg : 0 < g) (hq : q ≤ g ^ 2) (ha : 2 * |a| ≤ q) :
    ∃ w0 w1 : ℤ, a = w0 + g * w1 ∧ 2 * |w0| ≤ g ∧ 2 * |w1| ≤ g + 1 := by
  have h1 : 2 * g * ((2 * a + g) / (2 * g)) + (2 * a + g) % (2 * g) = 2 * a + g := by
    rw [Int.emod_def]; ring
  have h2 := Int.emod_nonneg (2 * a + g) (show (2 * g) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * a + g) (show 0 < 2 * g by omega)
  have ha1 := le_abs_self a
  have ha2 := neg_abs_le a
  generalize (2 * a + g) / (2 * g) = w at h1
  generalize (2 * a + g) % (2 * g) = r at h1 h2 h3
  refine ⟨a - g * w, w, by ring, ?_, ?_⟩
  · rcases abs_cases (a - g * w) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  · rcases abs_cases w with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_left hc hg]
    · by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_left hc hg]

/-- Every coefficient vector over `ZMod q` (with `q ≤ g²`) has integer digits `W (c,l)`, `|W| ≤ (g+1)/2`
and `|W (c,0)| ≤ g/2`, with `Σ_p W p · g^l φ_c = Σ_c coef c · φ_c` for every `φ`. -/
theorem digits_eval {C : Type*} [Fintype C] (q : ℕ) (hq : 0 < q) (g : ℤ) (hg : 0 < g)
    (hqg : (q : ℤ) ≤ g ^ 2) (coef : C → ZMod q) :
    ∃ W : C × Fin 2 → ℤ, (∀ p, 2 * |W p| ≤ g + 1) ∧ (∀ c, 2 * |W (c, 0)| ≤ g) ∧
      ∀ φ : C → ZMod q, ∑ p, (W p : ZMod q) * ((g : ZMod q) ^ (p.2 : ℕ) * φ p.1) =
        ∑ c, coef c * φ c := by
  haveI : NeZero q := ⟨hq.ne'⟩
  have hb : ∀ c, 2 * |(coef c).valMinAbs| ≤ (q : ℤ) := fun c => by
    have h := ZMod.natAbs_valMinAbs_le (coef c)
    rw [Int.abs_eq_natAbs]
    generalize (coef c).valMinAbs.natAbs = m at h ⊢
    omega
  have hsplit : ∀ c, ∃ v : Fin 2 → ℤ, (coef c).valMinAbs = v 0 + g * v 1 ∧
      2 * |v 0| ≤ g ∧ 2 * |v 1| ≤ g + 1 := fun c => by
    obtain ⟨w0, w1, h⟩ := digit_split q g _ hg hqg (hb c)
    exact ⟨![w0, w1], h⟩
  choose w hw using hsplit
  refine ⟨fun p => w p.1 p.2, ?_, fun c => (hw c).2.1, ?_⟩
  · rintro ⟨c, i⟩
    fin_cases i
    · exact (hw c).2.1.trans (by linarith)
    · exact (hw c).2.2
  · intro φ
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_two]
    have hc : coef c = ((w c 0 + g * w c 1 : ℤ) : ZMod q) := by
      rw [← (hw c).1, ZMod.coe_valMinAbs]
    rw [hc]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    push_cast
    ring

/-- For a tag outside the row (u = n+1 comparisons α), the mask map
`κ ↦ (t ↦ Σ_(i<u) α_i κ_(t+i))_(t<k)` from `F^(k+u-1)` onto `F^k` is surjective. -/
theorem mask_onto_of_nonmember {F : Type*} [Field F] {n : ℕ} (row : Finset (F × (Fin n → F)))
    (I : Fin n → F → F) (hI : ∀ τ ∈ row, ∀ i, I i τ.1 = τ.2 i) (t1 : F) (t2 : Fin n → F)
    (hnot : (t1, t2) ∉ row) (α : ℕ → F) (h0 : α 0 = ∏ τ ∈ row, (t1 - τ.1))
    (hα : ∀ i : Fin n, α (i + 1) = t2 i - I i t1) (k : ℕ) :
    Function.Surjective (fun κ : Fin (k + n) → F => fun t : Fin k =>
      ∑ i : Fin (n + 1), α i * κ ⟨t + i, Nat.add_lt_add_of_lt_of_le t.2 (Nat.lt_succ_iff.mp i.2)⟩) := by
  intro y
  have hne : ∃ i < n + 1, α i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hnot
    refine (row_tag_member_iff row I hI t1 t2).mp ⟨?_, fun i => ?_⟩
    · rw [← h0]; exact hall 0 (by omega)
    · rw [← hα i]; exact hall _ (Nat.succ_lt_succ i.2)
  obtain ⟨κ, hκ⟩ := toeplitz_window_onto (n + 1) α hne k
    (fun t => if h : t < k then y ⟨t, h⟩ else 0)
  refine ⟨fun j => κ j, funext fun t => ?_⟩
  have := hκ t t.2
  simp only [dif_pos t.2] at this
  rw [← Fin.sum_univ_eq_sum_range (fun i => α i * κ (t + i))] at this
  show ∑ i : Fin (n + 1), α i * κ (t + i) = y t
  exact this

/-- Packed scheme: entry t at the reached row is `-Σ_i α_i κ_(t+i) + noise`.
`co n` = n-th coefficient, `sh i` = X^(-i) (no wrap: hypothesis `hsh`), `a p` = the mask scalar of `P p` in `K p`. -/
theorem packed_window_identity {R : Type*} [CommRing R] {ρ L : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype L] {k : Type*} [CommRing k] [Algebra k R] {Pi : Type*} [Fintype Pi]
    (co : ℕ → R →ₗ[k] k) (sh : ℕ → R) (u t : ℕ)
    (hsh : ∀ i < u, ∀ r, co t (sh i * r) = co (t + i) r)
    (B : L → Matrix ρ ρ R) (μ : L → R) (v e c : L → ρ → R) (s lam root : ρ → R) (f D : k)
    (κ : ℕ → k) (P : Pi → ρ → R) (Wz : ℕ → Pi → k) (a : Pi → k) (K eK : Pi → ℕ → k)
    (hroot : root = (∑ i ∈ range u, sh i • ∑ p, Wz i p • P p)
      + ∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ v l - lam)
    (hc : ∀ l, c l = s ᵥ* (B l - μ l • (1 : Matrix ρ ρ R)) + e l)
    (hK : ∀ p n, K p n = co n (s ⬝ᵥ P p) + a p * κ n + eK p n)
    (hD : D = co t (s ⬝ᵥ root) + f) :
    D - co t (∑ l, c l ⬝ᵥ v l) - ∑ i ∈ range u, ∑ p, Wz i p * K p (t + i) =
      -(∑ i ∈ range u, (∑ p, Wz i p * a p) * κ (t + i))
        + (f - co t (∑ l, e l ⬝ᵥ v l + s ⬝ᵥ lam)
          - ∑ i ∈ range u, ∑ p, Wz i p * eK p (t + i)) := by
  have h := td_identity (co t).toAddMonoidHom B μ v e c s lam root _ 0 f D hroot hc
    (by simpa using hD)
  simp only [LinearMap.toAddMonoidHom_coe, sub_zero] at h
  have h2 : co t (s ⬝ᵥ ∑ i ∈ range u, sh i • ∑ p, Wz i p • P p) =
      ∑ i ∈ range u, ∑ p, Wz i p * co (t + i) (s ⬝ᵥ P p) := by
    rw [dotProduct_sum, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [dotProduct_smul, smul_eq_mul, hsh i (mem_range.mp hi), dotProduct_sum, map_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [dotProduct_smul, map_smul, smul_eq_mul]
  rw [h, h2]
  simp only [hK, mul_add, sum_add_distrib, sum_mul, mul_assoc]
  ring

/-- Integer Cauchy–Schwarz bound: `a² ≤ X·Y`, `X ≤ BX²`, `Y ≤ BY²` give `|a| ≤ BX·BY`. -/
theorem int_abs_le_of_sq_le_mul (a X Y : ℤ) (BX BY : ℝ) (hBX : 0 ≤ BX) (hBY : 0 ≤ BY)
    (hY0 : 0 ≤ Y) (h : a ^ 2 ≤ X * Y) (hX : (X : ℝ) ≤ BX ^ 2) (hY : (Y : ℝ) ≤ BY ^ 2) :
    |(a : ℝ)| ≤ BX * BY := by
  have h2 : ((a ^ 2 : ℤ) : ℝ) ≤ ((X * Y : ℤ) : ℝ) := Int.cast_le.mpr h
  rw [Int.cast_mul, Int.cast_pow] at h2
  have h1 : (a : ℝ) ^ 2 ≤ (BX * BY) ^ 2 := by
    rw [mul_pow]
    exact h2.trans (mul_le_mul hX hY (by exact_mod_cast hY0) (sq_nonneg _))
  exact abs_le_of_sq_le_sq' h1 (mul_nonneg hBX hBY) |> abs_le.mpr

/-- The window noise `Σ_(i<u) Σ_p W_i[p] eK_(p,t+i)` has size at most `BK·√u·BW`. -/
theorem window_noise_bound {Pi : Type*} [Fintype Pi] (u t k' : ℕ) (htk : t + u ≤ k')
    (W : ℕ → Pi → ℤ) (eK : Pi → ℕ → ℤ) (BW BK : ℝ) (hBW : 0 ≤ BW) (hBK : 0 ≤ BK)
    (hW : ∀ i < u, ((∑ p, W i p ^ 2 : ℤ) : ℝ) ≤ BW ^ 2)
    (hK : ((∑ p, ∑ n ∈ range k', eK p n ^ 2 : ℤ) : ℝ) ≤ BK ^ 2) :
    |((∑ i ∈ range u, ∑ p, W i p * eK p (t + i) : ℤ) : ℝ)| ≤ BK * Real.sqrt u * BW := by
  push_cast
  have hsub : ∀ g : ℕ → ℝ, (∀ n, 0 ≤ g n) →
      ∑ i ∈ range u, g (t + i) ≤ ∑ n ∈ range k', g n := by
    intro g hg
    have e : ∑ i ∈ range u, g (t + i) = ∑ n ∈ Ico t (t + u), g n := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [mem_Ico, mem_range] at hn ⊢
      omega
    · intro n _ _
      exact hg n
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range u ×ˢ (univ : Finset Pi))
    (fun x => (W x.1 x.2 : ℝ)) (fun x => (eK x.2 (t + x.1) : ℝ))
  simp only [Finset.sum_product] at hcs
  have hX : ∑ i ∈ range u, ∑ p, (W i p : ℝ) ^ 2 ≤ u * BW ^ 2 := by
    calc _ ≤ ∑ i ∈ range u, BW ^ 2 := sum_le_sum fun i hi => by
          have := hW i (mem_range.mp hi)
          push_cast at this
          exact this
      _ = u * BW ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hY : ∑ i ∈ range u, ∑ p, (eK p (t + i) : ℝ) ^ 2 ≤ BK ^ 2 := by
    calc _ = ∑ p, ∑ i ∈ range u, (eK p (t + i) : ℝ) ^ 2 := Finset.sum_comm
      _ ≤ ∑ p, ∑ n ∈ range k', (eK p n : ℝ) ^ 2 :=
          sum_le_sum fun p _ => hsub (fun n => (eK p n : ℝ) ^ 2) (fun n => sq_nonneg _)
      _ ≤ BK ^ 2 := by
          have := hK
          push_cast at this
          exact this
  have hY0 : 0 ≤ ∑ i ∈ range u, ∑ p, (eK p (t + i) : ℝ) ^ 2 := by positivity
  have hsq : (BK * Real.sqrt u * BW) ^ 2 = u * BW ^ 2 * BK ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg u)]
    ring
  have h1 := hcs.trans (mul_le_mul hX hY hY0 (by positivity))
  rw [← hsq] at h1
  exact abs_le.mpr (abs_le_of_sq_le_sq' h1
    (mul_nonneg (mul_nonneg hBK (Real.sqrt_nonneg _)) hBW))

/-- Opening, abstractly: for a member (all comparisons vanish) the residue at the reached row has
an integer lift of size at most `Be·Bv + Bs·Bl + BK·√u·BW + Bf`, whatever the mask κ. -/
theorem packed_opening_core {R : Type*} [CommRing R] {ρ L : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype L] {Pi : Type*} [Fintype Pi] {d q : ℕ} [NeZero d] [Algebra (ZMod q) R]
    (ξ : R) (hξ : ξ ^ d = -1) (co : ℕ → R →ₗ[ZMod q] ZMod q) (sh : ℕ → R) (u : ℕ) (t : Fin d)
    (hsh : ∀ i < u, ∀ r, co (t : ℕ) (sh i * r) = co ((t : ℕ) + i) r)
    (hco : ∀ x : Fin d → ℤ, co (t : ℕ) (ev ξ x) = (x t : ZMod q))
    (B : L → Matrix ρ ρ R) (μ : L → R) (c : L → ρ → R) (root : ρ → R) (D : ZMod q)
    (κ : ℕ → ZMod q) (P : Pi → ρ → R) (a : Pi → ZMod q) (K : Pi → ℕ → ZMod q)
    (v e : L → ρ → Fin d → ℤ) (s lam : ρ → Fin d → ℤ) (W : ℕ → Pi → ℤ) (eK : Pi → ℕ → ℤ)
    (f : ℤ) (k' : ℕ) (hk' : (t : ℕ) + u ≤ k') (Be Bv Bs Bl BW BK Bf : ℝ)
    (hBe : 0 ≤ Be) (hBv : 0 ≤ Bv) (hBs : 0 ≤ Bs) (hBl : 0 ≤ Bl) (hBW : 0 ≤ BW) (hBK : 0 ≤ BK)
    (hroot : root = (∑ i ∈ range u, sh i • ∑ p, (W i p : ZMod q) • P p)
      + ∑ l, (B l - μ l • (1 : Matrix ρ ρ R)) *ᵥ (fun r => ev ξ (v l r))
      - fun r => ev ξ (lam r))
    (hc : ∀ l, c l = (fun r => ev ξ (s r)) ᵥ* (B l - μ l • (1 : Matrix ρ ρ R))
      + fun r => ev ξ (e l r))
    (hK : ∀ p n, K p n = co n ((fun r => ev ξ (s r)) ⬝ᵥ P p) + a p * κ n + (eK p n : ZMod q))
    (hD : D = co (t : ℕ) ((fun r => ev ξ (s r)) ⬝ᵥ root) + (f : ZMod q))
    (hmem : ∀ i < u, ∑ p, (W i p : ZMod q) * a p = 0)
    (hen : ((∑ l, ∑ r, ∑ j, e l r j ^ 2 : ℤ) : ℝ) ≤ Be ^ 2)
    (hvn : ((∑ l, ∑ r, ∑ j, v l r j ^ 2 : ℤ) : ℝ) ≤ Bv ^ 2)
    (hsn : ((∑ r, ∑ j, s r j ^ 2 : ℤ) : ℝ) ≤ Bs ^ 2)
    (hln : ((∑ r, ∑ j, lam r j ^ 2 : ℤ) : ℝ) ≤ Bl ^ 2)
    (hWn : ∀ i < u, ((∑ p, W i p ^ 2 : ℤ) : ℝ) ≤ BW ^ 2)
    (hKn : ((∑ p, ∑ n ∈ range k', eK p n ^ 2 : ℤ) : ℝ) ≤ BK ^ 2)
    (hf : |(f : ℝ)| ≤ Bf) :
    ∃ n : ℤ, D - co (t : ℕ) (∑ l, c l ⬝ᵥ fun r => ev ξ (v l r))
        - ∑ i ∈ range u, ∑ p, (W i p : ZMod q) * K p ((t : ℕ) + i) = (n : ZMod q) ∧
      |(n : ℝ)| ≤ Be * Bv + Bs * Bl + BK * Real.sqrt u * BW + Bf := by
  have h : D - co (t : ℕ) (∑ l, c l ⬝ᵥ fun r => ev ξ (v l r))
        - ∑ i ∈ range u, ∑ p, (W i p : ZMod q) * K p ((t : ℕ) + i) =
      -(∑ i ∈ range u, (∑ p, (W i p : ZMod q) * a p) * κ ((t : ℕ) + i))
        + ((f : ZMod q) - co (t : ℕ) (∑ l, (fun r => ev ξ (e l r)) ⬝ᵥ (fun r => ev ξ (v l r))
            + (fun r => ev ξ (s r)) ⬝ᵥ fun r => ev ξ (lam r))
          - ∑ i ∈ range u, ∑ p, (W i p : ZMod q) * (eK p ((t : ℕ) + i) : ZMod q)) :=
    packed_window_identity co sh u (t : ℕ) hsh B μ (fun l r => ev ξ (v l r))
      (fun l r => ev ξ (e l r)) c (fun r => ev ξ (s r)) (fun r => ev ξ (lam r)) root
      (f : ZMod q) D κ P (fun i p => (W i p : ZMod q)) a K (fun p n => (eK p n : ZMod q))
      hroot hc hK hD
  have hz : ∑ i ∈ range u, (∑ p, (W i p : ZMod q) * a p) * κ ((t : ℕ) + i) = 0 :=
    sum_eq_zero fun i hi => by rw [hmem i (mem_range.mp hi), zero_mul]
  rw [h, hz, neg_zero, zero_add]
  refine ⟨f - (∑ l, ∑ r, nconv (e l r) (v l r) t + ∑ r, nconv (s r) (lam r) t)
    - ∑ i ∈ range u, ∑ p, W i p * eK p ((t : ℕ) + i), ?_, ?_⟩
  · simp only [dotProduct, ev_mul ξ hξ, map_add, map_sum, hco]
    push_cast
    ring
  · have hcs1 := nconv_sq_le (fun p : L × ρ => e p.1 p.2) (fun p : L × ρ => v p.1 p.2) t
    simp only [Fintype.sum_prod_type] at hcs1
    have hcs2 := nconv_sq_le s lam t
    have ha := int_abs_le_of_sq_le_mul _ _ _ Be Bv hBe hBv (by positivity) hcs1 hen hvn
    have hb := int_abs_le_of_sq_le_mul _ _ _ Bs Bl hBs hBl (by positivity) hcs2 hsn hln
    have hw := window_noise_bound u (t : ℕ) k' hk' W eK BW BK hBW hBK hWn hKn
    rw [Int.cast_sub, Int.cast_sub, Int.cast_add]
    obtain ⟨ha1, ha2⟩ := abs_le.mp ha
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    obtain ⟨hw1, hw2⟩ := abs_le.mp hw
    obtain ⟨hf1, hf2⟩ := abs_le.mp hf
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open Polynomial in
/-- In `R_q` the coefficient map reads entry `k` of an integer coefficient vector. -/
theorem coeff_ev (d q : ℕ) [NeZero d] [Fact (1 < q)] (k : Fin d) (x : Fin d → ℤ) :
    ((lcoeff (ZMod q) k).comp (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d))))
      (ev (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])) x) = (x k : ZMod q) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hm : (X ^ d + C 1 : (ZMod q)[X]).Monic := monic_X_pow_add_C 1 hd
  have h1 : ev (AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])) x =
      AdjoinRoot.mk _ (∑ j : Fin d, C ((x j : ℤ) : ZMod q) * X ^ (j : ℕ)) := by
    unfold ev
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_intCast]
  have h2 : (∑ j : Fin d, C ((x j : ℤ) : ZMod q) * X ^ (j : ℕ)).degree <
      (X ^ d + C 1 : (ZMod q)[X]).degree := by
    rw [degree_X_pow_add_C (Nat.pos_of_ne_zero hd)]
    exact degree_sum_fin_lt _
  rw [h1]
  simp only [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  rw [(modByMonic_eq_self_iff hm).mpr h2, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single k (fun j _ hj => if_neg fun hh => hj (Fin.ext hh).symm) (by simp)]
  simp

open Polynomial in
/-- The ring `R_q = Z_q[X]/(X^d+1)`. -/
abbrev Rq (d q : ℕ) : Type := AdjoinRoot (X ^ d + C 1 : (ZMod q)[X])

open Polynomial in
/-- The class of `X` in `R_q`. -/
noncomputable abbrev ξq (d q : ℕ) : Rq d q := AdjoinRoot.root (X ^ d + C 1 : (ZMod q)[X])

open Polynomial in
/-- The `n`-th coefficient map of `R_q`. -/
noncomputable abbrev cf (d q : ℕ) [NeZero d] (n : ℕ) : Rq d q →ₗ[ZMod q] ZMod q :=
  (lcoeff (ZMod q) n).comp (AdjoinRoot.modByMonicHom (monic_X_pow_add_C 1 (NeZero.ne d)))

/-- Opening (Theorem 1) for one entry in `R_q`: for a member the residue at the reached row has an
integer lift of size at most `Be·Bv + Bs·Bl + BK·√u·BW + Bf`, whatever the mask κ. -/
theorem packed_opening {ρ L Pi : Type*} [Fintype ρ] [DecidableEq ρ] [Fintype L] [Fintype Pi]
    (d q : ℕ) [NeZero d] [Fact (1 < q)] (u : ℕ) (t : Fin d) (htu : ∀ i < u, (t : ℕ) + i < d)
    (B : L → Matrix ρ ρ (Rq d q)) (μ : L → Rq d q) (c : L → ρ → Rq d q) (root : ρ → Rq d q)
    (D : ZMod q) (κ : ℕ → ZMod q) (P : Pi → ρ → Rq d q) (a : Pi → ZMod q)
    (K : Pi → ℕ → ZMod q) (v e : L → ρ → Fin d → ℤ) (s lam : ρ → Fin d → ℤ)
    (W : ℕ → Pi → ℤ) (eK : Pi → ℕ → ℤ) (f : ℤ) (k' : ℕ) (hk' : (t : ℕ) + u ≤ k')
    (Be Bv Bs Bl BW BK Bf : ℝ)
    (hBe : 0 ≤ Be) (hBv : 0 ≤ Bv) (hBs : 0 ≤ Bs) (hBl : 0 ≤ Bl) (hBW : 0 ≤ BW) (hBK : 0 ≤ BK)
    (hroot : root = (∑ i ∈ range u, ξq d q ^ (2 * d - i) • ∑ p, (W i p : ZMod q) • P p)
      + ∑ l, (B l - μ l • (1 : Matrix ρ ρ (Rq d q))) *ᵥ (fun r => ev (ξq d q) (v l r))
      - fun r => ev (ξq d q) (lam r))
    (hc : ∀ l, c l = (fun r => ev (ξq d q) (s r)) ᵥ* (B l - μ l • (1 : Matrix ρ ρ (Rq d q)))
      + fun r => ev (ξq d q) (e l r))
    (hK : ∀ p n, K p n = cf d q n ((fun r => ev (ξq d q) (s r)) ⬝ᵥ P p) + a p * κ n
      + (eK p n : ZMod q))
    (hD : D = cf d q (t : ℕ) ((fun r => ev (ξq d q) (s r)) ⬝ᵥ root) + (f : ZMod q))
    (hmem : ∀ i < u, ∑ p, (W i p : ZMod q) * a p = 0)
    (hen : ((∑ l, ∑ r, ∑ j, e l r j ^ 2 : ℤ) : ℝ) ≤ Be ^ 2)
    (hvn : ((∑ l, ∑ r, ∑ j, v l r j ^ 2 : ℤ) : ℝ) ≤ Bv ^ 2)
    (hsn : ((∑ r, ∑ j, s r j ^ 2 : ℤ) : ℝ) ≤ Bs ^ 2)
    (hln : ((∑ r, ∑ j, lam r j ^ 2 : ℤ) : ℝ) ≤ Bl ^ 2)
    (hWn : ∀ i < u, ((∑ p, W i p ^ 2 : ℤ) : ℝ) ≤ BW ^ 2)
    (hKn : ((∑ p, ∑ n ∈ range k', eK p n ^ 2 : ℤ) : ℝ) ≤ BK ^ 2)
    (hf : |(f : ℝ)| ≤ Bf) :
    ∃ n : ℤ, D - cf d q (t : ℕ) (∑ l, c l ⬝ᵥ fun r => ev (ξq d q) (v l r))
        - ∑ i ∈ range u, ∑ p, (W i p : ZMod q) * K p ((t : ℕ) + i) = (n : ZMod q) ∧
      |(n : ℝ)| ≤ Be * Bv + Bs * Bl + BK * Real.sqrt u * BW + Bf :=
  packed_opening_core (ξq d q) (ring_instance d q t).1 (cf d q) (fun i => ξq d q ^ (2 * d - i))
    u t (fun i hi r => shift_coeff d q t i (htu i hi) r) (fun x => coeff_ev d q t x)
    B μ c root D κ P a K v e s lam W eK f k' hk' Be Bv Bs Bl BW BK Bf
    hBe hBv hBs hBl hBW hBK hroot hc hK hD hmem hen hvn hsn hln hWn hKn hf

/-- Mask step: if the mask map A is onto, every (K, D) has exactly |ker A| preimages (g', κ),
so uniform (g', κ) gives uniform (K, D). -/
theorem window_mask_uniform {G W' W : Type*} [AddCommGroup G] [AddCommGroup W'] [AddCommGroup W]
    (m : W' → G) (A : W' →+ W) (hA : Function.Surjective A) (T : G → W) (K : G) (D : W) :
    Nat.card {gk : G × W' // gk.1 + m gk.2 = K ∧ T (gk.1 + m gk.2) - A gk.2 = D} =
      Nat.card A.ker := by
  obtain ⟨κ0, h0⟩ := hA (T K - D)
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.2 - κ0, ?_⟩
      invFun := fun n => ⟨(K - m (κ0 + n.1), κ0 + n.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h1 := x.2.1
    have h2 := x.2.2
    rw [h1] at h2
    rw [AddMonoidHom.mem_ker, map_sub, h0, sub_eq_zero, eq_sub_iff_add_eq, add_comm]
    exact (sub_eq_iff_eq_add.mp h2).symm
  · have hn : A n.1 = 0 := n.2
    simp [h0, hn]
  · rintro ⟨⟨g, κ⟩, h1, h2⟩
    apply Subtype.ext
    have h1' : g + m κ = K := h1
    simp [← h1']
  · rintro ⟨n, hn⟩
    apply Subtype.ext
    simp
end PackedRows

/-- A row whose tags have distinct first parts has interpolating polynomials of degree below its size. -/
theorem row_interp_exists {F U : Type*} [Field F] (row : Finset (F × (U → F)))
    (h : Set.InjOn Prod.fst (row : Set (F × (U → F)))) :
    ∃ I : U → Polynomial F, (∀ i, (I i).degree < row.card) ∧
      ∀ τ ∈ row, ∀ i, (I i).eval τ.1 = τ.2 i := by
  classical
  refine ⟨fun i => Lagrange.interpolate row (Prod.fst : F × (U → F) → F)
      (fun τ : F × (U → F) => τ.2 i), fun i => ?_, fun τ hτ i => ?_⟩
  · have hd := Lagrange.degree_interpolate_lt (s := row) (v := (Prod.fst : F × (U → F) → F))
      (r := fun τ : F × (U → F) => τ.2 i) h
    show (Lagrange.interpolate row (Prod.fst : F × (U → F) → F)
      (fun τ : F × (U → F) => τ.2 i)).degree < row.card
    exact hd
  · have he := Lagrange.eval_interpolate_at_node (s := row) (v := (Prod.fst : F × (U → F) → F))
      (r := fun τ : F × (U → F) => τ.2 i) h hτ
    show (Lagrange.interpolate row (Prod.fst : F × (U → F) → F)
      (fun τ : F × (U → F) => τ.2 i)).eval τ.1 = τ.2 i
    exact he

end TrialDecryptCores
#print axioms TrialDecryptCores.td_identity
#print axioms TrialDecryptCores.td_false_input
#print axioms TrialDecryptCores.ev_mul
#print axioms TrialDecryptCores.nconv_sq_le
#print axioms TrialDecryptCores.td_false_input_bound
#print axioms TrialDecryptCores.ring_instance
#print axioms TrialDecryptCores.toeplitz_window_onto
#print axioms TrialDecryptCores.shift_coeff
#print axioms TrialDecryptCores.row_tag_member_iff
#print axioms TrialDecryptCores.packed_window_identity
#print axioms TrialDecryptCores.window_mask_uniform
#print axioms TrialDecryptCores.digit_split
#print axioms TrialDecryptCores.digits_eval
#print axioms TrialDecryptCores.mask_onto_of_nonmember
#print axioms TrialDecryptCores.int_abs_le_of_sq_le_mul
#print axioms TrialDecryptCores.window_noise_bound
#print axioms TrialDecryptCores.packed_opening_core
#print axioms TrialDecryptCores.coeff_ev
#print axioms TrialDecryptCores.packed_opening
#print axioms TrialDecryptCores.rank_le_of_factor
#print axioms TrialDecryptCores.exists_factor_rank
#print axioms TrialDecryptCores.rank_hadamard_prod_le
#print axioms TrialDecryptCores.and_pattern_rank
#print axioms TrialDecryptCores.and_pattern_tests
#print axioms TrialDecryptCores.ineq_rank_le_two
#print axioms TrialDecryptCores.ineq_rank_ge_two
#print axioms TrialDecryptCores.ineq_two_tests
#print axioms TrialDecryptCores.row_interp_exists
