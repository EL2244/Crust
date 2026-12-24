import Mathlib
section
open Finset Real
namespace FoldEntropyBound

lemma log_le_of (y c : ℝ) (y0 : 0 < y) (c0 : 0 ≤ c)
    (h : y ≤ ∑ i ∈ range 22, c^i / (i.factorial : ℝ)) : log y ≤ c :=
  (log_le_iff_le_exp y0).2 (h.trans (sum_le_exp_of_nonneg c0 22))

lemma gibbsPair (x a q : ℝ) (x0 : 0 ≤ x) (a0 : 0 ≤ a) (q0 : 0 < q) (q1 : q < 1) :
    a * log ((x+a)/a) + x * log ((x+a)/x) ≤ a * log q⁻¹ + x * log (1-q)⁻¹ := by
  have key : ∀ u r : ℝ, 0 ≤ u → u ≤ x + a → 0 < r →
      u * log ((x+a)/u) ≤ u * log r⁻¹ + ((x+a) * r - u) := by
    intro u r u0 u1 r0
    rcases u0.eq_or_lt with h | up
    · subst h; simp; positivity
    have hp : 0 < (x+a)/u := div_pos (by linarith) up
    have h1 := log_le_sub_one_of_pos (x := (x+a)/u * r) (by positivity)
    rw [log_mul hp.ne' r0.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 u0
    have h3 : u * ((x + a) / u * r - 1) = (x+a) * r - u := by field_simp
    rw [log_inv]; nlinarith
  have := key a q a0 (by linarith) q0
  have := key x (1-q) x0 (by linarith) (by linarith)
  nlinarith

lemma piece (t a q al be l r : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ t^2/2)
    (q0 : 0 < q) (q1 : q < 1) (al0 : 0 ≤ al) (be0 : 0 ≤ be)
    (ha : q⁻¹ ≤ ∑ i ∈ range 22, al^i / (i.factorial : ℝ))
    (hb : (1-q)⁻¹ ≤ ∑ i ∈ range 22, be^i / (i.factorial : ℝ))
    (lr : l < r) (hl : l ≤ t) (hr : t ≤ r)
    (gl : l^2/2*al + (1-l)*be ≤ 0.904 * 0.6931471803 * l)
    (gr : r^2/2*al + (1-r)*be ≤ 0.904 * 0.6931471803 * r) :
    a * log (((1-t)+a)/a) + (1-t) * log (((1-t)+a)/(1-t)) ≤ 0.904 * log 2 * t := by
  have L := log_two_gt_d9
  have x0 : 0 ≤ 1 - t := by linarith
  have h1 := gibbsPair (1-t) a q x0 a0 q0 q1
  have h2 := mul_le_mul_of_nonneg_left (log_le_of _ _ (by positivity) al0 ha) a0
  have h3 := mul_le_mul_of_nonneg_left (log_le_of _ _ (inv_pos.2 (by linarith)) be0 hb) x0
  have h4 := mul_le_mul_of_nonneg_right a1 al0
  have h5 : t^2/2*al + (1-t)*be ≤ 0.904 * 0.6931471803 * t := by
    have A := mul_le_mul_of_nonneg_left gl (sub_nonneg.2 hr)
    have B := mul_le_mul_of_nonneg_left gr (sub_nonneg.2 hl)
    have C := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hl)) al0) (sub_nonneg.2 lr.le)
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 lr)
    nlinarith
  nlinarith

lemma small (t a : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 0.33) (a0 : 0 ≤ a) (a1 : a ≤ t^2/2) :
    a * log (((1-t)+a)/a) + (1-t) * log (((1-t)+a)/(1-t)) ≤ 0.904 * log 2 * t := by
  have L := log_two_gt_d9
  rcases t0.eq_or_lt with h | tp
  · subst h
    have : a = 0 := by nlinarith
    subst this; simp
  have xp : 0 < 1 - t := by linarith
  have lt : log t ≤ 0 := log_nonpos t0 (by linarith)
  have hA : a * log (((1-t)+a)/a) ≤ ((1-t)+a) * t^2 - a - 2 * a * log t := by
    rcases a0.eq_or_lt with h | ap
    · subst h; simp; positivity
    have hp : 0 < ((1-t)+a)/a := by positivity
    have h1 := log_le_sub_one_of_pos (x := ((1-t)+a)/a * t^2) (by positivity)
    rw [log_mul hp.ne' (by positivity), log_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 a0
    have h3 : a * ((1 - t + a) / a * t ^ 2 - 1) = ((1-t)+a) * t^2 - a := by field_simp
    push_cast at h2
    nlinarith
  have hB : (1-t) * log (((1-t)+a)/(1-t)) ≤ a := by
    have h1 := log_le_sub_one_of_pos (x := ((1-t)+a)/(1-t)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 xp.le
    have h3 : (1-t) * (((1-t)+a)/(1-t) - 1) = a := by field_simp; ring
    linarith
  have hC : - 2 * a * log t ≤ t * (- t * log t) := by nlinarith
  have hD : ((1-t)+a) * t^2 ≤ t * (t * (1 - t + t^2/2)) := by nlinarith [sq_nonneg t]
  have u2 : - t * log t ≤ 2 * t * log 2 + 1/4 - t := by
    have h1 := log_le_sub_one_of_pos (x := (2^2*t)⁻¹) (by positivity)
    rw [log_inv, log_mul (by norm_num) tp.ne', log_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 t0
    have h3 : t * ((2^2*t)⁻¹ - 1) = 1/4 - t := by field_simp; ring
    push_cast at h2
    linarith
  have hE : - t * log t + t * (1 - t + t^2/2) ≤ 0.904 * log 2 := by
    have e1 : (0.904 - 2*t) * 0.6931 ≤ (0.904 - 2*t) * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 1/4 - t^2 + t^3/2 ≤ (0.904 - 2*t) * 0.6931 := by
      nlinarith [mul_nonneg (sub_nonneg.2 t1) t0, mul_nonneg (sub_nonneg.2 t1) (sq_nonneg t), sq_nonneg (t-0.33)]
    nlinarith
  have := mul_le_mul_of_nonneg_left hE t0
  nlinarith

/-- the constant .904 -/
theorem place_real' (t a : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ t^2/2) :
    a * log (((1-t)+a)/a) + (1-t) * log (((1-t)+a)/(1-t)) ≤ 0.904 * log 2 * t := by
  rcases le_total t 0.33 with h | h
  · exact small t a t0 h a0 a1
  rcases le_total t 0.446 with h' | h'
  · exact piece t a 0.1355 1.9987838 0.1456041 0.33 0.446 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h h' (by norm_num) (by norm_num)
  clear h; have h := h'; clear h'
  rcases le_total t 0.471 with h' | h'
  · exact piece t a 0.1695 1.7749025 0.1857275 0.446 0.471 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h h' (by norm_num) (by norm_num)
  clear h; have h := h'; clear h'
  rcases le_total t 0.48 with h' | h'
  · exact piece t a 0.1775 1.7287848 0.1954069 0.471 0.48 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h h' (by norm_num) (by norm_num)
  clear h; have h := h'; clear h'
  rcases le_total t 0.505 with h' | h'
  · exact piece t a 0.185 1.6873996 0.2045673 0.48 0.505 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h h' (by norm_num) (by norm_num)
  clear h; have h := h'; clear h'
  rcases le_total t 0.679 with h' | h'
  · exact piece t a 0.2255 1.4894353 0.2555378 0.505 0.679 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h h' (by norm_num) (by norm_num)
  clear h; have h := h'; clear h'
  exact piece t a 0.286 1.2517636 0.3368725 0.679 1 t0 t1 a0 a1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num [sum_range_succ, Nat.factorial]) (by norm_num) h t1 (by norm_num) (by norm_num)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- weight of a bit string under independent bits -/
def bw (p : J → ℝ) (b : J → Bool) : ℝ := ∏ j, if b j then p j else 1 - p j

omit [DecidableEq J] in
lemma bw_false (p : J → ℝ) : bw p (fun _ => false) = ∏ j, (1 - p j) := by simp [bw]

lemma bw_sum (p : J → ℝ) : ∑ b, bw p b = 1 := by
  have := prod_univ_sum (fun _ : J => (univ : Finset Bool)) (fun j b => if b then p j else 1 - p j)
  simp only [Fintype.piFinset_univ] at this
  simp only [bw]; rw [← this]; simp

lemma bw_sign (p : J → ℝ) :
    ∑ b : J → Bool, (-1:ℝ)^(univ.filter fun j => b j = true).card * bw p b = ∏ j, (1 - 2 * p j) := by
  have := prod_univ_sum (fun _ : J => (univ : Finset Bool))
    (fun j b => (if b then (-1:ℝ) else 1) * if b then p j else 1 - p j)
  simp only [Fintype.piFinset_univ] at this
  have e : ∀ b : J → Bool, (-1:ℝ)^(univ.filter fun j => b j = true).card * bw p b
      = ∏ j, ((if b j then (-1:ℝ) else 1) * if b j then p j else 1 - p j) := by
    intro b; rw [prod_mul_distrib, bw, prod_ite (fun _ => (-1:ℝ))]; simp
  simp only [e]; rw [← this]
  refine prod_congr rfl fun j _ => ?_
  simp; ring

lemma even_le (p : J → ℝ) (p1 : ∀ j, p j ≤ 1/2) :
    ∑ b : J → Bool, (if Even (univ.filter fun j => b j = true).card ∧ b ≠ (fun _ => false)
      then bw p b else 0) ≤ (1 - ∏ j, (1 - p j))^2 / 2 := by
  have e : ∀ b : J → Bool, (if Even (univ.filter fun j => b j = true).card ∧ b ≠ (fun _ => false)
      then bw p b else 0) = (bw p b + (-1:ℝ)^(univ.filter fun j => b j = true).card * bw p b)/2
        - (if b = (fun _ => false) then bw p b else 0) := by
    intro b
    by_cases h0 : b = fun _ => false
    · subst h0; simp
    · rcases Nat.even_or_odd (univ.filter fun j => b j = true).card with h | h
      · simp [h0, h, h.neg_one_pow]
      · simp [h0, Nat.not_even_iff_odd.2 h, h.neg_one_pow]
  simp only [e, sum_sub_distrib, ← sum_div, sum_add_distrib, bw_sum, bw_sign, sum_ite_eq', mem_univ,
    ite_true, bw_false]
  have : ∏ j, (1 - 2 * p j) ≤ (∏ j, (1 - p j))^2 := by
    rw [← prod_pow]
    exact prod_le_prod₀ (fun j _ => by linarith [p1 j]) fun j _ => by nlinarith [sq_nonneg (p j)]
  nlinarith
end FoldEntropyBound
end
section
set_option linter.unusedSectionVars false
open Module
namespace FoldEntropyBound
section rank
variable {F : Type*} [Field F] {Y : Type*} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

/-- more places than name coordinates give a kernel vector supported on those places -/
theorem kernel_supported {ι : Type*} (φ : (ι → F) →ₗ[F] Y) (T : Finset ι)
    (h : finrank F Y < T.card) : ∃ v : ι → F, v ≠ 0 ∧ φ v = 0 ∧ ∀ i, i ∉ T → v i = 0 := by
  classical
  let e : (T → F) →ₗ[F] (ι → F) :=
    { toFun := fun u i => if hi : i ∈ T then u ⟨i, hi⟩ else 0
      map_add' := fun u w => by funext i; by_cases hi : i ∈ T <;> simp [hi]
      map_smul' := fun c u => by funext i; by_cases hi : i ∈ T <;> simp [hi] }
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := φ ∘ₗ e) (by simpa using h)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨e u, fun h0 => hu0 ?_, by simpa using hu, fun i hi => by simp [e, hi]⟩
  funext i
  have := congrFun h0 i.1
  simpa [e, i.2] using this

variable {m n : Type*} [Fintype m] [Fintype n]

lemma rank_le_rows (A : Matrix m n F) (S : Finset m) (h : ∀ i j, i ∉ S → A i j = 0) :
    A.rank ≤ S.card := by
  classical
  have : A = (Matrix.of fun (i : m) (s : S) => if i = s.1 then (1:F) else 0) *
      (A.submatrix Subtype.val id) := by
    ext i j
    show A i j = ∑ s : S, (if i = s.1 then (1:F) else 0) * A s.1 j
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb
        have : i ≠ b.1 := fun e => hb (Subtype.ext e.symm)
        simp [this]
      · simp
    · rw [h i j hi]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      have : i ≠ b.1 := fun e => hi (e ▸ b.2)
      simp [this]
  rw [this]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

lemma rank_le_cols (A : Matrix m n F) (S : Finset n) (h : ∀ i j, j ∉ S → A i j = 0) :
    A.rank ≤ S.card := by
  rw [← Matrix.rank_transpose]
  exact rank_le_rows _ S fun j i hj => h i j hj

/-- kernel matrix inside ANY prescribed box of rows S and columns S' with more cells than finrank Y -/
lemma kernel_box (φ : Matrix m n F →ₗ[F] Y) (S : Finset m) (S' : Finset n)
    (h : finrank F Y < S.card * S'.card) :
    ∃ v : Matrix m n F, v ≠ 0 ∧ φ v = 0 ∧ ∀ i j, (i ∉ S ∨ j ∉ S') → v i j = 0 := by
  let e : (m × n → F) →ₗ[F] Matrix m n F :=
    { toFun := fun u => Matrix.of fun i j => u (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨u, hu0, hu, hs⟩ := kernel_supported (φ ∘ₗ e) (S ×ˢ S') (by simpa using h)
  refine ⟨e u, fun h0 => hu0 ?_, hu, fun i j hij => hs (i, j) (by simp; tauto)⟩
  funext x
  exact congrFun (congrFun h0 x.1) x.2

/-- rank factorisation -/
theorem rank_factor (A : Matrix m n F) (t : ℕ) (h : A.rank ≤ t) :
    ∃ (B : Matrix m (Fin t) F) (C : Matrix (Fin t) n F), A = B * C := by
  classical
  let R := LinearMap.range A.mulVecLin
  have hr : finrank F R ≤ t := h
  let b := Module.finBasis F R
  let col : n → R := fun j => ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨Matrix.of fun i k => if hk : k.1 < finrank F R then (b ⟨k, hk⟩ : m → F) i else 0,
    Matrix.of fun k j => if hk : k.1 < finrank F R then b.repr (col j) ⟨k, hk⟩ else 0, ?_⟩
  ext i j
  have e1 : A i j = ((col j : R) : m → F) i := by simp [col]
  have e2 := congrFun (congrArg Subtype.val (b.sum_repr (col j))) i
  rw [e1, ← e2]
  simp only [Matrix.mul_apply, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_of_injOn (Fin.castLE hr) (Fin.castLE_injective hr).injOn (by simp) ?_ ?_
  · intro k _ hk
    have : ¬ k.1 < finrank F R := fun hk' => hk ⟨⟨k, hk'⟩, by simp, rfl⟩
    simp [this]
  · intro k _
    simp [k.2, mul_comm]

theorem card_rank_le [Finite F] (t : ℕ) :
    Nat.card {A : Matrix m n F // A.rank ≤ t} ≤
      Nat.card F ^ (t * (Fintype.card m + Fintype.card n)) := by
  classical
  choose B C hBC using fun A : {A : Matrix m n F // A.rank ≤ t} => rank_factor A.1 t A.2
  have inj : Function.Injective fun A => (B A, C A) := by
    intro A A' e
    simp only [Prod.mk.injEq] at e
    exact Subtype.ext (by rw [hBC A, hBC A', e.1, e.2])
  refine (Nat.card_le_card_of_injective _ inj).trans (le_of_eq ?_)
  simp only [Nat.card_prod, Matrix, Nat.card_fun, Nat.card_eq_fintype_card (α := m),
    Nat.card_eq_fintype_card (α := n), Nat.card_fin]
  ring

/-- compressing rank ≤ t needs t(μ+n) > M and μ n > M -/
theorem compress_needs [Finite F] (t : ℕ)
    (h : Nat.card Y < Nat.card {A : Matrix m n F // A.rank ≤ t}) :
    finrank F Y < t * (Fintype.card m + Fintype.card n) ∧
      finrank F Y < Fintype.card m * Fintype.card n := by
  have hF : 1 < Nat.card F := Finite.one_lt_card
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Y)] at h
  refine ⟨(pow_lt_pow_iff_right₀ hF).1 (h.trans_le (card_rank_le t)),
    (pow_lt_pow_iff_right₀ hF).1 (h.trans_le ?_)⟩
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (le_of_eq ?_)
  simp only [Matrix, Nat.card_fun, Nat.card_eq_fintype_card (α := m),
    Nat.card_eq_fintype_card (α := n)]
  ring

/-- a FIXED box (independent of φ; all its members have rank ≤ 2t) has more cells than
finrank Y, so linear algebra on the box finds a kernel matrix for every φ. -/
theorem rank_box [Finite F] (t : ℕ)
    (h : Nat.card Y < Nat.card {A : Matrix m n F // A.rank ≤ t}) :
    ∃ (S : Finset m) (S' : Finset n), min S.card S'.card ≤ 2 * t ∧ finrank F Y < S.card * S'.card := by
  obtain ⟨h1, h2⟩ := compress_needs (Y := Y) t h
  rcases le_total (Fintype.card m) (Fintype.card n) with hl | hl
  · by_cases c : Fintype.card m ≤ 2 * t
    · exact ⟨Finset.univ, Finset.univ, (min_le_left _ _).trans (by simpa using c), by simpa using h2⟩
    · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset m)) (n := 2*t)
        (by simp; omega)
      refine ⟨S, Finset.univ, hS ▸ min_le_left _ _, ?_⟩
      rw [hS, Finset.card_univ]; nlinarith
  · by_cases c : Fintype.card n ≤ 2 * t
    · exact ⟨Finset.univ, Finset.univ, (min_le_right _ _).trans (by simpa using c), by simpa using h2⟩
    · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n)) (n := 2*t)
        (by simp; omega)
      refine ⟨Finset.univ, S, hS ▸ min_le_right _ _, ?_⟩
      rw [hS, Finset.card_univ]; nlinarith

lemma split_rows (v : Matrix m n F) (S : Finset m) (t : ℕ) (hS : S.card ≤ 2 * t)
    (h : ∀ i j, i ∉ S → v i j = 0) :
    ∃ a b : Matrix m n F, a.rank ≤ t ∧ b.rank ≤ t ∧ v = a + b := by
  classical
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := min t S.card) (min_le_right _ _)
  refine ⟨Matrix.of fun i j => if i ∈ U then v i j else 0,
    Matrix.of fun i j => if i ∈ U then 0 else v i j,
    (rank_le_rows _ U fun i j hi => by simp [hi]).trans (by omega),
    (rank_le_rows _ (S \ U) fun i j hi => ?_).trans ?_, ?_⟩
  · by_cases hu : i ∈ U
    · simp [hu]
    · have : i ∉ S := by simpa [hu] using hi
      simp [h i j this]
  · rw [Finset.card_sdiff_of_subset hU]; omega
  · ext i j; by_cases hu : i ∈ U <;> simp [hu]

/-- no 2-fold binds. -/
theorem rank_no_bind [Finite F] (t : ℕ)
    (h : Nat.card Y < Nat.card {A : Matrix m n F // A.rank ≤ t}) :
    ∃ (S : Finset m) (S' : Finset n), ∀ φ : Matrix m n F →ₗ[F] Y,
      ∃ v : Matrix m n F, v ≠ 0 ∧ φ v = 0 ∧ (∀ i j, (i ∉ S ∨ j ∉ S') → v i j = 0) ∧
        min S.card S'.card ≤ 2 * t ∧ v.rank ≤ 2 * t ∧
        ∃ a b : Matrix m n F, a.rank ≤ t ∧ b.rank ≤ t ∧ v = a + b := by
  obtain ⟨S, S', h1, h2⟩ := rank_box (Y := Y) t h
  refine ⟨S, S', fun φ => ?_⟩
  obtain ⟨v, h0, hv, hs⟩ := kernel_box φ S S' h2
  refine ⟨v, h0, hv, hs, h1, le_trans (le_min (rank_le_rows v S fun i j hi => hs i j (Or.inl hi))
    (rank_le_cols v S' fun i j hi => hs i j (Or.inr hi))) h1, ?_⟩
  rcases min_le_iff.1 h1 with c | c
  · exact split_rows v S t c fun i j hi => hs i j (Or.inl hi)
  · obtain ⟨a, b, ha, hb, e⟩ := split_rows v.transpose S' t c fun j i hj => hs i j (Or.inr hj)
    refine ⟨a.transpose, b.transpose, by rwa [Matrix.rank_transpose],
      by rwa [Matrix.rank_transpose], ?_⟩
    rw [← Matrix.transpose_add, ← e, Matrix.transpose_transpose]
end rank
end FoldEntropyBound
end
open Finset Real
namespace FoldEntropyBound
noncomputable section
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {Ω : Type*} [Fintype Ω]

/-- a finite probability law -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  one : ∑ ω, p ω = 1

/-- Pr[f = a] -/
def Pr {A : Type*} (μ : Law Ω) (f : Ω → A) (a : A) : ℝ := ∑ ω, if f ω = a then μ.p ω else 0

/-- Shannon conditional entropy in nats: E log (Pr[g = gω] / Pr[f = fω, g = gω]). -/
def H {A B : Type*} (μ : Law Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  ∑ ω, μ.p ω * log (Pr μ g (g ω) / Pr μ (fun ω => (f ω, g ω)) (f ω, g ω))

variable (μ : Law Ω) {A B C : Type*}

lemma Pr_nonneg (f : Ω → A) (a : A) : 0 ≤ Pr μ f a :=
  sum_nonneg fun ω _ => by split_ifs; exacts [μ.nonneg ω, le_rfl]

lemma le_Pr (f : Ω → A) (ω : Ω) : μ.p ω ≤ Pr μ f (f ω) := by
  have := single_le_sum (f := fun ω' => if f ω' = f ω then μ.p ω' else 0)
    (fun ω' _ => by split_ifs; exacts [μ.nonneg ω', le_rfl]) (mem_univ ω)
  simpa [Pr] using this

lemma Pr_mono {f : Ω → A} {g : Ω → B} {a : A} {b : B} (h : ∀ ω, f ω = a → g ω = b) :
    Pr μ f a ≤ Pr μ g b := by
  refine sum_le_sum fun ω _ => ?_
  by_cases h1 : f ω = a
  · simp [h1, h ω h1]
  · simp only [h1, ite_false]; split_ifs; exacts [μ.nonneg ω, le_rfl]

lemma Pr_congr {f : Ω → A} {g : Ω → B} {a : A} {b : B} (h : ∀ ω, f ω = a ↔ g ω = b) :
    Pr μ f a = Pr μ g b :=
  le_antisymm (Pr_mono μ fun ω => (h ω).1) (Pr_mono μ fun ω => (h ω).2)

lemma sum_pos_le {u v : Ω → ℝ} (h : ∀ ω, 0 < μ.p ω → u ω ≤ v ω) :
    ∑ ω, μ.p ω * u ω ≤ ∑ ω, μ.p ω * v ω := by
  refine sum_le_sum fun ω _ => ?_
  rcases (μ.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (h ω h0) h0.le

/-- chain rule -/
lemma chain (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    H μ (fun ω => (f ω, g ω)) h = H μ g h + H μ f (fun ω => (g ω, h ω)) := by
  unfold H
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (μ.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have e : Pr μ (fun ω => ((f ω, g ω), h ω)) ((f ω, g ω), h ω)
      = Pr μ (fun ω => (f ω, g ω, h ω)) (f ω, g ω, h ω) := Pr_congr μ (by simp [and_assoc])
  have h1 := h0.trans_le (le_Pr μ h ω)
  have h2 := h0.trans_le (le_Pr μ (fun ω => (g ω, h ω)) ω)
  have h3 := h0.trans_le (le_Pr μ (fun ω => (f ω, g ω, h ω)) ω)
  rw [e, log_div h1.ne' h3.ne', log_div h1.ne' h2.ne', log_div h2.ne' h3.ne']; ring

/-- if (f', h) determines f then H(f|h) ≤ H(f'|h) -/
lemma H_mono {f : Ω → A} {f' : Ω → B} {h : Ω → C}
    (d : ∀ ω ω', f' ω = f' ω' → h ω = h ω' → f ω = f ω') : H μ f h ≤ H μ f' h := by
  refine sum_pos_le μ fun ω h0 => ?_
  have h1 := h0.trans_le (le_Pr μ h ω)
  have h2 := h0.trans_le (le_Pr μ (fun ω => (f ω, h ω)) ω)
  have h3 := h0.trans_le (le_Pr μ (fun ω => (f' ω, h ω)) ω)
  refine log_le_log (div_pos h1 h2) (div_le_div_of_nonneg_left h1.le h3 (Pr_mono μ ?_))
  intro ω' e
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨d _ _ e.1 e.2, e.2⟩

lemma H_nonneg (f : Ω → A) (h : Ω → C) : 0 ≤ H μ f h := by
  have : ∑ ω, μ.p ω * (0:ℝ) ≤ H μ f h := sum_pos_le μ fun ω h0 => by
    have h2 := h0.trans_le (le_Pr μ (fun ω => (f ω, h ω)) ω)
    refine log_nonneg ((one_le_div h2).2 (Pr_mono μ ?_))
    intro ω' e; simp only [Prod.mk.injEq] at e; exact e.2
  simpa using this

lemma H_det {f : Ω → A} {h : Ω → C} (d : ∀ ω ω', h ω = h ω' → f ω = f ω') : H μ f h = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have e : Pr μ (fun ω => (f ω, h ω)) (f ω, h ω) = Pr μ h (h ω) :=
    Pr_congr μ fun ω' => by
      simp only [Prod.mk.injEq]; exact ⟨fun e => e.2, fun e => ⟨d _ _ e, e⟩⟩
  rw [e]; by_cases h0 : Pr μ h (h ω) = 0 <;> simp [h0]

lemma push [DecidableEq A] (f : Ω → A) (F : A → ℝ) :
    ∑ ω, μ.p ω * F (f ω) = ∑ a ∈ univ.image f, Pr μ f a * F a := by
  simp only [Pr, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (f ω)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (mem_image_of_mem f (mem_univ ω)) h

lemma sum_Pr [DecidableEq A] (f : Ω → A) : ∑ a ∈ univ.image f, Pr μ f a = 1 := by
  have := push μ f (fun _ => 1); simp only [mul_one] at this; rw [← this, μ.one]

/-- Gibbs: any sub-probability kernel q gives an upper bound -/
lemma gibbs [DecidableEq A] (f : Ω → A) (g : Ω → B) (q : A → B → ℝ) (q0 : ∀ a b, 0 ≤ q a b)
    (q1 : ∀ b, ∑ a ∈ univ.image f, q a b ≤ 1) (qp : ∀ ω, 0 < μ.p ω → 0 < q (f ω) (g ω)) :
    H μ f g ≤ ∑ ω, μ.p ω * (- log (q (f ω) (g ω))) := by
  set fg : Ω → A × B := fun ω => (f ω, g ω)
  set F : A × B → ℝ := fun x => q x.1 x.2 * Pr μ g x.2 / Pr μ fg x
  have h1 : H μ f g ≤ ∑ ω, μ.p ω * (- log (q (f ω) (g ω)) + (F (fg ω) - 1)) := by
    refine sum_pos_le μ fun ω h0 => ?_
    have h1 := h0.trans_le (le_Pr μ g ω)
    have h2 := h0.trans_le (le_Pr μ fg ω)
    have h3 := qp ω h0
    have h4 := log_le_sub_one_of_pos (x := F (fg ω)) (div_pos (mul_pos h3 h1) h2)
    have h5 : log (F (fg ω)) = log (q (f ω) (g ω)) + log (Pr μ g (g ω) / Pr μ fg (fg ω)) := by
      rw [← log_mul h3.ne' (div_pos h1 h2).ne']; simp only [F, fg, mul_div_assoc]
    simp only [fg] at h4 h5 ⊢; linarith
  have h2 : ∑ ω, μ.p ω * F (fg ω) ≤ 1 := by
    rw [push]
    calc ∑ x ∈ univ.image fg, Pr μ fg x * F x ≤ ∑ x ∈ univ.image fg, q x.1 x.2 * Pr μ g x.2 := by
          refine sum_le_sum fun x _ => ?_
          by_cases h0 : Pr μ fg x = 0
          · simp only [h0, zero_mul]; exact mul_nonneg (q0 _ _) (Pr_nonneg _ _ _)
          · simp only [F]; rw [mul_div_cancel₀ _ h0]
      _ ≤ ∑ x ∈ univ.image f ×ˢ univ.image g, q x.1 x.2 * Pr μ g x.2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (q0 _ _) (Pr_nonneg _ _ _)
          intro x hx
          obtain ⟨ω, -, rfl⟩ := mem_image.1 hx
          simp [fg]
      _ = ∑ b ∈ univ.image g, (∑ a ∈ univ.image f, q a b) * Pr μ g b := by
          rw [sum_product_right]; simp only [sum_mul]
      _ ≤ ∑ b ∈ univ.image g, Pr μ g b := sum_le_sum fun b _ =>
          mul_le_of_le_one_left (Pr_nonneg _ _ _) (q1 b)
      _ = 1 := sum_Pr μ g
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, μ.one] at h1
  linarith

lemma H_le_log_card [Fintype A] (f : Ω → A) (g : Ω → B) : H μ f g ≤ log (Fintype.card A) := by
  have hne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h; have := μ.one; simp at this
  have : Nonempty A := ⟨f hne.some⟩
  have hc : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (gibbs μ f g (fun _ _ => (Fintype.card A : ℝ)⁻¹) (fun _ _ => by positivity) (fun _ => ?_)
    (fun _ _ => by positivity)).trans ?_
  · rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hc]
    exact_mod_cast card_le_univ _
  · simp [← sum_mul, μ.one]

/-- subadditivity with conditioning dropped place by place -/
lemma H_pi_le {ι : Type*} [Fintype ι] [Fintype A] (f : Ω → ι → A) (g : Ω → B) (pj : ι → B → C) :
    H μ f g ≤ ∑ i, H μ (fun ω => f ω i) (fun ω => pj i (g ω)) := by
  set q : ι → A → C → ℝ := fun i a c =>
    Pr μ (fun ω => (f ω i, pj i (g ω))) (a, c) / Pr μ (fun ω => pj i (g ω)) c
  have q0 : ∀ i a c, 0 ≤ q i a c := fun _ _ _ => div_nonneg (Pr_nonneg _ _ _) (Pr_nonneg _ _ _)
  have q1 : ∀ i c, ∑ a, q i a c ≤ 1 := by
    intro i c
    simp only [q, ← sum_div]
    refine div_le_one_of_le₀ (le_of_eq ?_) (Pr_nonneg _ _ _)
    simp only [Pr]; rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (f ω i)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  have qp : ∀ i ω, 0 < μ.p ω → 0 < q i (f ω i) (pj i (g ω)) := fun i ω h0 =>
    div_pos (h0.trans_le (le_Pr μ (fun ω => (f ω i, pj i (g ω))) ω))
      (h0.trans_le (le_Pr μ (fun ω => pj i (g ω)) ω))
  refine (gibbs μ f g (fun a b => ∏ i, q i (a i) (pj i b)) (fun _ _ => prod_nonneg fun _ _ => q0 _ _ _)
    (fun b => ?_) (fun ω h0 => prod_pos fun i _ => qp i ω h0)).trans ?_
  · calc _ ≤ ∑ a : ι → A, ∏ i, q i (a i) (pj i b) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => q0 _ _ _
      _ = ∏ i, ∑ a, q i a (pj i b) := by rw [prod_univ_sum]; simp
      _ ≤ 1 := prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => q0 _ _ _) fun _ _ => q1 _ _
  · simp only [H]; rw [sum_comm]; simp only [← mul_sum]
    refine sum_pos_le μ fun ω h0 => le_of_eq ?_
    rw [log_prod (fun i _ => (qp i ω h0).ne'), ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [q]; rw [← log_inv, inv_div]

lemma H_le_fibre [DecidableEq A] [DecidableEq B] (f : Ω → A) (g : Ω → B) (n : B → ℝ)
    (hn : ∀ b, (((univ.filter fun ω => g ω = b).image f).card : ℝ) ≤ n b) :
    H μ f g ≤ ∑ ω, μ.p ω * log (n (g ω)) := by
  have mem : ∀ ω, f ω ∈ (univ.filter fun ω' => g ω' = g ω).image f := fun ω =>
    mem_image_of_mem f (by simp)
  have n0 : ∀ b, 0 ≤ n b := fun b => (Nat.cast_nonneg _).trans (hn b)
  have np : ∀ ω, 0 < n (g ω) := fun ω =>
    lt_of_lt_of_le (by exact_mod_cast card_pos.2 ⟨_, mem ω⟩) (hn _)
  refine (gibbs μ f g (fun a b => if a ∈ (univ.filter fun ω => g ω = b).image f then (n b)⁻¹ else 0)
    (fun a b => by split_ifs; exacts [inv_nonneg.2 (n0 b), le_rfl]) (fun b => ?_)
    (fun ω _ => by simp only [mem ω, if_true]; exact inv_pos.2 (np ω))).trans ?_
  · rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    refine div_le_one_of_le₀ (le_trans ?_ (hn b)) (n0 b)
    exact_mod_cast card_le_card fun a ha => (mem_filter.1 ha).2
  · refine le_of_eq (sum_congr rfl fun ω _ => ?_)
    simp only [mem ω, if_true, log_inv, neg_neg]

/-! ## The step -/

/-- One step: k = |J| columns with classes D j, coin c acting by injective maps into W,
any joint law, T any random variable (not even a function of (c,s)), naming a subgroup that
holds every c_j s_j. -/
structure Step (Ω J : Type*) [Fintype J] (D : J → Type*) (Cn Tt W : Type*) [AddCommGroup W] where
  s : Ω → ∀ j, D j
  c : Ω → Cn
  T : Ω → Tt
  act : Cn → ∀ j, D j → W
  inj : ∀ c j, Function.Injective (act c j)
  grp : Tt → Cn → AddSubgroup W
  holds : ∀ ω j, act (c ω) j (s ω j) ∈ grp (T ω) (c ω)

variable {J : Type*} [Fintype J] {D : J → Type*} [∀ j, Fintype (D j)] {Cn Tt W Y : Type*}
  [AddCommGroup W] (S : Step Ω J D Cn Tt W)

def Step.z (ω : Ω) : W := ∑ j, S.act (S.c ω) j (S.s ω j)

omit [Fintype Ω] [∀ j, Fintype (D j)] in
/-- non-injective on H_T ⊆ Acc gives two accepted answers, one name -/
theorem collision [AddCommGroup Y] (φ : W →+ Y) (Acc : Set W) (ω : Ω)
    (hAcc : (S.grp (S.T ω) (S.c ω) : Set W) ⊆ Acc)
    (hbad : ¬ Set.InjOn φ (S.grp (S.T ω) (S.c ω))) :
    ∃ v ∈ S.grp (S.T ω) (S.c ω), v ≠ 0 ∧ φ v = 0 ∧ S.z ω ∈ Acc ∧ S.z ω + v ∈ Acc ∧
      φ (S.z ω + v) = φ (S.z ω) := by
  simp only [Set.InjOn, not_forall] at hbad
  obtain ⟨x, hx, y, hy, e, ne⟩ := hbad
  have hz : S.z ω ∈ S.grp (S.T ω) (S.c ω) := sum_mem fun j _ => S.holds ω j
  have hv : x - y ∈ S.grp (S.T ω) (S.c ω) := sub_mem hx hy
  exact ⟨x - y, hv, sub_ne_zero.2 ne, by simp [e], hAcc hz, hAcc (add_mem hz hv), by simp [e]⟩

/-- probability that φ is not injective on H_T (each such run yields a collision) -/
def Step.bad (φ : W → Y) : ℝ :=
  ∑ ω, if Set.InjOn φ (S.grp (S.T ω) (S.c ω)) then 0 else μ.p ω

lemma split_bad (φ : W → Y) (u v : ℝ) (hu : 0 ≤ u) :
    ∑ ω, μ.p ω * (if Set.InjOn φ (S.grp (S.T ω) (S.c ω)) then u else v) ≤ u + S.bad μ φ * v := by
  have : u = ∑ ω, μ.p ω * u := by rw [← sum_mul, μ.one, one_mul]
  conv_rhs => rw [this]
  rw [Step.bad, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  split_ifs
  · simp
  · have := mul_nonneg (μ.nonneg ω) hu; linarith

lemma log_card_pi (ω : Ω) (s : Ω → ∀ j, D j) :
    log (Fintype.card (∀ j, D j)) = ∑ j, log (Fintype.card (D j)) := by
  rw [Fintype.card_pi, Nat.cast_prod, log_prod]
  intro j _
  have : Nonempty (D j) := ⟨s ω j⟩
  exact_mod_cast Fintype.card_ne_zero

lemma resid [Fintype Y] (φ : W → Y) (j0 : J) :
    H μ S.s (fun ω => (S.T ω, S.z ω, S.c ω)) ≤
      ((Fintype.card J : ℝ) - 1) * log (Fintype.card Y)
        + S.bad μ φ * ∑ j, log (Fintype.card (D j)) := by
  have hk : 1 ≤ Fintype.card J := Fintype.card_pos_iff.2 ⟨j0⟩
  refine (H_le_fibre μ S.s _ (fun b => if Set.InjOn φ (S.grp b.1 b.2.2) then
    ((Fintype.card Y : ℝ) ^ (Fintype.card J - 1)) else Fintype.card (∀ j, D j)) ?_).trans
    (le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (split_bad μ S φ _ _ ?_))
  · rintro ⟨t, z, c⟩
    simp only
    split_ifs with hi
    · have : ((univ.filter fun ω => (S.T ω, S.z ω, S.c ω) = (t, z, c)).image S.s).card ≤
          (univ : Finset ({j // j ≠ j0} → Y)).card := by
        refine card_le_card_of_injOn (fun x j => φ (S.act c j.1 (x j.1))) (fun _ _ => by simp) ?_
        intro x hx y hy e
        simp only [coe_image, coe_filter, mem_univ, true_and, Prod.mk.injEq, Set.mem_image,
          Set.mem_setOf_eq] at hx hy
        obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hx
        obtain ⟨ω', ⟨h1', h2', h3'⟩, rfl⟩ := hy
        have o : ∀ j, j ≠ j0 → S.act c j (S.s ω j) = S.act c j (S.s ω' j) := fun j hj =>
          hi (by have := S.holds ω j; rwa [h1, h3] at this)
            (by have := S.holds ω' j; rwa [h1', h3'] at this) (congrFun e ⟨j, hj⟩)
        have hz : S.z ω = S.z ω' := h2.trans h2'.symm
        simp only [Step.z, h3, h3'] at hz
        rw [← add_sum_erase _ _ (mem_univ j0), ← add_sum_erase _ _ (mem_univ j0),
          sum_congr rfl (fun j hj => o j (ne_of_mem_erase hj)), add_left_inj] at hz
        funext j
        by_cases hj : j = j0
        · subst hj; exact S.inj _ _ hz
        · exact S.inj _ _ (o j hj)
      rw [card_univ, Fintype.card_fun] at this
      have e : Fintype.card {j // j ≠ j0} = Fintype.card J - 1 := by simp
      rw [e] at this
      exact_mod_cast this
    · exact_mod_cast card_le_univ _
  · congr 1
    simp only
    split_ifs
    · rw [log_pow, Nat.cast_sub hk, Nat.cast_one]
    · exact log_card_pi ω S.s
  · exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hk)) (log_natCast_nonneg _)

/-- The entropy bound for any joint law, with the binding failure counted. -/
theorem entropy_bound_general [Fintype Y] (φ : W → Y) (j0 : J) :
    H μ S.s S.c - H μ S.z S.c ≤ H μ S.T (fun ω => (S.z ω, S.c ω))
      + ((Fintype.card J : ℝ) - 1) * log (Fintype.card Y)
      + S.bad μ φ * ∑ j, log (Fintype.card (D j)) := by
  have h1 : H μ S.s S.c ≤ H μ (fun ω => ((S.s ω, S.T ω), S.z ω)) S.c :=
    H_mono μ fun ω ω' e _ => by simp only [Prod.mk.injEq] at e; exact e.1.1
  rw [chain μ (fun ω => (S.s ω, S.T ω)), chain] at h1
  have := resid μ S φ j0
  linarith

/-! ## Ultrametric balls -/

/-- a ball of an ultrametric size is a subgroup -/
def ball (N : W → ℝ) (B : ℝ) (h0 : N 0 ≤ B) (hn : ∀ x, N (-x) = N x)
    (hu : ∀ x y, N (x + y) ≤ max (N x) (N y)) : AddSubgroup W where
  carrier := {x | N x ≤ B}
  zero_mem' := h0
  add_mem' := fun {x y} hx hy => (hu x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by simpa [hn] using hx

/-- If φ is injective on the ball, z and k-1 commitments are as long as the content. -/
theorem ultrametric [Fintype Y] (φ : W → Y) (j0 : J)
    (N : W → ℝ) (B : ℝ) (h0 : N 0 ≤ B) (hn : ∀ x, N (-x) = N x)
    (hu : ∀ x y, N (x + y) ≤ max (N x) (N y)) (hφ : Set.InjOn φ {x | N x ≤ B})
    (s : Ω → ∀ j, D j) (c : Ω → Cn) (act : Cn → ∀ j, D j → W)
    (inj : ∀ c j, Function.Injective (act c j)) (hB : ∀ ω j, N (act (c ω) j (s ω j)) ≤ B) :
    H μ s c ≤ H μ (fun ω => ∑ j, act (c ω) j (s ω j)) c
      + ((Fintype.card J : ℝ) - 1) * log (Fintype.card Y) := by
  let S : Step Ω J D Cn Unit W := ⟨s, c, fun _ => (), act, inj, fun _ _ => ball N B h0 hn hu, hB⟩
  have h0 : S.bad μ φ = 0 := sum_eq_zero fun ω _ => if_pos hφ
  have := entropy_bound_general μ S φ j0
  rw [h0, H_det μ (f := S.T) (fun _ _ _ => rfl)] at this
  have e : S.z = fun ω => ∑ j, act (c ω) j (s ω j) := rfl
  rw [e] at this
  simp only [S] at this; linarith

/-- Injectivity fails exactly when the kernel meets the ball, and then every element v of that subgroup
gives each short z a second short vector z + v with the same image. -/
theorem ultrametric_kernel [AddCommGroup Y] (φ : W →+ Y)
    (N : W → ℝ) (B : ℝ) (h0 : N 0 ≤ B) (hn : ∀ x, N (-x) = N x)
    (hu : ∀ x y, N (x + y) ≤ max (N x) (N y)) :
    (Set.InjOn φ {x | N x ≤ B} ↔ ball N B h0 hn hu ⊓ φ.ker = ⊥) ∧
    ∀ v ∈ ball N B h0 hn hu ⊓ φ.ker, ∀ z, N z ≤ B → N (z + v) ≤ B ∧ φ (z + v) = φ z := by
  refine ⟨⟨fun h => (AddSubgroup.eq_bot_iff_forall _).2 fun v hv => ?_, fun h x hx y hy e => ?_⟩,
    fun v hv z hz => ⟨(ball N B h0 hn hu).add_mem hz hv.1, ?_⟩⟩
  · exact h hv.1 h0 (by rw [map_zero]; exact hv.2)
  · refine sub_eq_zero.1 ((AddSubgroup.eq_bot_iff_forall _).1 h _
      ⟨(ball N B h0 hn hu).sub_mem hx hy, ?_⟩)
    show φ (x - y) = 0
    rw [map_sub, e, sub_self]
  · rw [map_add, show φ v = 0 from hv.2, add_zero]

/-- The hypotheses on size and map hold for the degree of c₀ + c₁X, with a map that reads only c₀:
it is injective on the constants, and not on all of W. -/
theorem ultrametric_fits [AddCommGroup Y] [Nontrivial Y] [DecidableEq Y] :
    let N : Y × Y → ℝ := fun x => if x.2 = 0 then 0 else 1
    N 0 ≤ 0 ∧ (∀ x, N (-x) = N x) ∧ (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧
      Set.InjOn Prod.fst {x | N x ≤ 0} ∧ (∀ a, N (a, 0) ≤ 0) ∧
      ¬ Function.Injective (Prod.fst : Y × Y → Y) := by
  intro N
  have k : ∀ x, N x ≤ 0 → x.2 = 0 := fun x h => by
    by_contra e; simp only [N, if_neg e] at h; linarith
  refine ⟨by simp [N], fun x => by simp [N], fun x y => ?_,
    fun x hx y hy e => Prod.ext e ((k x hx).trans (k y hy).symm), fun a => by simp [N], fun h => ?_⟩
  · by_cases hx : x.2 = 0 <;> by_cases hy : y.2 = 0 <;> simp [N, hx, hy]
    split_ifs <;> norm_num
  · obtain ⟨a, ha⟩ := exists_ne (0 : Y)
    exact ha (congrArg Prod.snd (h (a₁ := (0, a)) (a₂ := (0, 0)) rfl))

/-! ## Hamming over F_2 -/

lemma place_H (t ζ : Ω → Bool) (h : ∀ ω, t ω = false → ζ ω = false) :
    let a := Pr μ (fun ω => (t ω, ζ ω)) (true, false)
    let x := Pr μ t false
    H μ t ζ = a * log ((x + a) / a) + x * log ((x + a) / x) := by
  intro a x
  have e0 : Pr μ ζ false = x + a := by
    simp only [x, a, Pr, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    have := h ω
    cases h1 : t ω <;> cases h2 : ζ ω <;> simp_all
  have e1 : Pr μ (fun ω => (t ω, ζ ω)) (false, false) = x :=
    Pr_congr μ fun ω => by
      have := h ω
      cases h1 : t ω <;> cases h2 : ζ ω <;> simp_all
  have e2 : Pr μ (fun ω => (t ω, ζ ω)) (true, true) = Pr μ ζ true :=
    Pr_congr μ fun ω => by
      have := h ω
      cases h1 : t ω <;> cases h2 : ζ ω <;> simp_all
  have l2 : log (Pr μ ζ true / Pr μ ζ true) = 0 := by
    by_cases h0 : Pr μ ζ true = 0 <;> simp [h0]
  generalize hA : log ((x + a) / a) = LA
  generalize hX : log ((x + a) / x) = LX
  have ha : a * LA = ∑ ω, (if (t ω, ζ ω) = (true, false) then μ.p ω else 0) * LA := by
    simp only [a, Pr, sum_mul]; congr!
  have hx : x * LX = ∑ ω, (if t ω = false then μ.p ω else 0) * LX := by
    simp only [x, Pr, sum_mul]; congr!
  rw [ha, hx, ← sum_add_distrib, H]
  refine sum_congr rfl fun ω _ => ?_
  have := h ω
  cases h1 : t ω <;> cases h2 : ζ ω
  · rw [e0, e1, hX]; simp
  · simp_all
  · rw [e0, hA]; simp
  · rw [e2, l2]; simp

lemma Pr_comp [Fintype A] (f : Ω → A) (g : A → B) (b : B) :
    Pr μ (fun ω => g (f ω)) b = ∑ a, if g a = b then Pr μ f a else 0 := by
  have : ∀ a, (if g a = b then Pr μ f a else 0)
      = ∑ ω, if f ω = a then (if g a = b then μ.p ω else 0) else 0 := by
    intro a; by_cases h : g a = b <;> simp [h, Pr]
  simp only [this]; rw [sum_comm]; simp [Pr]

lemma Pr_bool (t : Ω → Bool) : Pr μ t false = 1 - Pr μ t true := by
  rw [← μ.one, eq_sub_iff_add_eq]
  simp only [Pr, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  cases t ω <;> simp

/-- one place: k independent bits of rate ≤ 1/2, t = "some bit set", ζ = parity -/
theorem place (β : Ω → J → Bool) (p : J → ℝ) (p1 : ∀ j, p j ≤ 1/2)
    (ind : ∀ b, Pr μ β b = bw p b) (t ζ : Ω → Bool)
    (ht : ∀ ω, t ω = false ↔ β ω = fun _ => false)
    (hζ : ∀ ω, ζ ω = false ↔ Even (univ.filter fun j => β ω j = true).card) :
    H μ t ζ ≤ 0.904 * log 2 * Pr μ t true := by
  have h := place_H μ t ζ (fun ω h => by rw [hζ, (ht ω).1 h]; simp)
  simp only at h
  have x : Pr μ t false = ∏ j, (1 - p j) := by
    rw [← bw_false, ← ind]; exact Pr_congr μ ht
  have hb := Pr_bool μ t
  rw [h, hb]
  refine place_real' _ _ (Pr_nonneg _ _ _) (by have := Pr_nonneg μ t false; linarith)
    (Pr_nonneg _ _ _) ?_
  have e : Pr μ t true = 1 - ∏ j, (1 - p j) := by linarith
  rw [e]
  refine le_trans (le_of_eq ?_) (even_le p p1)
  have := Pr_comp μ β (fun b => Even (univ.filter fun j => b j = true).card ∧ b ≠ (fun _ => false)) True
  simp only [eq_iff_iff, iff_true, ind] at this
  refine Eq.trans (Pr_congr μ fun ω => ?_) (this.trans (by congr!))
  simp only [Prod.mk.injEq, eq_iff_iff, iff_true, ne_eq, ← ht, ← hζ]
  cases t ω <;> simp

lemma sum_zmod2 (y : J → ZMod 2) :
    ∑ j, y j = 0 ↔ Even (univ.filter fun j => decide (y j ≠ 0) = true).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_filter]
  push_cast
  have : ∀ u : ZMod 2, u = if decide (u ≠ 0) = true then 1 else 0 := by decide
  rw [sum_congr rfl fun j _ => this (y j)]

variable {ι : Type*} [Fintype ι]

/-- union of supports -/
def supp (y : J → ι → ZMod 2) : ι → Bool := fun i => decide (∃ j, y j i ≠ 0)

/-- Over F_2: H(T|z,c) ≤ .904 E|T| bits, if at each place the k summands are independent with
rate ≤ 1/2 (places may be correlated, loads unequal). -/
theorem hamming_T (y : Ω → J → ι → ZMod 2) (c : Ω → Cn) (p : ι → J → ℝ) (p1 : ∀ i j, p i j ≤ 1/2)
    (ind : ∀ i b, Pr μ (fun ω j => decide (y ω j i ≠ 0)) b = bw (p i) b) :
    H μ (fun ω => supp (y ω)) (fun ω => (∑ j, y ω j, c ω)) ≤
      0.904 * log 2 * ∑ ω, μ.p ω * ((univ.filter fun i => supp (y ω) i = true).card : ℝ) := by
  refine (H_pi_le μ _ _ (fun i (b : (ι → ZMod 2) × Cn) => decide (b.1 i ≠ 0))).trans ?_
  have : ∑ ω, μ.p ω * ((univ.filter fun i => supp (y ω) i = true).card : ℝ)
      = ∑ i, Pr μ (fun ω => supp (y ω) i) true := by
    simp only [Pr, card_filter]; rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    push_cast; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [this, mul_sum]
  refine sum_le_sum fun i _ => place μ _ (p i) (p1 i) (ind i) _ _ (fun ω => ?_) (fun ω => ?_)
  · simp [supp, funext_iff]
  · rw [← sum_zmod2]; simp

def suppGrp (t : ι → Bool) : AddSubgroup (ι → ZMod 2) where
  carrier := {v | ∀ i, t i = false → v i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
  neg_mem' := fun {x} hx i hi => by simp [hx i hi]

/-! ## Hamming case from a weight bound B on accepted z -/

lemma resid_card [Fintype W] (j0 : J) :
    H μ S.s (fun ω => (S.T ω, S.z ω, S.c ω)) ≤ ∑ ω, μ.p ω * (((Fintype.card J : ℝ) - 1) *
      log ((univ.filter fun w => w ∈ S.grp (S.T ω) (S.c ω)).card)) := by
  have hk : 1 ≤ Fintype.card J := Fintype.card_pos_iff.2 ⟨j0⟩
  refine (H_le_fibre μ S.s _ (fun b =>
    (((univ.filter fun w => w ∈ S.grp b.1 b.2.2).card : ℝ) ^ (Fintype.card J - 1))) ?_).trans
    (le_of_eq (sum_congr rfl fun ω _ => ?_))
  · rintro ⟨t, z, c⟩
    simp only
    have : ((univ.filter fun ω => (S.T ω, S.z ω, S.c ω) = (t, z, c)).image S.s).card ≤
        (Fintype.piFinset fun _ : {j // j ≠ j0} => univ.filter fun w => w ∈ S.grp t c).card := by
      refine card_le_card_of_injOn (fun x j => S.act c j.1 (x j.1)) ?_ ?_
      · intro x hx
        simp only [coe_image, coe_filter, mem_univ, true_and, Prod.mk.injEq, Set.mem_image,
          Set.mem_setOf_eq] at hx
        obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hx
        simp only [mem_coe, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
        intro j; have := S.holds ω j; rwa [h1, h3] at this
      intro x hx y hy e
      simp only [coe_image, coe_filter, mem_univ, true_and, Prod.mk.injEq, Set.mem_image,
        Set.mem_setOf_eq] at hx hy
      obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hx
      obtain ⟨ω', ⟨h1', h2', h3'⟩, rfl⟩ := hy
      have o : ∀ j, j ≠ j0 → S.act c j (S.s ω j) = S.act c j (S.s ω' j) := fun j hj =>
        congrFun e ⟨j, hj⟩
      have hz : S.z ω = S.z ω' := h2.trans h2'.symm
      simp only [Step.z, h3, h3'] at hz
      rw [← add_sum_erase _ _ (mem_univ j0), ← add_sum_erase _ _ (mem_univ j0),
        sum_congr rfl (fun j hj => o j (ne_of_mem_erase hj)), add_left_inj] at hz
      funext j
      by_cases hj : j = j0
      · subst hj; exact S.inj _ _ hz
      · exact S.inj _ _ (o j hj)
    rw [Fintype.card_piFinset, prod_const, card_univ] at this
    have e : Fintype.card {j // j ≠ j0} = Fintype.card J - 1 := by simp
    rw [e] at this
    exact_mod_cast this
  · simp only [log_pow, Nat.cast_sub hk, Nat.cast_one]

/-- no φ: H(s|z,c) ≤ H(T|z,c) + (k-1) E log|H_T| -/
theorem entropy_bound_card [Fintype W] (j0 : J) :
    H μ S.s S.c - H μ S.z S.c ≤ H μ S.T (fun ω => (S.z ω, S.c ω)) +
      ∑ ω, μ.p ω * (((Fintype.card J : ℝ) - 1) *
        log ((univ.filter fun w => w ∈ S.grp (S.T ω) (S.c ω)).card)) := by
  have h1 : H μ S.s S.c ≤ H μ (fun ω => ((S.s ω, S.T ω), S.z ω)) S.c :=
    H_mono μ fun ω ω' e _ => by simp only [Prod.mk.injEq] at e; exact e.1.1
  rw [chain μ (fun ω => (S.s ω, S.T ω)), chain] at h1
  have := resid_card μ S j0
  linarith

lemma card_supp (t : ι → Bool) : (univ.filter fun w => w ∈ suppGrp t).card
    = 2 ^ (univ.filter fun i => t i = true).card := by
  have : (univ.filter fun w => w ∈ suppGrp t)
      = Fintype.piFinset fun i => if t i = true then univ else {0} := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    cases t i <;> simp
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, ZMod.card, card_singleton]
  rw [prod_ite]; simp

def wt (v : ι → ZMod 2) : ℕ := (univ.filter fun i => v i ≠ 0).card

lemma placeCoins (β : Ω → J → Bool) (p : J → ℝ) (p1 : ∀ j, p j ≤ 1/2)
    (ind : ∀ b, Pr μ β b = bw p b) (t ζ : Ω → Bool)
    (ht : ∀ ω, t ω = false ↔ β ω = fun _ => false)
    (hζ : ∀ ω, ζ ω = false ↔ Even (univ.filter fun j => β ω j = true).card) :
    Pr μ t true ≤ 2 * Pr μ ζ true := by
  have x : Pr μ t false = ∏ j, (1 - p j) := by
    rw [← bw_false, ← ind]; exact Pr_congr μ ht
  have hb := Pr_bool μ t
  have e : Pr μ t true = 1 - ∏ j, (1 - p j) := by linarith
  have ha : Pr μ (fun ω => (t ω, ζ ω)) (true, false) ≤ Pr μ t true ^ 2 / 2 := by
    rw [e]
    refine le_trans (le_of_eq ?_) (even_le p p1)
    have := Pr_comp μ β
      (fun b => Even (univ.filter fun j => b j = true).card ∧ b ≠ (fun _ => false)) True
    simp only [eq_iff_iff, iff_true, ind] at this
    refine Eq.trans (Pr_congr μ fun ω => ?_) (this.trans (by congr!))
    simp only [Prod.mk.injEq, eq_iff_iff, iff_true, ne_eq, ← ht, ← hζ]
    cases t ω <;> simp
  have h2 : Pr μ t true ≤ Pr μ (fun ω => (t ω, ζ ω)) (true, false) + Pr μ ζ true := by
    simp only [Pr, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have := μ.nonneg ω
    rcases Bool.eq_false_or_eq_true (t ω) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (ζ ω) with h2 | h2 <;> simp [this, h1, h2]
  have := Pr_nonneg μ t false
  have := Pr_nonneg μ t true
  nlinarith

lemma E_card (t : Ω → ι → Bool) : ∑ ω, μ.p ω * ((univ.filter fun i => t ω i = true).card : ℝ)
      = ∑ i, Pr μ (fun ω => t ω i) true := by
  simp only [Pr, card_filter]; rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  push_cast; rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- total saving of the sum over the summands: at most (k - .096) 2B bits -/
theorem hamming_saving (j0 : J) (Bd : ℕ)
    (s : Ω → ∀ j, D j) (c : Ω → Cn) (act : Cn → ∀ j, D j → ι → ZMod 2)
    (inj : ∀ c j, Function.Injective (act c j)) (p : ι → J → ℝ) (p1 : ∀ i j, p i j ≤ 1/2)
    (ind : ∀ i b, Pr μ (fun ω j => decide (act (c ω) j (s ω j) i ≠ 0)) b = bw (p i) b)
    (acc : ∑ ω, μ.p ω * (wt (∑ j, act (c ω) j (s ω j)) : ℝ) ≤ Bd) :
    H μ s c - H μ (fun ω => ∑ j, act (c ω) j (s ω j)) c ≤
      ((Fintype.card J : ℝ) - 0.096) * (2 * Bd) * log 2 := by
  let S : Step Ω J D Cn (ι → Bool) (ι → ZMod 2) :=
    ⟨s, c, fun ω => supp fun j => act (c ω) j (s ω j), act, inj, fun t _ => suppGrp t,
      fun ω j i hi => by simp only [supp, decide_eq_false_iff_not, not_exists, not_not] at hi; exact hi j⟩
  have h1 := entropy_bound_card μ S j0
  have h2 := hamming_T μ (fun ω j => act (c ω) j (s ω j)) c p p1 ind
  change H μ s c - H μ (fun ω => ∑ j, act (c ω) j (s ω j)) c ≤
    H μ (fun ω => supp fun j => act (c ω) j (s ω j)) (fun ω => (∑ j, act (c ω) j (s ω j), c ω)) +
    ∑ ω, μ.p ω * (((Fintype.card J : ℝ) - 1) *
        log ((univ.filter fun w => w ∈ suppGrp (supp fun j => act (c ω) j (s ω j))).card)) at h1
  simp only [card_supp, Nat.cast_pow, log_pow, Nat.cast_ofNat] at h1
  set E := ∑ ω, μ.p ω * ((univ.filter fun i => supp (fun j => act (c ω) j (s ω j)) i = true).card : ℝ)
    with hE
  have h3 : ∑ ω, μ.p ω * (((Fintype.card J : ℝ) - 1) *
      (((univ.filter fun i => supp (fun j => act (c ω) j (s ω j)) i = true).card : ℝ) * log 2))
      = ((Fintype.card J : ℝ) - 1) * log 2 * E := by
    rw [hE, mul_sum]; exact sum_congr rfl fun ω _ => by ring
  have h4 : E ≤ 2 * Bd := by
    have e := E_card μ (fun ω i => decide ((∑ j, act (c ω) j (s ω j)) i ≠ 0))
    simp only [decide_eq_true_eq] at e
    simp only [wt] at acc
    rw [e] at acc
    rw [hE, E_card]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left acc (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i _ => placeCoins μ _ (p i) (p1 i) (ind i) _ _ (fun ω => ?_) (fun ω => ?_)
    · simp [supp, funext_iff]
    · rw [← sum_zmod2]; simp
  have hk : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j0⟩
  have h5 := mul_le_mul_of_nonneg_left h4
    (show 0 ≤ ((Fintype.card J : ℝ) - 0.096) * log 2 from mul_nonneg (by linarith) (by positivity))
  rw [h3] at h1
  nlinarith

lemma split_wt (v : ι → ZMod 2) (Bd : ℕ) (h : wt v ≤ 2 * Bd) :
    ∃ a b, wt a ≤ Bd ∧ wt b ≤ Bd ∧ a - b = v := by
  obtain ⟨U, hU, hc⟩ := exists_subset_card_eq (s := univ.filter fun i => v i ≠ 0)
    (n := min Bd (wt v)) (min_le_right _ _)
  refine ⟨fun i => if i ∈ U then v i else 0, fun i => if i ∈ U then 0 else -v i, ?_, ?_, ?_⟩
  · refine (card_le_card (t := U) fun i hi => ?_).trans (by omega)
    by_contra hu; simp [hu] at hi
  · refine (card_le_card (t := (univ.filter fun i => v i ≠ 0) \ U) fun i hi => ?_).trans ?_
    · by_cases hu : i ∈ U <;> simp_all
    · rw [card_sdiff_of_subset hU]; unfold wt at *; omega
  · funext i; by_cases hu : i ∈ U <;> simp [hu]

/-- Plotkin: mean weight over a subgroup supported on T is at most |T|/2 -/
lemma plotkin (K : AddSubgroup (ι → ZMod 2)) (T : Finset ι) (hT : ∀ v ∈ K, ∀ i, i ∉ T → v i = 0) :
    2 * ∑ v ∈ univ.filter (· ∈ K), wt v ≤ T.card * (univ.filter (· ∈ K)).card := by
  have e : ∑ v ∈ univ.filter (· ∈ K), wt v
      = ∑ i ∈ T, ((univ.filter (· ∈ K)).filter fun v => v i ≠ 0).card := by
    rw [sum_congr rfl (fun i (_ : i ∈ T) => card_filter (fun v : ι → ZMod 2 => v i ≠ 0) (univ.filter (· ∈ K))), sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← card_filter, wt]; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨fun h => ⟨by by_contra hi; exact h (hT v hv i hi), h⟩, fun h => h.2⟩
  rw [e, mul_sum, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rcases ((univ.filter (· ∈ K)).filter fun v => v i ≠ 0).eq_empty_or_nonempty with h | ⟨v0, h0⟩
  · simp [h]
  have := card_filter_add_card_filter_not (s := univ.filter (· ∈ K)) (fun v => v i ≠ 0)
  have h2 : ((univ.filter (· ∈ K)).filter fun v => v i ≠ 0).card ≤
      ((univ.filter (· ∈ K)).filter fun v => ¬ v i ≠ 0).card := by
    refine card_le_card_of_injOn (· + v0) (fun v hv => ?_) (add_left_injective v0).injOn
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Pi.add_apply] at hv h0 ⊢
    have : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → ¬ a + b ≠ 0 := by decide
    exact ⟨add_mem hv.1 h0.1, this _ _ hv.2 h0.2⟩
  omega

/-- Plotkin's bound: a subgroup with at least 2^r words, all supported on T, has a nonzero word of
weight at most 2B unless (2B+1)(2^r-1) ≤ |T| 2^(r-1). -/
theorem short_word (K : AddSubgroup (ι → ZMod 2)) (T : Finset ι) (hT : ∀ v ∈ K, ∀ i, i ∉ T → v i = 0)
    (r Bd : ℕ) (hr : 2 ^ r ≤ (univ.filter (· ∈ K)).card)
    (hB : (T.card : ℝ) * 2 ^ r < 2 * (2 * Bd + 1) * ((2:ℝ) ^ r - 1)) :
    ∃ v ∈ K, v ≠ 0 ∧ wt v ≤ 2 * Bd := by
  by_contra hk
  push Not at hk
  refine absurd hB (not_lt.2 ?_)
  have hP := plotkin K T hT
  set n := (univ.filter (· ∈ K)).card with hn
  have h0 : (0 : ι → ZMod 2) ∈ univ.filter (· ∈ K) := by simp
  have hlow : (n - 1) * (2 * Bd + 1) ≤ ∑ v ∈ univ.filter (· ∈ K), wt v := by
    refine le_trans ?_ (sum_le_sum_of_subset (erase_subset 0 _))
    rw [hn, ← card_erase_of_mem h0, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun v hv => ?_
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hv
    exact hk v hv.2 hv.1
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hr
  have A : 2 * (((n:ℝ) - 1) * (2 * Bd + 1)) ≤ T.card * n := by
    have : 2 * ((n - 1) * (2 * Bd + 1)) ≤ T.card * n := by omega
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast [Nat.cast_sub hn1] at this; exact this
  have Bn : (2:ℝ) ^ r ≤ n := by exact_mod_cast hr
  have p0 : (0:ℝ) < 2 ^ r := by positivity
  have n0 : (0:ℝ) < n := by linarith
  refine le_of_mul_le_mul_left ?_ n0
  have A' := mul_le_mul_of_nonneg_left A p0.le
  have : (0:ℝ) ≤ (2 * Bd + 1) * (n - 2 ^ r) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- The kernel of a commitment of m bits on m + r places has at least 2^r words. -/
theorem kernel_card [Fintype Y] [AddCommGroup Y] (φ : (ι → ZMod 2) →+ Y) (m r : ℕ)
    (hY : Fintype.card Y ≤ 2 ^ m) (T : Finset ι) (hT : T.card = m + r) :
    2 ^ r ≤ (univ.filter (· ∈ suppGrp (fun i => decide (i ∈ T)) ⊓ φ.ker)).card := by
  let G := suppGrp fun i => decide (i ∈ T)
  set n := (univ.filter (· ∈ G ⊓ φ.ker)).card with hn
  have hG : (univ.filter (· ∈ G)).card = 2 ^ (m + r) := by
    rw [card_supp, ← hT]; congr 2; ext i; simp
  have hbig : 2 ^ (m + r) ≤ n * 2 ^ m := by
    rw [← hG]
    refine (card_le_mul_card_image_of_maps_to (f := φ) (t := univ) (fun _ _ => mem_univ _) n
      fun y _ => ?_).trans (Nat.mul_le_mul_left _ hY)
    rcases ((univ.filter (· ∈ G)).filter fun v => φ v = y).eq_empty_or_nonempty with h | ⟨v0, h0⟩
    · simp [h]
    refine card_le_card_of_injOn (· - v0) (fun v hv => ?_) (sub_left_injective).injOn
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv h0 ⊢
    exact ⟨G.sub_mem hv.1 h0.1, by simp [hv.2, h0.2]⟩
  rw [pow_add, mul_comm] at hbig
  exact Nat.le_of_mul_le_mul_right hbig (by positivity)

/-- Large weights, 63(2B+1) > 32(m+6): any 64 words that form a subgroup of the kernel on m+6 places
include the difference of two words of weight at most B with one commitment. -/
theorem hamming_large [AddCommGroup Y] (φ : (ι → ZMod 2) →+ Y) (m Bd : ℕ) (T : Finset ι)
    (hT : T.card = m + 6) (hB : 32 * (m + 6) < 63 * (2 * Bd + 1))
    (K : AddSubgroup (ι → ZMod 2)) (hK : K ≤ suppGrp (fun i => decide (i ∈ T)) ⊓ φ.ker)
    (h64 : 64 ≤ (univ.filter (· ∈ K)).card) :
    ∃ a b, a - b ∈ K ∧ a ≠ b ∧ wt a ≤ Bd ∧ wt b ≤ Bd ∧ φ a = φ b := by
  obtain ⟨v, hv, h0, hw⟩ := short_word K T (fun v hv i hi => (hK hv).1 i (by simp [hi])) 6 Bd h64 (by
    have : (32 * (m + 6) : ℝ) < 63 * (2 * Bd + 1) := by exact_mod_cast hB
    rw [hT]; push_cast; linarith)
  obtain ⟨a, b, ha, hb, e⟩ := split_wt v Bd hw
  refine ⟨a, b, e ▸ hv, fun h => h0 (by rw [← e, h, sub_self]), ha, hb, ?_⟩
  rw [← sub_eq_zero, ← map_sub, e]; exact (hK hv).2

/-- Small weights, 63(2B+1) ≤ 32(m+6), with k ≥ 2 columns, m ≥ 180 and mean weight of z at most B:
z and k-1 commitments of m bits are as long as the content. The threshold 180 suffices for the step
1.904 · 2B ≤ m. -/
theorem hamming_small (m Bd : ℕ) (hm : 180 ≤ m) (hB : 63 * (2 * Bd + 1) ≤ 32 * (m + 6))
    (hk : 2 ≤ Fintype.card J)
    (s : Ω → ∀ j, D j) (c : Ω → Cn) (act : Cn → ∀ j, D j → ι → ZMod 2)
    (inj : ∀ c j, Function.Injective (act c j)) (p : ι → J → ℝ) (p1 : ∀ i j, p i j ≤ 1/2)
    (ind : ∀ i b, Pr μ (fun ω j => decide (act (c ω) j (s ω j) i ≠ 0)) b = bw (p i) b)
    (acc : ∑ ω, μ.p ω * (wt (∑ j, act (c ω) j (s ω j)) : ℝ) ≤ Bd) :
    H μ s c ≤ H μ (fun ω => ∑ j, act (c ω) j (s ω j)) c
      + ((Fintype.card J : ℝ) - 1) * (m * log 2) := by
  obtain ⟨j0⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have h1 := hamming_saving μ j0 Bd s c act inj p p1 ind acc
  have k2 : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hk
  have m2 : (180:ℝ) ≤ m := by exact_mod_cast hm
  have b0 : (0:ℝ) ≤ Bd := Nat.cast_nonneg _
  have h : (63 * (2 * Bd + 1) : ℝ) ≤ 32 * (m + 6) := by exact_mod_cast hB
  have b1 : 1.904 * (2 * (Bd:ℝ)) ≤ m := by linarith
  have : ((Fintype.card J : ℝ) - 0.096) * (2 * Bd) ≤ ((Fintype.card J : ℝ) - 1) * m := by nlinarith
  have := mul_le_mul_of_nonneg_right this (show 0 ≤ log 2 by positivity)
  nlinarith

/-- The entropy that the fold forgets. u is all that is shown (z and the commitments). -/
theorem forgets {U : Type*} (φ : W → Y) (u : Ω → U)
    (hr : ∀ ω ω' j, u ω = u ω' → S.c ω = S.c ω' →
      φ (S.act (S.c ω) j (S.s ω j)) = φ (S.act (S.c ω') j (S.s ω' j))) :
    H μ S.s (fun ω => (u ω, S.c ω)) ≤ H μ S.T (fun ω => (u ω, S.c ω))
      + S.bad μ φ * log (univ.image S.s).card := by
  have h1 : H μ S.s (fun ω => (u ω, S.c ω)) ≤ H μ (fun ω => (S.s ω, S.T ω)) (fun ω => (u ω, S.c ω)) :=
    H_mono μ fun ω ω' e _ => by simp only [Prod.mk.injEq] at e; exact e.1
  rw [chain] at h1
  have : H μ S.s (fun ω => (S.T ω, u ω, S.c ω)) ≤ 0 + S.bad μ φ * log (univ.image S.s).card := by
    refine (H_le_fibre μ S.s _ (fun b => if Set.InjOn φ (S.grp b.1 b.2.2) then
      1 else (univ.image S.s).card) ?_).trans
      (le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (split_bad μ S φ _ _ le_rfl))
    · rintro ⟨t, z, c⟩
      simp only
      split_ifs with hi
      · norm_cast
        refine card_le_one.2 fun x hx y hy => ?_
        simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx hy
        obtain ⟨ω, ⟨h1, h2, h3⟩, rfl⟩ := hx
        obtain ⟨ω', ⟨h1', h2', h3'⟩, rfl⟩ := hy
        funext j
        have := hr ω ω' j (h2.trans h2'.symm) (h3.trans h3'.symm)
        rw [h3, h3'] at this
        exact S.inj _ _ (hi (by have := S.holds ω j; rwa [h1, h3] at this)
          (by have := S.holds ω' j; rwa [h1', h3'] at this) this)
      · exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
    · congr 1
      simp only
      split_ifs <;> simp
  linarith

/-- the uniform law -/
def Law.uniform (A : Type*) [Fintype A] [Nonempty A] : Law A :=
  ⟨fun _ => 1 / Fintype.card A, fun _ => by positivity, by simp⟩

/-- H is entropy: a uniform value of A, given nothing, has log |A|. -/
theorem H_uniform [Fintype A] [Nonempty A] (ν : Law A) (h : ∀ a, ν.p a = 1 / Fintype.card A) :
    H ν id (fun _ => ()) = log (Fintype.card A) := by
  have c : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have e : ∀ a, Pr ν (fun _ => ()) () / Pr ν (fun ω => (id ω, ())) (id a, ()) = Fintype.card A :=
    fun a => by simp [Pr, ν.one, h]
  simp only [H, e, ← sum_mul, ν.one, one_mul]

theorem H_uniform_bit : H (Law.uniform Bool) id (fun _ => ()) = log 2 := by
  simpa using H_uniform (Law.uniform Bool) fun _ => rfl

/-- The last term of forgets is needed: under the zero map a uniform column stays hidden, while T is
constant. -/
theorem forgets_attained [Fintype W] [Nontrivial W] (ν : Law W) (h : ∀ a, ν.p a = 1 / Fintype.card W) :
    let S : Step W Unit (fun _ => W) Unit Unit W :=
      ⟨fun w _ => w, fun _ => (), fun _ => (), fun _ _ w => w, fun _ _ _ _ e => e, fun _ _ => ⊤,
        fun _ _ => trivial⟩
    H ν S.s (fun ω => ((), S.c ω)) = log (Fintype.card W) ∧ H ν S.T (fun ω => ((), S.c ω)) = 0 ∧
      S.bad ν (fun _ => ()) = 1 := by
  intro S
  refine ⟨?_, H_det ν fun _ _ _ => rfl, ?_⟩
  · rw [← H_uniform ν h]
    refine sum_congr rfl fun ω _ => ?_
    rw [Pr_congr ν (g := fun _ => ()) (b := ()) (by simp [S]),
      Pr_congr ν (f := fun ω => (S.s ω, (), S.c ω)) (g := fun ω => (id ω, ())) (b := (id ω, ()))
        (by simp [S, funext_iff])]
  · obtain ⟨a, b, hab⟩ := exists_pair_ne W
    rw [← ν.one]
    exact sum_congr rfl fun ω _ => if_neg fun i => hab (i trivial trivial rfl)
end
end FoldEntropyBound
#print axioms FoldEntropyBound.collision
#print axioms FoldEntropyBound.entropy_bound_general
#print axioms FoldEntropyBound.ultrametric
#print axioms FoldEntropyBound.ultrametric_kernel
#print axioms FoldEntropyBound.ultrametric_fits
#print axioms FoldEntropyBound.place
#print axioms FoldEntropyBound.hamming_T
#print axioms FoldEntropyBound.rank_no_bind
#print axioms FoldEntropyBound.forgets
#print axioms FoldEntropyBound.entropy_bound_card
#print axioms FoldEntropyBound.hamming_saving
#print axioms FoldEntropyBound.kernel_card
#print axioms FoldEntropyBound.hamming_large
#print axioms FoldEntropyBound.hamming_small
#print axioms FoldEntropyBound.forgets_attained
