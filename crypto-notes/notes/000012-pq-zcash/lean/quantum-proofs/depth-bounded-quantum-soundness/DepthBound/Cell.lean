import DepthBound.Tools
import Mathlib.Algebra.Order.Chebyshev
/-! Lemmas 2 and 3: one register, and many candidates for one slot. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
/-- The register holds a value in J. -/
def In (J : Y → Prop) (v : Option Y) : Prop := ∃ y, v = some y ∧ J y
/-- J has density at most q. -/
def Thin (J : Y → Prop) (q : ℝ) : Prop := ((univ.filter J).card : ℝ) ≤ q * Fintype.card Y
/-- The query that multiplies y by χ y, conjugated by S. On ⊥, which the purified run never holds, it is 0. -/
def qmat (χ : Y → ℂ) : Matrix (Option Y) (Option Y) ℂ := swap * Matrix.diagonal (fun v => v.elim 0 χ) * swap
/-- The bounds of Lemma 2. -/
structure Good (u : Matrix (Option Y) (Option Y) ℂ) : Prop where
  con : Con u
  enter : ∀ J q, Thin J q → Lk (In J) u (fun v => ¬ In J v) √(6 * q)
  leave : ∀ J q, Thin J q → Lk (fun v => ¬ In J v) u (In J) √(6 * q)
  move : ∀ J J' q, Thin J q → Thin J' q → (∀ y, J y → ¬ J' y) → Lk (In J) u (In J') (3 * q)

/-- The Frobenius bound. -/
theorem lk_frob {B : Type} [Fintype B] {P Q : B → Prop} {T : Matrix B B ℂ} {a : ℝ}
    (h : ∑ b, (if P b then ∑ b', if Q b' then ‖T b b'‖ ^ 2 else 0 else 0) ≤ a) : Lk P T Q √a := fun v hv => by
  have n : ∀ b, 0 ≤ ∑ b', if Q b' then ‖T b b'‖ ^ 2 else 0 := fun b => sum_nonneg fun _ _ => by split_ifs <;> positivity
  refine nm_le' (le_trans (sum_nonneg fun b _ => by split_ifs; exacts [n b, le_rfl]) h) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [cut_sq, sum_mul]
  refine sum_le_sum fun b _ => ?_
  split_ifs
  · have e : (T *ᵥ v) b = star (cut Q (star (T b))) ⬝ᵥ v := sum_congr rfl fun b' _ => by
      by_cases k : Q b'
      · simp [cut, k]
      · simp [cut, k, show v b' = 0 from by_contra fun z => k (hv b' z)]
    rw [e]
    refine (pow_le_pow_left₀ (norm_nonneg _) (dot_le _ _) 2).trans_eq ?_
    simp [mul_pow, cut_sq]
  · simp
theorem card_pos' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
theorem alpha_some (y y' : Y) : alpha (some y) * alpha (some y') = 1 / Fintype.card Y := by
  simp only [alpha, Option.elim]
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt card_pos'.le]
theorem alpha_sum : ∑ v : Option Y, alpha v * alpha v = 2 := by
  rw [Fintype.sum_option]
  simp only [alpha_some, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_one_div_cancel card_pos'.ne']
  simp [alpha]; norm_num
theorem sum_in (J : Y → Prop) (f : Option Y → ℝ) :
    ∑ v, (if In J v then f v else 0) = ∑ y ∈ univ.filter J, f (some y) := by
  rw [Fintype.sum_option, sum_filter]; simp [In]
theorem Thin.div {J : Y → Prop} {q : ℝ} (h : Thin J q) : ((univ.filter J).card : ℝ) * (1 / Fintype.card Y) ≤ q := by
  rw [mul_one_div, div_le_iff₀ card_pos']; exact h

theorem Thin.nonneg {J : Y → Prop} {q : ℝ} (h : Thin J q) : 0 ≤ q := le_trans (by positivity) h.div
theorem Thin.mono {J J' : Y → Prop} {q : ℝ} (h : Thin J q) (k : ∀ y, J' y → J y) : Thin J' q := 
  le_trans (by exact_mod_cast card_le_card fun y => by simpa using k y) h
theorem swap_sq : (swap * swap : Matrix (Option Y) (Option Y) ℂ) = 1 := by
  ext v w
  have s : ∑ z : Option Y, (alpha z : ℂ) * alpha z = 2 := by exact_mod_cast alpha_sum
  have e : ∑ z : Option Y, (alpha v : ℂ) * alpha z * (alpha z * alpha w) = alpha v * alpha w * 2 := by
    rw [← s, mul_sum]; exact sum_congr rfl fun z _ => by ring
  simp only [mul_apply, swap, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true, Complex.ofReal_mul, e, one_apply]
  ring
theorem swap_adj : (swap : Matrix (Option Y) (Option Y) ℂ)ᴴ = swap := by
  ext v w
  simp only [conjTranspose_apply, swap, star_sub, eq_comm (a := w), mul_comm (alpha w)]
  split_ifs <;> simp
theorem swap_con : Con (swap : Matrix (Option Y) (Option Y) ℂ) := fun v => by
  have e : star (swap *ᵥ v) ⬝ᵥ (swap *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, swap_adj, swap_sq, one_mulVec]
  rw [dot_self, dot_self, Complex.ofReal_inj] at e
  exact ((pow_left_inj₀ (nm_nonneg _) (nm_nonneg _) two_ne_zero).1 e).le
/-- S keeps a value but for probability 2/|Y|. -/
theorem swap_keep (y : Y) : Lk (fun v => v ≠ some y) swap (fun v => v = some y) √(2 / Fintype.card Y) := 
  lk_frob <| by
    rw [← alpha_sum (Y := Y), sum_div]
    refine sum_le_sum fun v _ => ?_
    split_ifs with k
    · refine le_of_eq ((Fintype.sum_eq_single (some y) fun b n => if_neg n).trans ?_)
      rw [if_pos rfl, swap, if_neg k, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, mul_pow, sq, sq, alpha_some, mul_one_div]
    · exact div_nonneg (mul_self_nonneg _) card_pos'.le
/-- S keeps a value in a set of density q but for probability 2q. -/
theorem swap_stay {J : Y → Prop} {q : ℝ} (t : Thin J q) : Lk (fun v => ¬ In J v) swap (In J) √(2 * q) :=
  lk_frob <| by
    rw [← alpha_sum (Y := Y), sum_mul]
    refine sum_le_sum fun v _ => ?_
    by_cases k : In J v
    · rw [if_neg (not_not.2 k)]; exact mul_nonneg (mul_self_nonneg _) t.nonneg
    · rw [if_pos k, sum_in, sum_congr rfl (g := fun _ => alpha v * alpha v * (1 / Fintype.card Y)) fun y hy => by
        rw [swap, if_neg fun e => k ⟨y, e, (mem_filter.1 hy).2⟩, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, mul_pow, sq, sq, alpha_some], sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left t.div (mul_self_nonneg _)
theorem Good.adj {u : Matrix (Option Y) (Option Y) ℂ} (g : Good u) : Good uᴴ := 
  ⟨g.con.adj, fun J q t => (g.leave J q t).adj (Real.sqrt_nonneg _), fun J q t => (g.enter J q t).adj (Real.sqrt_nonneg _),
    fun J J' q t t' d => (g.move J' J q t' t fun y a b => d y b a).adj (by have := t.nonneg; positivity)⟩
theorem qmat_adj (χ : Y → ℂ) : (qmat χ)ᴴ = qmat (star χ) := by
  rw [qmat, qmat, conjTranspose_mul, conjTranspose_mul, swap_adj, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3; funext v; cases v <;> simp
/-- The mean of χ. -/
def mean (χ : Y → ℂ) : ℂ := (∑ y, χ y) / Fintype.card Y
theorem mean_le {χ : Y → ℂ} (h : ∀ y, ‖χ y‖ ≤ 1) : ‖mean χ‖ ≤ 1 := by
  rw [mean, norm_div, Complex.norm_natCast, div_le_one card_pos']
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => h y).trans_eq (by simp))
theorem qmat_ne (χ : Y → ℂ) {v w : Option Y} (ne : v ≠ w) :
    qmat χ v w = -((alpha v * alpha w : ℝ) * (v.elim 0 χ - mean χ + w.elim 0 χ)) := by
  have s : ∑ z : Option Y, (alpha z : ℂ) * alpha z * z.elim 0 χ = mean χ := by
    rw [Fintype.sum_option, mean, sum_div]
    simp only [← Complex.ofReal_mul, alpha_some, Option.elim, mul_zero, zero_add]
    exact sum_congr rfl fun y _ => by push_cast; ring
  have e : ∑ z : Option Y, (alpha v : ℂ) * alpha z * z.elim 0 χ * (alpha z * alpha w) = alpha v * alpha w * mean χ := by
    rw [← s, mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [qmat, mul_apply]
  simp only [mul_diagonal, swap, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true, Complex.ofReal_mul, e, if_neg ne]
  ring
theorem row_le {χ : Y → ℂ} (h : ∀ y, ‖χ y‖ ≤ 1) (y : Y) :
    ∑ w : Option Y, alpha w * alpha w * ‖χ y - mean χ + w.elim 0 χ‖ ^ 2 ≤ 5 := by
  have c := card_pos' (Y := Y)
  have s : ∑ y', (starRingEnd ℂ) (χ y') = Fintype.card Y * (starRingEnd ℂ) (mean χ) := by
    rw [mean, map_div₀, map_sum, map_natCast, mul_div_cancel₀]; exact_mod_cast c.ne'
  have m := mean_le h
  have a := h y
  generalize mean χ = μ at *
  have b : ∑ y', ‖χ y - μ + χ y'‖ ^ 2
      ≤ Fintype.card Y * (‖χ y - μ‖ ^ 2 + 1 + 2 * ((χ y - μ) * (starRingEnd ℂ) μ).re) := by
    simp only [Complex.sq_norm, Complex.normSq_add, sum_add_distrib, ← mul_sum, ← Complex.re_sum, s, sum_const, card_univ,
      nsmul_eq_mul]
    have : ∑ y', Complex.normSq (χ y') ≤ Fintype.card Y := (sum_le_card_nsmul _ _ 1 fun y _ => by
      rw [← Complex.sq_norm]; exact pow_le_one₀ (norm_nonneg _) (h y)).trans_eq (by simp)
    rw [mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    linarith
  rw [Fintype.sum_option]
  simp only [alpha_some, ← mul_sum, Option.elim, add_zero]
  have b' := (div_le_iff₀' c).2 b
  have a2 := pow_le_one₀ (n := 2) (norm_nonneg _) a
  have m2 := pow_le_one₀ (n := 2) (norm_nonneg _) m
  rw [one_div_mul_eq_div]
  refine (add_le_add le_rfl b').trans ?_
  simp only [alpha, Option.elim, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at *
  nlinarith [sq_nonneg ((χ y).re + μ.re), sq_nonneg ((χ y).im + μ.im)]
theorem qmat_enter {χ : Y → ℂ} (h : ∀ y, ‖χ y‖ ≤ 1) (J : Y → Prop) (q : ℝ) (t : Thin J q) :
    Lk (In J) (qmat χ) (fun v => ¬ In J v) √(6 * q) := lk_frob <| by
  rw [sum_in]
  have e : (univ.filter J).card • (1 / (Fintype.card Y : ℝ) * 5) ≤ 6 * q := by
    rw [nsmul_eq_mul, ← mul_assoc]
    linarith [t.div, t.nonneg]
  refine (sum_le_card_nsmul _ _ _ fun y hy => ?_).trans e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row_le h y) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  by_cases k : In J w
  · rw [if_neg (not_not.2 k)]
    exact mul_nonneg (by positivity) (mul_nonneg (mul_self_nonneg _) (sq_nonneg _))
  · rw [if_pos k, qmat_ne χ fun e => k ⟨y, e.symm, (mem_filter.1 hy).2⟩, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← alpha_some y y]
    exact le_of_eq (by simp only [Option.elim]; ring)
/-- Lemma 2, for any χ of modulus at most 1. -/
theorem good_qmat {χ : Y → ℂ} (h : ∀ y, ‖χ y‖ ≤ 1) : Good (qmat χ) := by
  refine ⟨(swap_con.mul fun v => nm_mono fun b => ?_).mul swap_con, qmat_enter h, fun J q t => ?_, fun J J' q t t' d => ?_⟩
  · rw [mulVec_diagonal, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by cases b; exacts [by simp, h _])
  · have := (qmat_enter (χ := star χ) (fun y => by simpa using h y) J q t).adj (Real.sqrt_nonneg _)
    rwa [qmat_adj, star_star] at this
  · have q0 := t.nonneg
    rw [← Real.sqrt_sq (show 0 ≤ 3 * q by positivity)]
    refine lk_frob ?_
    rw [sum_in]
    simp only [sum_in]
    refine (sum_le_card_nsmul _ _ _ fun y hy => sum_le_card_nsmul _ _ ((1 / (Fintype.card Y : ℝ) * 3) ^ 2)
      fun y' hy' => ?_).trans ?_
    · rw [qmat_ne χ fun e => d y (mem_filter.1 hy).2 (by rw [Option.some.inj e]; exact (mem_filter.1 hy').2), norm_neg, norm_mul,
        alpha_some, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
      exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h y) (mean_le h))) (h y'))).trans_eq
        (by norm_num)
    · simp only [nsmul_eq_mul]
      have := mul_le_mul t.div t'.div (by positivity) q0
      nlinarith

section parts
variable {B ι : Type} [Fintype B] {P P' Q Q' : B → Prop} {T : Matrix B B ℂ} {c d : ℝ}
theorem Lk.add_left (k : Lk (fun b => P b ∧ P' b) T Q c) (l : Lk (fun b => P b ∧ ¬ P' b) T Q d) : Lk P T Q (c + d) :=
  fun v hv => by
    have e : cut P (T *ᵥ v) = cut (fun b => P b ∧ P' b) (T *ᵥ v) + cut (fun b => P b ∧ ¬ P' b) (T *ᵥ v) := by
      funext b; by_cases a : P b <;> by_cases a' : P' b <;> simp [cut, a, a']
    rw [e, add_mul]
    exact (nm_add _ _).trans (add_le_add (k v hv) (l v hv))
theorem Lk.add_right (c0 : 0 ≤ c) (d0 : 0 ≤ d) (k : Lk P T (fun b => Q b ∧ Q' b) c)
    (l : Lk P T (fun b => Q b ∧ ¬ Q' b) d) : Lk P T Q (c + d) := fun v hv => by
  rw [← cut_split Q' v, mulVec_add, cut_add, cut_split, add_mul]
  exact (nm_add _ _).trans (add_le_add ((k _ hv.cut).trans (mul_le_mul_of_nonneg_left (cut_le _ _) c0))
    ((l _ hv.cut).trans (mul_le_mul_of_nonneg_left (cut_le _ _) d0)))
theorem sum_cut_le (s : Finset ι) {Qi : ι → B → Prop} {v : B → ℂ}
    (u : ∀ b, v b ≠ 0 → ∀ i ∈ s, ∀ j ∈ s, Qi i b → Qi j b → i = j) : ∑ i ∈ s, nm (cut (Qi i) v) ^ 2 ≤ nm v ^ 2 := by
  simp only [cut_sq]
  rw [nm_sq, sum_comm]
  refine sum_le_sum fun b _ => ?_
  by_cases z : v b = 0
  · simp [z]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  exact_mod_cast card_le_one.2 fun i hi j hj =>
    u b z i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
/-- A matrix of k × k blocks of norm at most c has norm at most kc. -/
theorem lk_grid (s : Finset ι) {Pi Qi : ι → B → Prop} (c0 : 0 ≤ c) (hP : ∀ b, P b → ∃ i ∈ s, Pi i b)
    (hQ : ∀ b, Q b → ∃ i ∈ s, Qi i b) (u : ∀ b, Q b → ∀ i ∈ s, ∀ j ∈ s, Qi i b → Qi j b → i = j)
    (k : ∀ l ∈ s, ∀ i ∈ s, Lk (Pi l) T (fun b => Q b ∧ Qi i b) c) : Lk P T Q (s.card * c) := fun v hv => by
  refine nm_le (by positivity) ((cut_union s fun b _ => hP b).trans ?_)
  have e : v = ∑ i ∈ s, cut (Qi i) v := funext fun b => by
    rw [Finset.sum_apply]
    by_cases z : v b = 0
    · simp [cut, z]
    obtain ⟨i, hi, a⟩ := hQ b (hv b z)
    exact ((sum_eq_single_of_mem i hi fun j hj ne => if_neg fun a' => ne (u b (hv b z) j hj i hi a' a)).trans
      (if_pos a)).symm
  have f : ∀ l ∈ s, nm (cut (Pi l) (T *ᵥ v)) ^ 2 ≤ c ^ 2 * (s.card * nm v ^ 2) := fun l hl => by
    have e' : cut (Pi l) (T *ᵥ v) = ∑ i ∈ s, cut (Pi l) (T *ᵥ cut (Qi i) v) := by
      conv_lhs => rw [e, mulVec_sum]
      funext b; simp only [cut, Finset.sum_apply]; split_ifs
      exacts [rfl, sum_const_zero.symm]
    have t := (nm_sum s _).trans (sum_le_sum fun i hi => k l hl i hi _ hv.cut)
    rw [← e', ← mul_sum] at t
    refine (pow_le_pow_left₀ (nm_nonneg _) t 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      (sum_cut_le s fun b z => u b (hv b z)) (Nat.cast_nonneg _))) (sq_nonneg _)
  exact (sum_le_card_nsmul _ _ _ f).trans_eq (by rw [nsmul_eq_mul]; ring)
end parts

section slot
variable {A : Finset X} {u : X → Matrix (Option Y) (Option Y) ℂ} {J : X → Y → Prop} {p : ℝ}
/-- No register of A matches. -/
def NoM (A : Finset X) (J : X → Y → Prop) (Γ : DB X Y) : Prop := ∀ x ∈ A, ¬ In (J x) (Γ x)
/-- At most one register of A matches. -/
def OneM (A : Finset X) (J : X → Y → Prop) (Γ : DB X Y) : Prop :=
  ∀ x ∈ A, ∀ x' ∈ A, In (J x) (Γ x) → In (J x') (Γ x') → x = x'
/-- The same registers of A match, with the same values. -/
def SameM (A : Finset X) (J : X → Y → Prop) (Γ Γ' : DB X Y) : Prop :=
  ∀ x ∈ A, (In (J x) (Γ x) ∨ In (J x) (Γ' x)) → Γ x = Γ' x

variable (g : ∀ x ∈ A, Good (u x)) (t : ∀ x ∈ A, Thin (J x) p) (p0 : 0 ≤ p)
include g t p0
/-- Lemma 3(c). -/
theorem slot_none : Lk (fun Γ => ¬ NoM A J Γ) (bat A u) (NoM A J) √(6 * A.card * p) := by
  have := Lk.union (P := fun Γ => ¬ NoM A J Γ) (T := bat A u) (Q := NoM A J) A (Pi := fun x Γ => In (J x) (Γ x))
    (a := fun _ => 6 * p) (fun _ _ => by positivity) (fun Γ _ _ _ n => by simpa [NoM] using n) fun x hx =>
      (lk_bat_one (fun x hx => (g x hx).con) hx (Real.sqrt_nonneg _) ((g x hx).enter _ _ (t x hx))).mono
        (fun _ _ _ _ a => a) fun Γ a => a x hx
  rwa [sum_const, nsmul_eq_mul, mul_left_comm, ← mul_assoc] at this
theorem slot_pair {x x' : X} (hx : x ∈ A) (hx' : x' ∈ A) (ne : x ≠ x') {v : DB X Y → ℂ} (hv : On (OneM A J) v) :
    nm (cut (fun Γ => In (J x) (Γ x) ∧ In (J x') (Γ x')) (bat A u *ᵥ v)) ^ 2
      ≤ 18 * p * (nm (cut (fun Γ => In (J x) (Γ x)) v) ^ 2 + nm (cut (fun Γ => In (J x') (Γ x')) v) ^ 2)
        + 108 * p ^ 2 * nm v ^ 2 := by
  have c := fun x hx => (g x hx).con
  have s0 := Real.sqrt_nonneg (6 * p)
  have s2 := Real.mul_self_sqrt (show 0 ≤ 6 * p by positivity)
  have e : v = cut (fun Γ => In (J x) (Γ x)) v + cut (fun Γ => In (J x') (Γ x')) v
      + cut (fun Γ => ¬ In (J x) (Γ x) ∧ ¬ In (J x') (Γ x')) v := funext fun Γ => by
    by_cases z : v Γ = 0
    · simp [cut, z]
    have := fun a b => ne (hv Γ z x hx x' hx' a b)
    by_cases a : In (J x) (Γ x) <;> by_cases b : In (J x') (Γ x') <;> simp_all [cut]
  have k1 := (lk_bat_one c hx' s0 ((g x' hx').enter _ _ (t x' hx'))).mono
    (P := fun Γ => In (J x) (Γ x) ∧ In (J x') (Γ x')) (Q := fun Γ => OneM A J Γ ∧ In (J x) (Γ x))
    (fun _ _ _ _ a => a.2) (fun Γ a b => ne (a.1 x hx x' hx' a.2 b)) _ hv.cut
  have k2 := (lk_bat_one c hx s0 ((g x hx).enter _ _ (t x hx))).mono
    (P := fun Γ => In (J x) (Γ x) ∧ In (J x') (Γ x')) (Q := fun Γ => OneM A J Γ ∧ In (J x') (Γ x'))
    (fun _ _ _ _ a => a.1) (fun Γ a b => ne (a.1 x hx x' hx' b a.2)) _ hv.cut
  have k3 := (lk_bat_two c hx hx' ne s0 s0 ((g x hx).enter _ _ (t x hx)) ((g x' hx').enter _ _ (t x' hx')) _
    (cut_on _ v)).trans (mul_le_mul_of_nonneg_left (cut_le _ _) (by positivity))
  have k := ((nm_add _ _).trans (add_le_add (nm_add _ _) le_rfl)).trans (add_le_add (add_le_add k1 k2) k3)
  rw [← cut_add, ← cut_add, ← mulVec_add, ← mulVec_add, ← e, s2] at k
  refine (pow_le_pow_left₀ (nm_nonneg _) k 2).trans ?_
  generalize nm (cut (fun Γ : DB X Y => In (J x) (Γ x)) v) = a
  generalize nm (cut (fun Γ : DB X Y => In (J x') (Γ x')) v) = b
  have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  refine (h3 _ _ _).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
/-- Lemma 3(b). -/
theorem slot_one : Lk (fun Γ => ¬ OneM A J Γ) (bat A u) (OneM A J) √(21 * A.card * p) := by
  by_cases big : 1 ≤ 21 * A.card * p
  · exact (con_bat fun x hx => (g x hx).con).lk.le (Real.one_le_sqrt.2 big)
  refine fun v hv => nm_le' (by positivity) ?_
  have two : 2 * nm (cut (fun Γ => ¬ OneM A J Γ) (bat A u *ᵥ v)) ^ 2
      ≤ ∑ z ∈ A.offDiag, nm (cut (fun Γ => In (J z.1) (Γ z.1) ∧ In (J z.2) (Γ z.2)) (bat A u *ᵥ v)) ^ 2 := by
    simp only [cut_sq]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun Γ _ => ?_
    by_cases n : OneM A J Γ
    · rw [if_neg (not_not.2 n), mul_zero]
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    rw [if_pos n]
    simp only [OneM, not_forall] at n
    obtain ⟨x, hx, x', hx', a, b, ne⟩ := n
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := {(x, x'), (x', x)})
      (by simp [insert_subset_iff, hx, hx', ne, Ne.symm ne]) fun _ _ _ => by split_ifs <;> positivity)
    rw [sum_pair fun e => ne (Prod.ext_iff.1 e).1, if_pos ⟨a, b⟩, if_pos ⟨b, a⟩, two_mul]
  have s := sum_cut_le A (Qi := fun x (Γ : DB X Y) => In (J x) (Γ x)) hv
  have t2 := two.trans ((sum_le_sum fun z hz => slot_pair g t p0 (mem_offDiag.1 hz).1 (mem_offDiag.1 hz).2.1
    (mem_offDiag.1 hz).2.2 hv).trans (sum_le_sum_of_subset_of_nonneg (t := A ×ˢ A)
      (fun z hz => mem_product.2 ⟨(mem_offDiag.1 hz).1, (mem_offDiag.1 hz).2.1⟩) fun _ _ _ => by positivity))
  simp only [sum_product, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul] at t2
  have k0 : 0 ≤ A.card * p := by positivity
  have a := mul_le_mul_of_nonneg_left s k0
  have b := mul_le_mul_of_nonneg_left (not_le.1 big).le (mul_nonneg k0 (sq_nonneg (nm v)))
  nlinarith [mul_nonneg k0 (sq_nonneg (nm v))]
/-- Lemma 3(a), for a predicate G that is a union of cells. -/
theorem slot_cells {G : DB X Y → Prop} {Γ0 : DB X Y}
    (hG : ∀ Γ Γ', Off A Γ0 Γ → Off A Γ0 Γ' → OneM A J Γ → OneM A J Γ' → SameM A J Γ Γ' → G Γ → G Γ') :
    Lk (fun Γ => G Γ ∧ OneM A J Γ) (bat A u) (fun Γ => (¬ G Γ ∧ OneM A J Γ) ∧ Off A Γ0 Γ)
      (√(6 * A.card * p) + 6 * A.card * p) := by
  have c := fun x hx => (g x hx).con
  have s0 := Real.sqrt_nonneg (6 * p)
  have both : Lk (fun Γ => (G Γ ∧ OneM A J Γ) ∧ ¬ NoM A J Γ) (bat A u)
      (fun Γ => ((¬ G Γ ∧ OneM A J Γ) ∧ Off A Γ0 Γ) ∧ ¬ NoM A J Γ) (6 * A.card * p) := by
    rw [show 6 * A.card * p = A.card * (6 * p) by ring]
    refine lk_grid A (Pi := fun x Γ => (G Γ ∧ OneM A J Γ) ∧ In (J x) (Γ x)) (Qi := fun x Γ => In (J x) (Γ x))
      (by positivity) (fun Γ a => ?_) (fun Γ a => by simpa [NoM] using a.2) (fun Γ a => a.1.1.2) fun l hl i hi => ?_
    · obtain ⟨x, hx, b⟩ : ∃ x ∈ A, In (J x) (Γ x) := by simpa [NoM] using a.2
      exact ⟨x, hx, a.1, b⟩
    by_cases e : l = i
    · subst e
      refine ((lk_bat_one c hl (by positivity) ((g l hl).move
        (fun y => J l y ∧ ∃ Γ, Off A Γ0 Γ ∧ OneM A J Γ ∧ Γ l = some y ∧ G Γ)
        (fun y => J l y ∧ ∃ Γ, Off A Γ0 Γ ∧ OneM A J Γ ∧ Γ l = some y ∧ ¬ G Γ) p
        ((t l hl).mono fun _ a => a.1) ((t l hl).mono fun _ a => a.1) ?_)).mono ?_ ?_).le (by linarith)
      · rintro y ⟨j, Γ, o, m, e, a⟩ ⟨-, Γ', o', m', e', a'⟩
        refine a' (hG Γ Γ' o o' m m' (fun x hx k => ?_) a)
        obtain rfl : x = l := k.elim (fun k => m x hx l hl k ⟨y, e, j⟩) fun k => m' x hx l hl k ⟨y, e', j⟩
        rw [e, e']
      · rintro Γ Γ' z a ⟨b, y, e, j⟩
        exact ⟨y, e, j, Γ, fun x hx => (bat_off z x hx).trans (a.1.1.2 x hx), b.2, e, b.1⟩
      · rintro Γ ⟨a, y, e, j⟩
        exact ⟨y, e, j, Γ, a.1.2, a.1.1.2, e, a.1.1.1⟩
    · have := lk_bat_two c hl hi e s0 s0 ((g l hl).enter _ _ (t l hl)) ((g i hi).leave _ _ (t i hi))
      rw [Real.mul_self_sqrt (by positivity)] at this
      exact this.mono (fun Γ _ _ _ a => ⟨a.2, fun b => e (a.1.2 l hl i hi a.2 b)⟩)
        fun Γ a => ⟨fun b => e (a.1.1.1.2 l hl i hi b a.2), a.2⟩
  by_cases z : ∃ Γ, Off A Γ0 Γ ∧ NoM A J Γ ∧ G Γ
  · obtain ⟨Γ1, o, n, a⟩ := z
    have no : ∀ Γ, (¬ G Γ ∧ OneM A J Γ) ∧ Off A Γ0 Γ → ¬ NoM A J Γ := fun Γ b n' =>
      b.1.1 (hG Γ1 Γ o b.2 (fun x hx _ _ k _ => (n x hx k).elim) b.1.2
        (fun x hx k => (k.elim (n x hx) (n' x hx)).elim) a)
    have back := (slot_none (fun x hx => (g x hx).adj) t p0).adj (Real.sqrt_nonneg _)
    rw [← bat_adj, conjTranspose_conjTranspose] at back
    exact Lk.add_left (P' := NoM A J) (back.mono (fun _ _ _ _ b => b.2) no)
      (both.mono (fun _ _ _ _ b => b) fun Γ b => ⟨b, no Γ b⟩)
  · have no : ∀ Γ Γ', bat A u Γ Γ' ≠ 0 → Off A Γ0 Γ' → G Γ → ¬ NoM A J Γ := fun Γ Γ' k o a n =>
      z ⟨Γ, fun x hx => (bat_off k x hx).trans (o x hx), n, a⟩
    exact Lk.add_right (Q' := NoM A J) (Real.sqrt_nonneg _) (by positivity)
      ((slot_none g t p0).mono (fun Γ Γ' k a b => no Γ Γ' k a.1.2 b.1) fun _ a => a.2)
      (both.mono (fun Γ Γ' k a b => ⟨b, no Γ Γ' k a.1.2 b.1⟩) fun _ a => a)
omit g t in
theorem slot_num {k : ℝ} (k0 : 0 ≤ k) (h : k * p ≤ 1 / 2 ^ 20) : √(6 * k * p) + 6 * k * p ≤ √(6.03 * k * p) := by
  have n : 0 ≤ 6 * k * p := by positivity
  have s0 := Real.sqrt_nonneg (6 * k * p)
  have s2 := Real.sq_sqrt n
  have s : √(6 * k * p) ≤ 0.0024 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_le_mul_of_nonneg_left s n, mul_le_mul_of_nonneg_left h n]
end slot

end DepthBound
