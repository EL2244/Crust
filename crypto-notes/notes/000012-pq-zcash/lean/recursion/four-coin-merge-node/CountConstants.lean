import Mathlib
open Polynomial Finset
namespace ShortnessTest
variable {Z : Type*} [AddCommGroup Z]

structure Size (Z : Type*) [AddCommGroup Z] where
  N : Z → ℝ
  neg : ∀ x, N (-x) = N x
  add : ∀ x y, N (x + y) ≤ N x + N y

def Tern (p : Polynomial ℤ) : Prop := p ≠ 0 ∧ ∀ i, p.coeff i = -1 ∨ p.coeff i = 0 ∨ p.coeff i = 1

def Le (S : Size Z) (w : PolynomialModule ℤ Z) (E : ℝ) : Prop := ∀ i, S.N (w.coeff i) ≤ E

lemma Size.zero_nonneg (S : Size Z) : 0 ≤ S.N 0 := by
  have := S.add 0 0; simp only [add_zero] at this; linarith
lemma Size.nonneg (S : Size Z) (x : Z) : 0 ≤ S.N x := by
  have h := S.add x (-x); have := S.zero_nonneg
  rw [add_neg_cancel, S.neg] at h; linarith
lemma Size.sub (S : Size Z) (x y : Z) : S.N (x - y) ≤ S.N x + S.N y := by
  rw [sub_eq_add_neg, ← S.neg y]; exact S.add _ _
lemma coeff_sub' (x y : PolynomialModule ℤ Z) (i : ℕ) : (x - y).coeff i = x.coeff i - y.coeff i := by
  have : (x - y).coeff = x.coeff - y.coeff := map_sub PolynomialModule.coeffAddEquiv x y
  rw [this]; rfl
lemma Le.sub {S : Size Z} {x y : PolynomialModule ℤ Z} {a b : ℝ} (hx : Le S x a) (hy : Le S y b) :
    Le S (x - y) (a + b) := fun i => by
  rw [coeff_sub']; exact (S.sub _ _).trans (add_le_add (hx i) (hy i))

/-! ## the constants c_j^(m) -/
/-- 1/(1-2T) -/
noncomputable def V : PowerSeries ℤ := PowerSeries.mk fun n => 2 ^ n
lemma V_inv : V * (1 - 2 * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  cases n with
  | zero => simp [V]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, mul_two, map_add]
    simp [V, PowerSeries.coeff_one, pow_succ, mul_two]
/-- (1-T)/(1-2T) -/
noncomputable def G : PowerSeries ℤ := (1 - PowerSeries.X) * V
/-- c_j^(m) = sum_(i ≤ j) [T^i] ((1-T)/(1-2T))^m -/
noncomputable def c (m j : ℕ) : ℤ := ∑ i ∈ range (j + 1), PowerSeries.coeff i (G ^ m)

lemma coeff_mul_U (A : PowerSeries ℤ) (j : ℕ) :
    PowerSeries.coeff j (A * PowerSeries.mk 1) = ∑ i ∈ range (j + 1), PowerSeries.coeff i A := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => PowerSeries.coeff i A * PowerSeries.coeff k (PowerSeries.mk (1 : ℕ → ℤ)))]
  simp

lemma c_rec (m n : ℕ) : c (m + 1) n = c m n + ∑ k ∈ range n, c (m + 1) k := by
  have hU : (PowerSeries.mk 1 : PowerSeries ℤ) * (1 - PowerSeries.X) = 1 :=
    PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have hV := V_inv
  have key : G ^ (m + 1) * PowerSeries.mk 1 = G ^ m * PowerSeries.mk 1 +
      (G ^ (m + 1) * PowerSeries.mk 1 * PowerSeries.mk 1) * PowerSeries.X := by
    have hG : G = 1 + G * PowerSeries.mk 1 * PowerSeries.X := by
      unfold G
      linear_combination hV - (V * PowerSeries.X) * hU
    rw [pow_succ]
    linear_combination (G ^ m * PowerSeries.mk 1) * hG
  have hc : ∀ m n, c m n = PowerSeries.coeff n (G ^ m * PowerSeries.mk 1) := fun m n => by
    rw [coeff_mul_U]; rfl
  rw [hc (m + 1) n, key, map_add, ← hc]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X, coeff_mul_U]
    simp only [hc]

lemma c_zero (n : ℕ) : c 0 n = 1 := by
  simp [c, PowerSeries.coeff_one]
lemma c_zero' (m : ℕ) : c m 0 = 1 := by
  induction m with
  | zero => exact c_zero 0
  | succ m ih => rw [c_rec, ih]; simp
lemma c_ss (m n : ℕ) : c (m + 1) (n + 1) = c m (n + 1) - c m n + 2 * c (m + 1) n := by
  have h1 := c_rec m (n + 1); have h2 := c_rec m n
  rw [sum_range_succ] at h1; linarith
lemma c_pos (m n : ℕ) : 1 ≤ c m n := by
  induction m generalizing n with
  | zero => simp [c_zero]
  | succ m ih =>
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      rw [c_rec]
      have : 0 ≤ ∑ k ∈ range n, c (m + 1) k :=
        sum_nonneg fun k hk => by have := ihn k (mem_range.1 hk); linarith
      have := ih n; linarith
lemma c_mono (m : ℕ) : Monotone (c m) := by
  induction m with
  | zero => intro a b _; simp [c_zero]
  | succ m ih =>
    refine monotone_nat_of_le_succ fun n => ?_
    have := ih (Nat.le_succ n); have := c_pos (m + 1) n
    rw [c_ss]; simp only [Nat.succ_eq_add_one] at *; linarith
lemma c_one (n : ℕ) : c 1 n = 2 ^ n := by
  induction n with
  | zero => simp [c_zero']
  | succ n ih => have := c_ss 0 n; simp only [zero_add, c_zero] at this; rw [this, ih]; ring
/-- the slacks 4/80/2304 (mu=2) and 8/304/13568 (mu=3) at m0 = 1/8/16 -/
theorem slacks : 2 ^ 2 * c 2 0 = 4 ∧ 2 ^ 2 * c 2 3 = 80 ∧ 2 ^ 2 * c 2 7 = 2304 ∧
    2 ^ 3 * c 3 0 = 8 ∧ 2 ^ 3 * c 3 3 = 304 ∧ 2 ^ 3 * c 3 7 = 13568 := by
  have a := fun n => c_ss 1 n
  have b := fun n => c_ss 2 n
  simp only [c_one] at a
  have z2 := c_zero' 2; have z3 := c_zero' 3
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4; have a5 := a 5; have a6 := a 6
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6
  norm_num at *
  omega

/-! ## one division step on Z-indexed sequences -/
lemma size_add_sum (S : Size Z) (x : Z) (a : ℕ → ℤ) (u : ℕ → Z) (B : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) (hu : ∀ i < n, S.N (u i) ≤ B i) :
    S.N (x - ∑ i ∈ range n, a i • u i) ≤ S.N x + ∑ i ∈ range n, B i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun i hi => hu i (by omega)
    have h := hu n (by omega)
    have h0 := S.nonneg (u n)
    rw [sum_range_succ, sum_range_succ, ← sub_sub]
    rcases ha n with e | e | e <;> rw [e]
    · have := S.add (x - ∑ i ∈ range n, a i • u i) (u n)
      simp only [neg_smul, one_smul, sub_neg_eq_add]; linarith
    · simp only [zero_smul, sub_zero]; linarith
    · have := S.sub (x - ∑ i ∈ range n, a i • u i) (u n)
      simp only [one_smul]; linarith

section step
variable (a : ℤ → ℤ) (u v : ℤ → Z) (t k : ℤ) (ha0 : ∀ i < t, a i = 0) (hu0 : ∀ i < k, u i = 0)
  (hv : ∀ n, v n = ∑ᶠ i, a i • u (n - i))
include ha0 hu0 hv
lemma step_van : ∀ n < k + t, v n = 0 := fun n hn => by
  rw [hv]
  refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
  by_cases h : i < t
  · rw [ha0 i h, zero_smul]
  · rw [hu0 _ (by omega), smul_zero]
lemma step_sum (n : ℕ) : v (k + t + n) = ∑ j ∈ range (n + 1), a (t + n - j) • u (k + j) := by
  rw [hv, finsum_eq_sum_of_support_subset (s := (range (n + 1)).image fun j : ℕ => t + n - j)]
  · rw [sum_image (fun x _ y _ h => by omega)]
    refine sum_congr rfl fun j _ => ?_
    congr 2; ring
  · intro i hi
    simp only [Function.mem_support] at hi
    have h1 : ¬ i < t := fun h => hi (by rw [ha0 i h, zero_smul])
    have h2 : ¬ k + t + n - i < k := fun h => hi (by rw [hu0 _ h, smul_zero])
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨(t + n - i).toNat, by omega, by omega⟩
lemma step_bound (S : Size Z) (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) (hat : a t ≠ 0) (m : ℕ) (E : ℝ)
    (hb : ∀ n : ℕ, S.N (v (k + t + n)) ≤ c m n * E) (n : ℕ) :
    S.N (u (k + n)) ≤ c (m + 1) n * E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := step_sum a u v t k ha0 hu0 hv n
    rw [sum_range_succ, add_sub_cancel_right] at h
    have h2 := size_add_sum S (v (k + t + n)) (fun j => a (t + n - j)) (fun j => u (k + j))
      (fun j => c (m + 1) j * E) n (fun i => ha _) ih
    have h3 : v (k + t + n) - ∑ j ∈ range n, a (t + n - j) • u (k + j) = a t • u (k + n) := by
      rw [h]; abel
    have h4 : S.N (a t • u (k + n)) = S.N (u (k + n)) := by
      rcases ha t with e | e | e
      · rw [e, neg_smul, one_smul, S.neg]
      · exact absurd e hat
      · rw [e, one_smul]
    rw [h3, h4] at h2
    rw [c_rec]; push_cast; rw [add_mul, sum_mul]
    have := hb n; linarith
end step

/-- extension by zero to integer indices -/
def ex {A : Type*} [Zero A] (f : ℕ → A) (n : ℤ) : A := if 0 ≤ n then f n.toNat else 0
@[simp] lemma ex_nat {A : Type*} [Zero A] (f : ℕ → A) (n : ℕ) : ex f n = f n := by simp [ex]
lemma ex_neg {A : Type*} [Zero A] (f : ℕ → A) (n : ℤ) (h : n < 0) : ex f n = 0 := by
  simp [ex, not_le.2 h]

lemma conv (d : Polynomial ℤ) (w : PolynomialModule ℤ Z) (n : ℤ) :
    ex (d • w).coeff n = ∑ᶠ i, ex d.coeff i • ex w.coeff (n - i) := by
  by_cases hn : n < 0
  · rw [ex_neg _ _ hn]
    exact (step_van (ex d.coeff) (ex w.coeff) _ 0 0 (ex_neg _) (ex_neg _) (fun _ => rfl) n
      (by omega)).symm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    have := step_sum (ex d.coeff) (ex w.coeff) _ 0 0 (ex_neg _) (ex_neg _) (fun _ => rfl) n
    simp only [zero_add] at this
    rw [this, ex_nat, PolynomialModule.smul_apply, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    have : (n : ℤ) - j = ((n - j : ℕ) : ℤ) := by have := mem_range.1 hj; omega
    rw [this]; simp

lemma conv_neg (d : Polynomial ℤ) (w : PolynomialModule ℤ Z) (n : ℤ) :
    ex (d • w).coeff (-n) = ∑ᶠ i, ex d.coeff (-i) • ex w.coeff (-(n - i)) := by
  rw [conv, ← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun i => ?_
  congr 2; simp; ring

lemma ex_tern {d : Polynomial ℤ} (hd : Tern d) (i : ℤ) :
    ex d.coeff i = -1 ∨ ex d.coeff i = 0 ∨ ex d.coeff i = 1 := by
  unfold ex; split_ifs
  · exact hd.2 _
  · simp

lemma Le.ex {S : Size Z} {w : PolynomialModule ℤ Z} {E : ℝ} (h : Le S w E) (n : ℤ) :
    S.N (ex w.coeff n) ≤ E := by
  unfold ShortnessTest.ex; split_ifs
  · exact h _
  · obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset w.coeff.support
    have := h i; rwa [Finsupp.notMem_support_iff.1 hi] at this

lemma low_int (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (k : ℤ) (hk : ∀ i < k, ex w.coeff i = 0) (h : Le S (L.prod • w) E)
    (n : ℕ) : S.N (ex w.coeff (k + n)) ≤ c L.length n * E := by
  induction L generalizing w k n with
  | nil => simp only [List.prod_nil, one_smul] at h; simpa [c_zero] using h.ex _
  | cons d L ih =>
    have hd := hL d (by simp)
    rw [List.prod_cons, mul_comm, mul_smul] at h
    have ha0 : ∀ i < (d.natTrailingDegree : ℤ), ex d.coeff i = 0 := fun i hi => by
      unfold ex; split_ifs
      · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      · rfl
    refine step_bound (ex d.coeff) (ex w.coeff) (ex (d • w).coeff) _ k ha0 hk (conv d w) S
      (ex_tern hd) ?_ L.length E ?_ n
    · rw [ex_nat]; exact trailingCoeff_nonzero_iff_nonzero.2 hd.1
    · exact ih (fun e he => hL e (by simp [he])) _ _
        (step_van _ _ _ _ k ha0 hk (conv d w)) h

lemma top_int (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (k : ℤ) (hk : ∀ i < k, ex w.coeff (-i) = 0)
    (h : Le S (L.prod • w) E)
    (n : ℕ) : S.N (ex w.coeff (-(k + n))) ≤ c L.length n * E := by
  induction L generalizing w k n with
  | nil => simp only [List.prod_nil, one_smul] at h; simpa [c_zero] using h.ex _
  | cons d L ih =>
    have hd := hL d (by simp)
    rw [List.prod_cons, mul_comm, mul_smul] at h
    have ha0 : ∀ i < -(d.natDegree : ℤ), ex d.coeff (-i) = 0 := fun i hi => by
      unfold ex; split_ifs
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    refine step_bound (fun i => ex d.coeff (-i)) (fun i => ex w.coeff (-i))
      (fun i => ex (d • w).coeff (-i)) _ k ha0 hk (conv_neg d w) S
      (fun i => ex_tern hd _) ?_ L.length E ?_ n
    · simp only [neg_neg, ex_nat]; exact leadingCoeff_ne_zero.2 hd.1
    · exact ih (fun e he => hL e (by simp [he])) _ _
        (step_van (fun i => ex d.coeff (-i)) (fun i => ex w.coeff (-i))
          (fun i => ex (d • w).coeff (-i)) _ k ha0 hk (conv_neg d w)) h

/-- Low end: if w vanishes below k (k = trailing degree, or 0), coefficient k+j is ≤ c_j^(m) E. -/
theorem fact_low (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (k : ℕ) (hk : ∀ i < k, w.coeff i = 0) (h : Le S (L.prod • w) E)
    (j : ℕ) : S.N (w.coeff (k + j)) ≤ c L.length j * E := by
  have := low_int S E L hL w k (fun i hi => by
    unfold ex; split_ifs
    · exact hk _ (by omega)
    · rfl) h j
  rwa [← Nat.cast_add, ex_nat] at this

/-- High end: if w vanishes from m0 on, coefficient m0-1-j is ≤ c_j^(m) E. -/
theorem fact_high (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (m0 : ℕ) (hk : ∀ i, m0 ≤ i → w.coeff i = 0)
    (h : Le S (L.prod • w) E) (j : ℕ) (hj : j < m0) :
    S.N (w.coeff (m0 - 1 - j)) ≤ c L.length j * E := by
  have := top_int S E L hL w (1 - m0) (fun i hi => by
    unfold ex; split_ifs
    · exact hk _ (by omega)
    · rfl) h j
  rwa [show -((1 : ℤ) - m0 + j) = ((m0 - 1 - j : ℕ) : ℤ) by omega, ex_nat] at this

/-- Both ends: deg w < m0, h = ceil(m0/2): |Δ w| ≤ E gives |w| ≤ c_(h-1)^(m) E. -/
theorem fact_all (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (m0 : ℕ) (hk : ∀ i, m0 ≤ i → w.coeff i = 0)
    (h : Le S (L.prod • w) E) : Le S w (c L.length ((m0 + 1) / 2 - 1) * E) := fun i => by
  have hE : 0 ≤ E := (S.nonneg _).trans (h 0)
  have mono : ∀ j, j ≤ (m0 + 1) / 2 - 1 →
      (c L.length j : ℝ) * E ≤ c L.length ((m0 + 1) / 2 - 1) * E := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast c_mono _ hj) hE
  by_cases h1 : m0 ≤ i
  · have := h.ex (-1)
    rw [ex_neg _ _ (by omega)] at this
    have h2 := mono 0 (by omega)
    rw [c_zero'] at h2
    rw [hk i h1]; push_cast at h2; linarith
  · by_cases h2 : i ≤ (m0 + 1) / 2 - 1
    · have := fact_low S E L hL w 0 (by omega) h i
      rw [zero_add] at this; exact this.trans (mono i h2)
    · have := fact_high S E L hL w m0 hk h (m0 - 1 - i) (by omega)
      rw [show m0 - 1 - (m0 - 1 - i) = i by omega] at this
      exact this.trans (mono _ (by omega))

theorem big_entry_fact (S : Size Z) (E : ℝ) (L : List (Polynomial ℤ)) (hL : ∀ d ∈ L, Tern d)
    (w : PolynomialModule ℤ Z) (m0 : ℕ) (hk : ∀ i, m0 ≤ i → w.coeff i = 0)
    (hbig : ∃ i, c L.length ((m0 + 1) / 2 - 1) * E < S.N (w.coeff i)) :
    ¬ Le S (L.prod • w) E := fun h => by
  obtain ⟨i, hi⟩ := hbig
  exact absurd (fact_all S E L hL w m0 hk h i) (not_le.2 hi)

#print axioms fact_low
#print axioms fact_high
#print axioms big_entry_fact
#print axioms slacks
end ShortnessTest
