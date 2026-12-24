import Mathlib
import Words.Rounding
/-! FIPS 204 rounding at q = 8380417, γ2 = (q-1)/32 = 261888, d = 13; negacyclic product; extraction. -/
namespace RoundingExtraction

open Words.Rounding
export Words.Rounding (modpm useHint makeHint)

/-- the outputs of Decompose and of Power2Round -/
def hi (r : ℤ) : ℤ := (decompose r).1
def lo (r : ℤ) : ℤ := (decompose r).2
def p2hi (r : ℤ) : ℤ := (power2Round r).1
def p2lo (r : ℤ) : ℤ := (power2Round r).2

theorem modpm_eq (r : ℤ) (a : ℕ) [NeZero a] : modpm r a = if r % a ≤ a / 2 then r % a else r % a - a :=
  Words.Rounding.modpm_eq r a
theorem useHint_eq (h : Bool) (r : ℤ) :
    useHint h r = if h then (if lo r > 0 then (hi r + 1) % 16 else (hi r - 1) % 16) else hi r :=
  congrFun₂ useHint_eq_fast h r
theorem makeHint_eq (z r : ℤ) : makeHint z r = decide (hi r ≠ hi (r + z)) := congrFun₂ makeHint_eq_fast z r

theorem decomp (r : ℤ) : 0 ≤ hi r ∧ hi r ≤ 15 ∧ -261888 ≤ lo r ∧ lo r ≤ 261888 ∧
    (lo r = -261888 → hi r = 0) ∧ ∃ k, r = 523776 * hi r + lo r + 8380417 * k := by
  have h0 : 0 ≤ r % 8380417 := by omega
  have h1 : r % 8380417 < 8380417 := by omega
  have h2 : r = r % 8380417 + 8380417 * (r / 8380417) := by omega
  rw [hi, lo, decompose_eq_fast]
  unfold Fast.decompose Fast.modpm
  generalize r % 8380417 = p at *
  generalize r / 8380417 = k at *
  split_ifs with a b c <;> dsimp only
  · refine ⟨by omega, by omega, by omega, by omega, by omega, k + 1, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, k, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, k + 1, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, k, by omega⟩

/-- fibres of hi: 2 g2 j + (-g2, g2], and [-g2, g2] for j = 0 -/
theorem decomp_unique (r j x k : ℤ) (hj0 : 0 ≤ j) (hj : j ≤ 15) (hx0 : -261888 ≤ x) (hx : x ≤ 261888)
    (hc : x = -261888 → j = 0) (h : r = 523776 * j + x + 8380417 * k) : hi r = j ∧ lo r = x := by
  obtain ⟨a, b, c, d, e, k', f⟩ := decomp r
  generalize hi r = J at *
  generalize lo r = X at *
  have hk : k = k' := by
    by_cases h1 : x = -261888 <;> by_cases h2 : X = -261888 <;> omega
  subst hk
  by_cases h1 : x = -261888 <;> by_cases h2 : X = -261888 <;> omega

theorem hi_congr (r k : ℤ) : hi (r + 8380417 * k) = hi r ∧ lo (r + 8380417 * k) = lo r := by
  obtain ⟨a, b, c, d, e, k', f⟩ := decomp r
  exact decomp_unique _ _ _ (k' + k) a b c d e (by omega)

theorem hi_stable_small_add (a x b : ℤ) (h : |lo a| < 261888 - b) (hx : |x| ≤ b) :
    hi (a + x) = hi a ∧ lo (a + x) = lo a + x := by
  obtain ⟨p, q, c, d, e, k, f⟩ := decomp a
  rw [abs_lt] at h; rw [abs_le] at hx
  exact decomp_unique _ _ _ k p q (by omega) (by omega) (by omega) (by omega)

theorem hi_eq_diff_bound (a a' : ℤ) (h : hi a = hi a') : ∃ u k, |u| ≤ 523776 ∧ a - a' = u + 8380417 * k := by
  obtain ⟨_, _, c, d, _, k, f⟩ := decomp a
  obtain ⟨_, _, c', d', _, k', f'⟩ := decomp a'
  exact ⟨lo a - lo a', k - k', by rw [abs_le]; omega, by omega⟩

theorem useHint_residue_bound (h : Bool) (v : ℤ) : ∃ u k, |u| ≤ (if h then 523777 else 261888) ∧
    v = 523776 * useHint h v + u + 8380417 * k := by
  obtain ⟨a, b, c, d, e, k, f⟩ := decomp v
  rw [useHint_eq]
  cases h
  · exact ⟨lo v, k, by simp only [Bool.false_eq_true, if_false, abs_le]; omega, by simpa using f⟩
  · simp only [if_true]
    split_ifs with h1
    · by_cases h2 : hi v = 15
      · exact ⟨lo v - 523777, k + 1, by rw [abs_le]; omega, by omega⟩
      · exact ⟨lo v - 523776, k, by rw [abs_le]; omega, by omega⟩
    · by_cases h2 : hi v = 0
      · exact ⟨lo v + 523777, k - 1, by rw [abs_le]; omega, by omega⟩
      · exact ⟨lo v + 523776, k, by rw [abs_le]; omega, by omega⟩

/-- 2 g2 + 1 is attained -/
theorem useHint_residue_sharp : useHint true 0 = 15 ∧ modpm (0 - 523776 * 15) 8380417 = 523777 := by
  simp only [useHint_eq, modpm_eq, hi, lo, decompose_eq_fast]; decide

theorem useHint_flag_ne (v : ℤ) : useHint false v ≠ useHint true v := by
  obtain ⟨a, b, -⟩ := decomp v
  simp only [useHint_eq, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

/-- hint: with |y| < g2 the verifier recovers hi v from v + y -/
theorem hint_correct_lt (v y : ℤ) (hy : |y| < 261888) :
    useHint (makeHint (-y) (v + y)) (v + y) = hi v := by
  obtain ⟨a, b, c, d, e, k, f⟩ := decomp v
  obtain ⟨a', b', c', d', e', k', f'⟩ := decomp (v + y)
  rw [abs_lt] at hy
  rw [useHint_eq, makeHint_eq]
  have : v + y + -y = v := by ring
  rw [this]
  generalize hi v = J at *
  generalize lo v = X at *
  generalize hi (v + y) = J' at *
  generalize lo (v + y) = X' at *
  have hk : k' = k ∨ k' = k + 1 ∨ k' = k - 1 := by omega
  by_cases hJ : J' = J
  · simp [hJ]
  · simp only [ne_eq, hJ, not_false_eq_true, decide_true, if_true]
    rcases hk with rfl | rfl | rfl <;> split_ifs <;> omega

/-- the case |y| ≤ tau 2^12 ≤ 245760 -/
theorem hint_correct (v y : ℤ) (hy : |y| ≤ 245760) :
    useHint (makeHint (-y) (v + y)) (v + y) = hi v := hint_correct_lt v y (by omega)

/-- the centred lift of v - 2 g2 UseHint(h, v) -/
def resid (h : Bool) (v : ℤ) : ℤ := modpm (v - 523776 * useHint h v) 8380417

theorem resid_spec (h : Bool) (v : ℤ) : |resid h v| ≤ (if h then 523777 else 261888) ∧
    ∃ k, v = 523776 * useHint h v + resid h v + 8380417 * k := by
  obtain ⟨u, k, hu, e⟩ := useHint_residue_bound h v
  have hb : |u| ≤ 523777 := hu.trans (by split_ifs <;> omega)
  have : resid h v = u := by
    rw [resid, modpm_eq]
    have : v - 523776 * useHint h v = u + 8380417 * k := by omega
    rw [this]; rw [abs_le] at hb; split_ifs <;> omega
  rw [this]; exact ⟨hu, k, e⟩

theorem p2r (r : ℤ) : 0 ≤ p2hi r ∧ p2hi r ≤ 1023 ∧ -4096 < p2lo r ∧ p2lo r ≤ 4096 ∧
    ∃ k, 8192 * p2hi r + p2lo r = r + 8380417 * k := by
  have h0 : 0 ≤ r % 8380417 := by omega
  have h1 : r % 8380417 < 8380417 := by omega
  have h2 : r = r % 8380417 + 8380417 * (r / 8380417) := by omega
  simp only [p2hi, p2lo, power2Round_eq_fast, Fast.power2Round, Fast.modpm]
  generalize r % 8380417 = p at *
  generalize r / 8380417 = k at *
  split_ifs <;> exact ⟨by omega, by omega, by omega, by omega, -k, by omega⟩

/-! constants -/
def zeta (tau : ℤ) : ℤ := 2 * 261888 + 1 + tau * 4096
def zbox (beta : ℤ) : ℤ := 524288 - beta - 1
def cap (tau beta B : ℤ) : ℤ := zbox beta - beta - tau * B
theorem consts : (8380417 : ℤ) = 2^23 - 2^13 + 1 ∧ (8380417 - 1 : ℤ) = 32 * 261888 ∧
    zeta 49 = 724481 ∧ zeta 60 = 769537 ∧ zbox 196 = 524091 ∧ zbox 120 = 524167 ∧
    cap 60 120 3456 = 316687 ∧ zbox 120 + 60 * 3456 = 731527 ∧ zeta 60 - 120 = 769417 ∧
    (261888 + 60 * 4096 : ℤ) = 507648 ∧ (261888 + 49 * 4096 : ℤ) = 462592 := by
  unfold cap zeta zbox; norm_num
theorem single87 (B : ℤ) : zbox 120 + 60 * B ≤ zeta 60 ↔ B ≤ 4089 := by unfold zeta zbox; omega
theorem single65 (B : ℤ) : zbox 196 + 49 * B ≤ zeta 49 ↔ B ≤ 4089 := by unfold zeta zbox; omega
theorem multi87 (B : ℤ) : zbox 120 + 60 * B ≤ zeta 60 - 120 ↔ B ≤ 4087 := by unfold zeta zbox; omega
theorem multi65 (B : ℤ) : zbox 196 + 49 * B ≤ zeta 49 - 196 ↔ B ≤ 4085 := by unfold zeta zbox; omega

/-- at outcome 0 the hashed point hi w equals hi (w - c s2) -/
theorem point_public (w cs β : ℤ) (hcs : |cs| ≤ β) (h : |lo (w - cs)| < 261888 - β) :
    hi w = hi (w - cs) := by
  have := (hi_stable_small_add (w - cs) cs β h hcs).1
  rwa [sub_add_cancel] at this

/-! generic shift -/
section generic
variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
theorem extract_generic (f : X →ₗ[R] Y) (c : R) (x' r : X) (t L w : Y) (V P G : Set X)
    (hV : x' ∈ V) (hP : r ∈ P) (slack : ∀ a ∈ V, ∀ b ∈ P, a - c • b ∈ G)
    (ver : f x' - c • L = w) (link : L = t + f r) :
    x' - c • r ∈ G ∧ f (x' - c • r) - c • t = w := by
  refine ⟨slack _ hV _ hP, ?_⟩
  rw [← ver, link, map_sub, map_smul, smul_add]; abel
theorem shift_generic (f : X →ₗ[R] Y) (c : R) (z r : X) (t : Y) :
    f (z + c • r) - c • (t + f r) = f z - c • t := by
  rw [map_add, map_smul, smul_add]; abel
theorem trial_public (A : X →ₗ[R] Y) (c : R) (y s1 : X) (s2 o : Y) :
    (A y + o) - c • s2 = A (y + c • s1) - c • (A s1 + s2) + o := by
  rw [map_add, map_smul, smul_add]; abel
end generic

/-! negacyclic ring -/
section nega
variable {n : ℕ} [NeZero n]
def sg (i j : ZMod n) : ℤ := if i.val ≤ j.val then 1 else -1
def nmul (c r : ZMod n → ℤ) (j : ZMod n) : ℤ := ∑ i, c i * (sg i j * r (j - i))

theorem nmul_bound (c r : ZMod n → ℤ) (τ B : ℤ) (hB : 0 ≤ B) (hc : ∑ i, |c i| ≤ τ) (hr : ∀ i, |r i| ≤ B)
    (j : ZMod n) : |nmul c r j| ≤ τ * B := by
  unfold nmul
  calc _ ≤ ∑ i, |c i * (sg i j * r (j - i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * B := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul, abs_mul]
        have : |sg i j| = 1 := by unfold sg; split_ifs <;> simp
        rw [this, one_mul]
        exact mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _)
    _ ≤ τ * B := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hc hB

variable {S : Type*} [CommRing S]
def ev (x : S) (a : ZMod n → ℤ) : S := ∑ i, (a i : S) * x ^ i.val

theorem pow_sg (x : S) (hx : x ^ n = -1) (i k : ZMod n) :
    (sg i (k + i) : S) * x ^ (k + i).val = x ^ i.val * x ^ k.val := by
  have hi := ZMod.val_lt i
  have hk := ZMod.val_lt k
  unfold sg
  by_cases h : k.val + i.val < n
  · rw [ZMod.val_add_of_lt h, if_pos (by omega), pow_add]; push_cast; ring
  · have h' : n ≤ k.val + i.val := by omega
    rw [ZMod.val_add_of_le h', if_neg (by omega)]
    have : x ^ i.val * x ^ k.val = x ^ n * x ^ (k.val + i.val - n) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [this, hx]; push_cast; ring

/-- evaluation at any x with x^n = -1 maps nmul to the product -/
theorem ev_nmul (x : S) (hx : x ^ n = -1) (c r : ZMod n → ℤ) : ev x (nmul c r) = ev x c * ev x r := by
  unfold ev nmul
  rw [Finset.sum_mul_sum]
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  apply Finset.sum_congr rfl; intro k _
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Int.cast_mul]
  have := pow_sg x hx i k
  linear_combination (c i : S) * (r k : S) * this

theorem ev_sub (x : S) (a b : ZMod n → ℤ) : ev x (fun i => a i - b i) = ev x a - ev x b := by
  unfold ev; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; push_cast; ring

/-- Extraction with the per-coordinate bounds: the vector (z - c r, c e - u) is short and solves the equation under t.
v is any integer lift of A z - c T (T = 2^13 t1 in ML-DSA), and u is the residual that UseHint leaves. -/
theorem extract_mldsa {k l : ℕ} (x : S) (hx : x ^ n = -1) (hq : (8380417 : S) = 0)
    (A : Fin k → Fin l → S) (t T : Fin k → S) (c : ZMod n → ℤ)
    (z r : Fin l → ZMod n → ℤ) (e v : Fin k → ZMod n → ℤ) (h : Fin k → ZMod n → Bool)
    (τ B E Z : ℤ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hc : ∑ i, |c i| ≤ τ)
    (hr : ∀ j i, |r j i| ≤ B) (he : ∀ j i, |e j i| ≤ E) (hz : ∀ j i, |z j i| ≤ Z)
    (link : ∀ a, T a + ev x (e a) = t a + ∑ j, A a j * ev x (r j))
    (hv : ∀ a, ev x (v a) = ∑ j, A a j * ev x (z j) - ev x c * T a) :
    let x1 : Fin l → ZMod n → ℤ := fun j i => z j i - nmul c (r j) i
    let x2 : Fin k → ZMod n → ℤ := fun a i => nmul c (e a) i - resid (h a i) (v a i)
    (∀ j i, |x1 j i| ≤ Z + τ * B) ∧
      (∀ a i, |x2 a i| ≤ (if h a i then 523777 else 261888) + τ * E) ∧
      ∀ a, ∑ j, A a j * ev x (x1 j) + ev x (x2 a) - ev x c * t a
        = 523776 * ev x (fun i => useHint (h a i) (v a i)) := by
  intro x1 x2
  have hu := fun a i => (resid_spec (h a i) (v a i)).1
  choose kk hk using fun a i => (resid_spec (h a i) (v a i)).2
  set u : Fin k → ZMod n → ℤ := fun a i => resid (h a i) (v a i) with hudef
  simp only [x1, x2]
  refine ⟨?_, ?_, ?_⟩
  · intro j i
    have h1 := nmul_bound c (r j) τ B hB hc (hr j) i
    have h2 := hz j i
    exact (abs_sub _ _).trans (by linarith)
  · intro a i
    have h1 := nmul_bound c (e a) τ E hE hc (he a) i
    have h2 := hu a i
    exact (abs_sub _ _).trans (by linarith)
  · intro a
    have h3 : ev x (v a) = 523776 * ev x (fun i => useHint (h a i) (v a i)) + ev x (u a) := by
      unfold ev
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have := congrArg (Int.cast : ℤ → S) (hk a i)
      push_cast at this
      rw [hq] at this
      linear_combination x ^ i.val * this
    have h4 : ∑ j, A a j * ev x (fun i => z j i - nmul c (r j) i)
        = ∑ j, A a j * ev x (z j) - ev x c * ∑ j, A a j * ev x (r j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [ev_sub, ev_nmul x hx]; ring
    rw [h4, ev_sub, ev_nmul x hx]
    linear_combination h3 - hv a + ev x c * link a
end nega

/-! the ring of ML-DSA, and set 87 -/
section instance87
open Polynomial
/-- R_q = Z_q[X] / (X^256 + 1) -/
abbrev Rq := AdjoinRoot (X ^ 256 + 1 : (ZMod 8380417)[X])
noncomputable def xq : Rq := AdjoinRoot.root _

theorem xq_pow : xq ^ 256 = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ 256 + 1 : (ZMod 8380417)[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

theorem q_zero : (8380417 : Rq) = 0 := by
  have : ((8380417 : ℕ) : ZMod 8380417) = 0 := ZMod.natCast_self _
  have h := congrArg (AdjoinRoot.of (X ^ 256 + 1 : (ZMod 8380417)[X])) this
  rw [map_natCast, map_zero] at h
  exact_mod_cast h

/-- Lemma 10 in R_q for set 87 and the standard verifier: every coefficient of the extracted vector is at most ζ - β. -/
theorem extract_87 (A : Fin 8 → Fin 7 → Rq) (t : Fin 8 → Rq) (c : ZMod 256 → ℤ)
    (z r : Fin 7 → ZMod 256 → ℤ) (t1 e v : Fin 8 → ZMod 256 → ℤ) (h : Fin 8 → ZMod 256 → Bool)
    (hc : ∑ i, |c i| ≤ 60) (hr : ∀ j i, -3456 ≤ r j i ∧ r j i ≤ 3455) (he : ∀ j i, -4094 ≤ e j i ∧ e j i ≤ 4093)
    (hz : ∀ j i, |z j i| < 524288 - 120)
    (rel : ∀ a, 8192 * ev xq (t1 a) + ev xq (e a) = t a + ∑ j, A a j * ev xq (r j))
    (hv : ∀ a, ev xq (v a) = ∑ j, A a j * ev xq (z j) - ev xq c * (8192 * ev xq (t1 a))) :
    let x1 : Fin 7 → ZMod 256 → ℤ := fun j i => z j i - nmul c (r j) i
    let x2 : Fin 8 → ZMod 256 → ℤ := fun a i => nmul c (e a) i - resid (h a i) (v a i)
    (∀ j i, |x1 j i| ≤ 731527) ∧ (∀ a i, |x2 a i| ≤ zeta 60 - 120) ∧
      ∀ a, ∑ j, A a j * ev xq (x1 j) + ev xq (x2 a) - ev xq c * t a
        = 523776 * ev xq (fun i => useHint (h a i) (v a i)) := by
  obtain ⟨a, b, d⟩ := extract_mldsa xq xq_pow q_zero A t (fun a => 8192 * ev xq (t1 a)) c z r e v h 60 3456 4094 524167
    (by norm_num) (by norm_num) hc (fun j i => by have := hr j i; rw [abs_le]; omega)
    (fun j i => by have := he j i; rw [abs_le]; omega) (fun j i => by have := hz j i; omega) rel hv
  refine ⟨fun j i => (a j i).trans (by norm_num), fun a i => (b a i).trans ?_, d⟩
  unfold zeta; split_ifs <;> norm_num

theorem ev_root_eq_zero {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ} [NeZero n] (a : ZMod n → ℤ)
    (h : ev (AdjoinRoot.root (X ^ n + 1 : K[X])) a = 0) (i : ZMod n) : (a i : K) = 0 := by
  have hn : n ≠ 0 := NeZero.ne n
  let p : K[X] := ∑ j : ZMod n, C (a j : K) * X ^ j.val
  have hp : AdjoinRoot.mk (X ^ n + 1 : K[X]) p = 0 := by
    rw [← h]; simp only [p, ev, map_sum, map_mul, map_pow, AdjoinRoot.mk_X, map_intCast]
  have hm : (X ^ n + 1 : K[X]).Monic := by simpa using monic_X_pow_add_C (1 : K) hn
  have hd : p.degree < (X ^ n + 1 : K[X]).degree := by
    have : (X ^ n + 1 : K[X]).degree = n := by simpa using degree_X_pow_add_C (Nat.pos_of_ne_zero hn) (1 : K)
    rw [this]
    refine (degree_lt_iff_coeff_zero p n).2 fun m hm => ?_
    simp only [p, finset_sum_coeff, coeff_C_mul_X_pow]
    exact Finset.sum_eq_zero fun j _ => if_neg (by have := ZMod.val_lt j; omega)
  rw [AdjoinRoot.mk_eq_zero] at hp
  have h0 : p = 0 := by_contra fun h0 => hm.not_dvd_of_degree_lt h0 hd hp
  have hc : p.coeff i.val = a i := by
    simp only [p, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg fun e => hj (ZMod.val_injective _ e).symm]
    · simp
  rw [← hc, h0, coeff_zero]

/-- A coefficient vector with value 0 in R_q is 0 modulo q, so the equations above hold coefficient by coefficient. -/
theorem ev_xq_eq_zero (a : ZMod 256 → ℤ) (h : ev xq a = 0) (i : ZMod 256) : (8380417 : ℤ) ∣ a i := by
  haveI : Fact (1 < 8380417) := ⟨by norm_num⟩
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (ev_root_eq_zero (K := ZMod 8380417) a h i)

theorem ev_single {S : Type*} [CommRing S] {n : ℕ} [NeZero n] (x : S) (j : ZMod n) (a : ℤ) :
    ev x (fun i => if i = j then a else 0) = a * x ^ j.val := by
  unfold ev
  rw [Finset.sum_eq_single j] <;> simp +contextual

/-- Every element of R_q has an integer lift. So the hypotheses of `extract_87` can be met for every A, c, z, r, t1, e in range:
`rel` defines t, and v is a lift. -/
theorem ev_xq_surj (s : Rq) : ∃ v : ZMod 256 → ℤ, ev xq v = s := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨fun i => if i = 0 then (a.cast : ℤ) else 0, ?_⟩
    rw [ev_single, ZMod.val_zero, pow_zero, mul_one, AdjoinRoot.mk_C,
      ← map_intCast (AdjoinRoot.of (X ^ 256 + 1 : (ZMod 8380417)[X])), ZMod.intCast_zmod_cast]
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hq
    refine ⟨fun i => u i + v i, ?_⟩
    rw [map_add, ← hu, ← hv]; unfold ev; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  | monomial n a h =>
    obtain ⟨u, hu⟩ := h
    refine ⟨nmul u (fun i => if i = 1 then 1 else 0), ?_⟩
    have h1 : (1 : ZMod 256).val = 1 := rfl
    rw [ev_nmul xq xq_pow, hu, ev_single, h1, pow_succ X n, ← mul_assoc (C a), map_mul _ (C a * X ^ n) X, AdjoinRoot.mk_X,
      Int.cast_one, one_mul, pow_one, xq]
end instance87

/-- capped verifier: cap + tau B + beta is ML-DSA's own z box, for every B -/
theorem cap_box (τ β B : ℤ) : cap τ β B + τ * B + β = zbox β := by unfold cap; ring
end RoundingExtraction
#print axioms RoundingExtraction.decomp
#print axioms RoundingExtraction.decomp_unique
#print axioms RoundingExtraction.hi_congr
#print axioms RoundingExtraction.hi_stable_small_add
#print axioms RoundingExtraction.hi_eq_diff_bound
#print axioms RoundingExtraction.useHint_residue_bound
#print axioms RoundingExtraction.useHint_residue_sharp
#print axioms RoundingExtraction.useHint_flag_ne
#print axioms RoundingExtraction.hint_correct
#print axioms RoundingExtraction.p2r
#print axioms RoundingExtraction.consts
#print axioms RoundingExtraction.single87
#print axioms RoundingExtraction.single65
#print axioms RoundingExtraction.multi87
#print axioms RoundingExtraction.multi65
#print axioms RoundingExtraction.point_public
#print axioms RoundingExtraction.extract_generic
#print axioms RoundingExtraction.shift_generic
#print axioms RoundingExtraction.trial_public
#print axioms RoundingExtraction.nmul_bound
#print axioms RoundingExtraction.ev_nmul
#print axioms RoundingExtraction.extract_mldsa
#print axioms RoundingExtraction.cap_box
#print axioms RoundingExtraction.hint_correct_lt
#print axioms RoundingExtraction.resid_spec
#print axioms RoundingExtraction.extract_87
#print axioms RoundingExtraction.ev_xq_eq_zero
#print axioms RoundingExtraction.ev_xq_surj
