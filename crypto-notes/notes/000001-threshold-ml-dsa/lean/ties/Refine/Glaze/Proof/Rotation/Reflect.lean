import Refine.Glaze.Statement.Parts.Rotation
import Refine.Glaze.Proof.Fixed
/-! # One reflection in fixed point is near the exact one -/
noncomputable section
namespace Refine.Glaze.Rotation
open Finset RealInnerProductSpace

theorem sq_eq_sum (x : List ℤ) : sq x = ∑ i ∈ range x.length, x[i]! ^ 2 := by
  induction x with
  | nil => simp [sq]
  | cons a x ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [sq, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_comm]
    simp
theorem sq_nonneg' (x : List ℤ) : 0 ≤ sq x := by rw [sq_eq_sum]; positivity
theorem entry_le (x : List ℤ) (i : ℕ) : x[i]! ^ 2 ≤ sq x := by
  by_cases h : i < x.length
  · rw [sq_eq_sum]
    exact single_le_sum (f := fun i => x[i]! ^ 2) (fun _ _ => by positivity) (mem_range.2 h)
  · rw [getElem!_neg x i h]; simpa using sq_nonneg' x
/-- The squared length of the first 257 values. -/
def sq257 (z : ℕ → ℤ) : ℤ := ∑ i ∈ range 257, z i ^ 2
theorem inner_vec (a b : ℕ → ℤ) : ⟪vec a, vec b⟫ = ((∑ i ∈ range 257, a i * b i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, ← Fin.sum_univ_eq_sum_range (fun i => a i * b i)]
  push_cast
  exact sum_congr rfl fun i _ => by simp [vec, mul_comm]
theorem norm_vec (z : ℕ → ℤ) : ‖vec z‖ ^ 2 = sq257 z := by
  rw [← real_inner_self_eq_norm_sq, inner_vec, sq257]
  simp only [pow_two]
theorem sq257_nonneg (z : ℕ → ℤ) : 0 ≤ sq257 z := sum_nonneg fun _ _ => by positivity
/-- The vector v at the places from t on. -/
def pad (t : ℕ) (v : List ℤ) : ℕ → ℤ := fun i => if t ≤ i then v[i - t]! else 0
theorem sum_pad (v : List ℤ) (t : ℕ) (z : ℕ → ℤ) (hv : t + v.length = 257) :
    ∑ i ∈ range 257, pad t v i * z i = ∑ i ∈ range v.length, v[i]! * z (t + i) := by
  rw [← hv, sum_range_add, sum_eq_zero fun i hi => by simp [pad, not_le.2 (mem_range.1 hi)], zero_add]
  exact sum_congr rfl fun i _ => by simp [pad]
theorem sq257_pad (v : List ℤ) (t : ℕ) (hv : t + v.length = 257) : sq257 (pad t v) = sq v := by
  have := sum_pad v t (pad t v) hv
  simp only [sq257, pow_two, sq_eq_sum] at this ⊢
  rw [this]
  exact sum_congr rfl fun i _ => by simp [pad]
theorem norm_pad (v : List ℤ) (t : ℕ) (hv : t + v.length = 257) : ‖vec (pad t v)‖ = √(sq v) := by
  rw [← sq257_pad v t hv, ← norm_vec, Real.sqrt_sq (norm_nonneg _)]
/-- Each partial sum of the inner product is short. -/
theorem dot_le (v : List ℤ) (t n : ℕ) (z : ℕ → ℤ) (hv : t + v.length = 257) (hn : n ≤ v.length) :
    (∑ i ∈ range n, v[i]! * z (t + i)) ^ 2 ≤ sq v * sq257 z := by
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => by positivity) (sq_nonneg' v))
  · rw [sq_eq_sum]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hn) fun _ _ _ => by positivity
  · rw [sq257, ← hv, sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) ?_
    exact sum_le_sum_of_subset_of_nonneg (f := fun i => z (t + i) ^ 2) (range_subset_range.2 hn) fun _ _ _ => by positivity
theorem tdiv_le (N q : ℤ) : |N.tdiv q| * |q| ≤ |N| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_tdiv]
  exact_mod_cast Nat.div_mul_le_self _ _
theorem tdiv_near (N q : ℤ) (h : q ≠ 0) : |N - q * N.tdiv q| < |q| := by
  rw [← Int.tmod_def, ← Int.natCast_natAbs, ← Int.natCast_natAbs, Int.natAbs_tmod]
  exact_mod_cast Nat.mod_lt _ (Int.natAbs_pos.2 h)
/-- The coefficient, and its product with an entry. -/
theorem coefficient_le (s : ℕ) (v : List ℤ) (t : ℕ) (z : ℕ → ℤ) (hv : t + v.length = 257) :
    let a := (2 * (∑ i ∈ range v.length, v[i]! * z (t + i)) * 2 ^ s).tdiv (sq v)
    a ^ 2 ≤ 4 * 4 ^ s * sq257 z ∧ ∀ i : ℕ, (a * v[i]!) ^ 2 ≤ 4 * 4 ^ s * sq257 z := by
  intro a
  have hD := dot_le v t v.length z hv le_rfl
  have hZ := sq257_nonneg z
  have hq := sq_nonneg' v
  have ha : |a| * |sq v| ≤ _ := tdiv_le _ _
  have h0 : sq v = 0 → a = 0 := fun e => by simp only [a, e, Int.tdiv_zero]
  clear_value a
  generalize ∑ i ∈ range v.length, v[i]! * z (t + i) = D at hD ha
  rcases hq.eq_or_lt with e | hq
  · rw [h0 e.symm]
    exact ⟨by positivity, fun i => by simp only [zero_mul]; positivity⟩
  have h1 : (a * sq v) ^ 2 ≤ (2 * D * 2 ^ s) ^ 2 := sq_le_sq.2 (by rwa [abs_mul])
  have h4 : ((2 : ℤ) ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have p4 : (0 : ℤ) < 4 ^ s := by positivity
  have h2 : a ^ 2 * sq v ≤ 4 * 4 ^ s * sq257 z := by
    refine le_of_mul_le_mul_right ?_ hq
    calc a ^ 2 * sq v * sq v = (a * sq v) ^ 2 := by ring
      _ ≤ (2 * D * 2 ^ s) ^ 2 := h1
      _ = 4 * 4 ^ s * D ^ 2 := by rw [mul_pow, h4]; ring
      _ ≤ 4 * 4 ^ s * (sq v * sq257 z) := by gcongr
      _ = _ := by ring
  refine ⟨le_trans (le_mul_of_one_le_right (by positivity) hq) h2, fun i => le_trans ?_ h2⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (entry_le v i) (by positivity)

theorem norm_sq_le (x : Space) (c : ℝ) (h : ∀ i, x i ^ 2 ≤ c) : ‖x‖ ^ 2 ≤ 257 * c := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa using sum_le_card_nsmul univ (fun i => x i ^ 2) c fun i _ => h i
theorem norm_half (x : Space) (h : ∀ i, |x i| ≤ 1 / 2) : ‖x‖ ≤ 9 := by
  have := norm_sq_le x ((1 / 2) ^ 2) fun i => by rw [← sq_abs]; gcongr; exact h i
  nlinarith [norm_nonneg x]
theorem near_real (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : |(x : ℝ) / 2 ^ s - roundedUp x s| ≤ 1 / 2 := by
  have h : |(2 : ℝ) ^ s * roundedUp x s - x| ≤ 2 ^ (s - 1) := by exact_mod_cast roundedUp_near x s hs
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have e : (2 : ℝ) ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  rw [show (x : ℝ) / 2 ^ s - roundedUp x s = -(2 ^ s * roundedUp x s - x) / 2 ^ s by field_simp; ring, abs_div, abs_neg,
    abs_of_pos p, div_le_iff₀ p]
  linarith
theorem mirror_apply (t : ℕ) (v : List ℤ) (x : Space) :
    mirror t v x = x - (2 * (⟪vec (pad t v), x⟫ / ‖vec (pad t v)‖ ^ 2)) • vec (pad t v) := by
  show (ℝ ∙ vec (pad t v))ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, mul_smul, two_smul, two_smul]
  simp
theorem norm_from (x : Space) (t : ℕ) (h : ∀ i, |x i| ≤ if t ≤ i.val then 1 / 2 else 0) : ‖x‖ ≤ √(257 - t : ℕ) / 2 := by
  have a : ‖x‖ ^ 2 ≤ ∑ i ∈ range 257, if t ≤ i then (1 / 4 : ℝ) else 0 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun i => if t ≤ i then (1 / 4 : ℝ) else 0)]
    refine sum_le_sum fun i _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    rw [sq_abs] at this
    split_ifs at this ⊢ <;> linarith
  rw [← sum_filter, sum_const, show (range 257).filter (t ≤ ·) = Ico t 257 by ext i; simp [and_comm], Nat.card_Ico, nsmul_eq_mul] at a
  have b := Real.sq_sqrt (show (0 : ℝ) ≤ (257 - t : ℕ) by positivity)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [div_pow, b]; linarith
theorem reflect_close (s : ℕ) (hs : 1 ≤ s) (v : List ℤ) (t : ℕ) (z : ℕ → ℤ) (hv : t + v.length = 257) :
    ‖vec (reflect s v t z) - mirror t v (vec z)‖ ≤ √(sq v) / 2 ^ s + √(257 - t : ℕ) / 2 := by
  rw [mirror_apply, inner_vec, sum_pad v t z hv, norm_vec, sq257_pad v t hv]
  set D := ∑ i ∈ range v.length, v[i]! * z (t + i) with hD
  set a := (2 * D * 2 ^ s).tdiv (sq v) with ha
  have p : (0 : ℝ) < 2 ^ s := by positivity
  let ρ : Space := WithLp.toLp 2 fun i => if t ≤ i.val then ((a * v[i.val - t]! : ℤ) : ℝ) / 2 ^ s - roundedUp (a * v[i.val - t]!) s else 0
  have e : vec (reflect s v t z) - (vec z - (2 * ((D : ℝ) / sq v)) • vec (pad t v)) =
      (2 * ((D : ℝ) / sq v) - a / 2 ^ s) • vec (pad t v) + ρ := by
    ext i
    simp only [vec, reflect, pad, ρ, ← hD, ← ha, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split <;> push_cast <;> ring
  have c : |2 * ((D : ℝ) / sq v) - a / 2 ^ s| ≤ 1 / 2 ^ s := by
    rcases (sq_nonneg' v).eq_or_lt with q0 | q0
    · rw [ha, ← q0]; simp
    have q1 : (0 : ℝ) < sq v := by exact_mod_cast q0
    have h : |2 * (D : ℝ) * 2 ^ s - sq v * a| < sq v := by
      have := tdiv_near (2 * D * 2 ^ s) (sq v) q0.ne'
      rw [abs_of_pos q0, ← ha] at this
      exact_mod_cast this
    rw [show 2 * ((D : ℝ) / sq v) - a / 2 ^ s = (2 * D * 2 ^ s - sq v * a) / sq v / 2 ^ s by field_simp, abs_div, abs_div,
      abs_of_pos p, abs_of_pos q1]
    gcongr
    exact (div_le_one q1).2 h.le
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_from ρ t fun i => ?_))
  · rw [norm_smul, norm_pad v t hv, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg _)).trans_eq (one_div_mul_eq_div _ _)
  · simp only [ρ]
    split
    · exact near_real _ s hs
    · simp
theorem reflect_near (s : ℕ) (hs : 1 ≤ s) (v : List ℤ) (t : ℕ) (z : ℕ → ℤ) (hv : t + v.length = 257) :
    ‖vec (reflect s v t z) - mirror t v (vec z)‖ ≤ √(sq v) / 2 ^ s + 9 := by
  have : √(257 - t : ℕ) ≤ (18 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast (by omega : 257 - t ≤ 18 ^ 2)⟩
  linarith [reflect_close s hs v t z hv]
theorem fold_close (s : ℕ) (hs : 1 ≤ s) (vs : List (List ℤ)) (ε : ℝ) (z : ℕ → ℤ) (L : List ℕ)
    (h : ∀ t ∈ L, t + (vs[t]!).length = 257 ∧ √(sq vs[t]!) / 2 ^ s ≤ ε) :
    ‖vec (L.foldr (fun t => reflect s vs[t]! t) z) - (L.map fun t => mirror t vs[t]!).prod (vec z)‖ ≤
      (L.map fun t => ε + √(257 - t : ℕ) / 2).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := h t (by simp)
    have := ih fun u hu => h u (by simp [hu])
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.sum_cons, LinearIsometryEquiv.coe_mul, Function.comp]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mirror t vs[t]! (vec (L.foldr (fun t => reflect s vs[t]! t) z))) _).trans ?_
    rw [← map_sub (mirror t vs[t]!), LinearIsometryEquiv.norm_map]
    have := reflect_close s hs vs[t]! t (L.foldr (fun t => reflect s vs[t]! t) z) ht.1
    linarith [ht.2]
theorem roots_le (n : ℕ) : ∑ m ∈ range n, √((m + 1 : ℕ) : ℝ) ≤ (4 * n + 3) * √n / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have b := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have c : (4 * n + 3) * √(n : ℝ) ≤ (4 * n + 1) * √((n + 1 : ℕ) : ℝ) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, mul_pow, a, b]; push_cast; nlinarith
    rw [sum_range_succ]
    generalize √((n + 1 : ℕ) : ℝ) = u at *
    generalize ∑ m ∈ range n, √((m + 1 : ℕ) : ℝ) = a at *
    push_cast
    linarith
/-- A run of reflections. -/
theorem fold_near (s : ℕ) (hs : 1 ≤ s) (vs : List (List ℤ)) (ε : ℝ) (z : ℕ → ℤ) (L : List ℕ)
    (h : ∀ t ∈ L, t + (vs[t]!).length = 257 ∧ √(sq vs[t]!) / 2 ^ s + 9 ≤ ε) :
    ‖vec (L.foldr (fun t => reflect s vs[t]! t) z) - (L.map fun t => mirror t vs[t]!).prod (vec z)‖ ≤ L.length * ε := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := h t (by simp)
    have := ih fun u hu => h u (by simp [hu])
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.length_cons, LinearIsometryEquiv.coe_mul, Function.comp]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mirror t vs[t]! (vec (L.foldr (fun t => reflect s vs[t]! t) z))) _).trans ?_
    rw [← map_sub (mirror t vs[t]!), LinearIsometryEquiv.norm_map]
    have := (reflect_near s hs vs[t]! t (L.foldr (fun t => reflect s vs[t]! t) z) ht.1).trans ht.2
    push_cast
    linarith
theorem fold_le (s : ℕ) (hs : 1 ≤ s) (vs : List (List ℤ)) (ε : ℝ) (z : ℕ → ℤ) (L : List ℕ)
    (h : ∀ t ∈ L, t + (vs[t]!).length = 257 ∧ √(sq vs[t]!) / 2 ^ s + 9 ≤ ε) :
    ‖vec (L.foldr (fun t => reflect s vs[t]! t) z)‖ ≤ ‖vec z‖ + L.length * ε := by
  have := fold_near s hs vs ε z L h
  have n := norm_sub_norm_le (vec (L.foldr (fun t => reflect s vs[t]! t) z)) ((L.map fun t => mirror t vs[t]!).prod (vec z))
  rw [LinearIsometryEquiv.norm_map] at n
  linarith

end Refine.Glaze.Rotation
