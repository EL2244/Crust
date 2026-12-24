import Refine.Glaze.Proof.Rotation.Reflect
/-! # Reflections in fixed point are near the exact ones -/
noncomputable section
namespace Refine.Glaze.Rotation
open Finset RealInnerProductSpace

theorem sign_of {r : Rot} (h : ranges.rotation r) {i : ℕ} (hi : i < 257) : r.signs[i]! = 1 ∨ r.signs[i]! = -1 := by
  have hl : i < r.signs.length := by rw [h.2.2.1]; exact hi
  rw [getElem!_pos r.signs i hl]
  exact h.2.2.2.1 _ (List.getElem_mem hl)
theorem flip_vec {r : Rot} (h : ranges.rotation r) (z : ℕ → ℤ) : flip r.signs (vec z) = vec fun i => z i * -r.signs[i]! := by
  ext i
  rw [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  rcases sign_of h i.isLt with e | e <;> simp only [vec, e] <;> simp
theorem sqrt_le {x : ℤ} {c : ℝ} (hc : 0 ≤ c) (h : (x : ℝ) ≤ c ^ 2) : √x ≤ c := Real.sqrt_le_iff.2 ⟨hc, h⟩
theorem fine_step {r : Rot} (h : ranges.rotation r) {t : ℕ} (ht : t < 257) :
    t + (r.vectors[t]!).length = 257 ∧ √(sq r.vectors[t]!) / 2 ^ 40 + 9 ≤ (10 : ℝ) := by
  obtain ⟨h1, -, h2⟩ := h.2.2.2.2.2 t ht
  refine ⟨by omega, ?_⟩
  have : √(sq r.vectors[t]!) ≤ (2 : ℝ) ^ 37 := sqrt_le (by positivity) (by exact_mod_cast h2.le)
  have : √(sq r.vectors[t]!) / 2 ^ 40 ≤ (1 : ℝ) := (div_le_one (by positivity)).2 (this.trans (by norm_num))
  linarith
theorem norm_list (y : List ℤ) (hy : y.length = 257) : ‖vec (y[·]!)‖ ^ 2 = sq y := by
  rw [norm_vec, sq_eq_sum, hy]; rfl
theorem sq257_le {z : ℕ → ℤ} {c : ℝ} {n : ℤ} (h : ‖vec z‖ ≤ c) (hc : c ^ 2 ≤ n) : sq257 z ≤ n := by
  have : (sq257 z : ℝ) ≤ n := by
    rw [← norm_vec]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hc
  exact_mod_cast this

/-- The state of apply after the reflections from 256 down to t. -/
def applied (r : Rot) (y : List ℤ) (t : ℕ) : ℕ → ℤ :=
  (List.range' t (257 - t)).foldr (fun t => reflect 40 r.vectors[t]! t) fun i => y[i]! * -r.signs[i]!
theorem applied_le (r y) (h : ranges.rotation r) (hy : y.length = 257) (hn : sq y ≤ 2 ^ 168) (t : ℕ) (ht : t ≤ 257) :
    sq257 (applied r y t) ≤ 2 ^ 169 := by
  have a := fold_le 40 (by norm_num) r.vectors 10 (fun i => y[i]! * -r.signs[i]!) (List.range' t (257 - t))
    fun u hu => fine_step h (by have := List.mem_range'_1.1 hu; omega)
  rw [← flip_vec h, LinearIsometryEquiv.norm_map, List.length_range'] at a
  have b : ‖vec (y[·]!)‖ ≤ (2 : ℝ) ^ 84 := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_list y hy]; exact_mod_cast hn
  have c : ((257 - t : ℕ) : ℝ) ≤ 257 := by exact_mod_cast Nat.sub_le _ _
  exact sq257_le (c := 2 ^ 84 + 2570) (a.trans (by linarith)) (by norm_num)
theorem apply_near (r y) (h : ranges.rotation r) (_hy : y.length = 257) :
    ‖vec ((apply r y)[·]!) - exact r.vectors r.signs (vec (y[·]!))‖ ≤ 1410 := by
  have a := fold_close 40 (by norm_num) r.vectors (1 / 8) (fun i => y[i]! * -r.signs[i]!) (List.range 257) fun u hu => by
    have := sqrt_le (c := 2 ^ 37) (by positivity) (by exact_mod_cast (h.2.2.2.2.2 u (List.mem_range.1 hu)).2.2.le)
    exact ⟨(fine_step h (List.mem_range.1 hu)).1, (div_le_iff₀ (by positivity)).2 (this.trans (by norm_num))⟩
  have b : ((List.range 257).map fun t => (1 / 8 : ℝ) + √(257 - t : ℕ) / 2).sum ≤ 1410 := by
    have c := roots_le 257
    have d : √((257 : ℕ) : ℝ) ≤ 16.032 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [← sum_range_reflect, sum_congr rfl fun m hm => by
      rw [show 257 - 1 - m + 1 = 257 - m by have := mem_range.1 hm; omega]] at c
    rw [show ∀ f : ℕ → ℝ, ((List.range 257).map f).sum = ∑ i ∈ range 257, f i from fun _ => rfl, sum_add_distrib,
      ← sum_div (range 257) (fun t => √((257 - t : ℕ) : ℝ)) 2, sum_const, card_range]
    generalize ∑ m ∈ range 257, √((257 - m : ℕ) : ℝ) = a at *
    generalize √((257 : ℕ) : ℝ) = u at *
    norm_num at c ⊢
    linarith
  have e : vec ((apply r y)[·]!) =
      vec ((List.range 257).foldr (fun t => reflect 40 r.vectors[t]! t) fun i => y[i]! * -r.signs[i]!) := by
    ext i
    simp only [vec, apply]
    rw [getElem!_pos _ i.val (by simp)]
    simp
  rw [e, exact, LinearIsometryEquiv.coe_mul, Function.comp, flip_vec h]
  exact a.trans b

/-- The state of column j after the reflections from j down to t. -/
def columnAt (r : Rot) (j t : ℕ) : ℕ → ℤ :=
  (List.range' t (j + 1 - t)).foldr (fun t => reflect 20 (coarse r)[t]! t) fun i => if i = j then -r.signs[j]! * 2 ^ 40 else 0
theorem coarse_get {r : Rot} (h : ranges.rotation r) {t : ℕ} (ht : t < 257) :
    (coarse r)[t]! = (r.vectors[t]!).map (roundedUp · 3) := by
  have hl : t < r.vectors.length := by rw [h.1]; exact ht
  rw [getElem!_pos r.vectors t hl, getElem!_pos _ t (by simpa [coarse] using hl)]
  simp [coarse]
theorem map_get (v : List ℤ) (i : ℕ) : (v.map (roundedUp · 3))[i]! = roundedUp v[i]! 3 := by
  by_cases hi : i < v.length
  · rw [getElem!_pos v i hi, getElem!_pos _ i (by simpa using hi), List.getElem_map]
  · rw [getElem!_neg v i hi, getElem!_neg _ i (by simpa using hi)]; rfl
theorem coarse_norm {r : Rot} (h : ranges.rotation r) {t : ℕ} (ht : t < 257) :
    t + ((coarse r)[t]!).length = 257 ∧ √(sq (coarse r)[t]!) ≤ (2 : ℝ) ^ 34 + 9 := by
  obtain ⟨h1, -, h2⟩ := h.2.2.2.2.2 t ht
  rw [coarse_get h ht]
  generalize r.vectors[t]! = v at h1 h2
  have l1 : t + v.length = 257 := by omega
  have l2 : t + (v.map (roundedUp · 3)).length = 257 := by simpa using l1
  refine ⟨l2, ?_⟩
  have a : ‖vec (pad t v)‖ ≤ (2 : ℝ) ^ 37 := by
    rw [norm_pad v t l1]; exact sqrt_le (by positivity) (by exact_mod_cast h2.le)
  have b := norm_half (((1 : ℝ) / 2 ^ 3) • vec (pad t v) - vec (pad t (v.map (roundedUp · 3)))) fun i => by
    simp only [vec, pad, map_get, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_div_mul_eq_div]
    split
    · exact near_real _ 3 (by norm_num)
    · simp
  have c := norm_sub_norm_le (vec (pad t (v.map (roundedUp · 3)))) (((1 : ℝ) / 2 ^ 3) • vec (pad t v))
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by positivity), norm_pad _ t l2] at c
  linarith
theorem coarse_le (r) (h : ranges.rotation r) (t : ℕ) (ht : t < 257) :
    ((coarse r)[t]!).length = 257 - t ∧ sq (coarse r)[t]! ≤ 2 ^ 69 := by
  obtain ⟨a, b⟩ := coarse_norm h ht
  refine ⟨by omega, ?_⟩
  have : (sq (coarse r)[t]! : ℝ) ≤ 2 ^ 69 := (Real.sqrt_le_iff.1 b).2.trans (by norm_num)
  exact_mod_cast this
theorem coarse_step {r : Rot} (h : ranges.rotation r) {t : ℕ} (ht : t < 257) :
    t + ((coarse r)[t]!).length = 257 ∧ √(sq (coarse r)[t]!) / 2 ^ 20 + 9 ≤ (16394 : ℝ) := by
  obtain ⟨a, b⟩ := coarse_norm h ht
  refine ⟨a, ?_⟩
  have : √(sq (coarse r)[t]!) / 2 ^ 20 ≤ (16385 : ℝ) := (div_le_iff₀ (by positivity)).2 (b.trans (by norm_num))
  linarith
theorem start_eq {r : Rot} (h : ranges.rotation r) (j : Fin 257) :
    vec (fun i => if i = j.val then -r.signs[j.val]! * 2 ^ 40 else 0) =
      ((2 : ℝ) ^ 40) • flip r.signs (EuclideanSpace.single j 1) := by
  have : (EuclideanSpace.single j 1 : Space) = vec fun i => if i = j.val then 1 else 0 := by
    ext i; simp [vec, Fin.ext_iff]
  rw [this, flip_vec h]
  ext i
  simp only [vec, PiLp.smul_apply, smul_eq_mul]
  split
  · rename_i e; rw [e]; push_cast; ring
  · simp
theorem columnAt_norm {r : Rot} (h : ranges.rotation r) (j t : ℕ) (hj : j < 257) :
    ‖vec (columnAt r j t)‖ ≤ 2 ^ 40 + 4213258 := by
  have a := fold_le 20 (by norm_num) (coarse r) 16394 (fun i => if i = j then -r.signs[j]! * 2 ^ 40 else 0)
    (List.range' t (j + 1 - t)) fun u hu => coarse_step h (by have := List.mem_range'_1.1 hu; omega)
  rw [start_eq h ⟨j, hj⟩, norm_smul, LinearIsometryEquiv.norm_map, List.length_range'] at a
  have c : ((j + 1 - t : ℕ) : ℝ) ≤ 257 := by exact_mod_cast (by omega : j + 1 - t ≤ 257)
  refine a.trans ?_
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 ^ 40 by positivity)]
  linarith
theorem columnAt_le (r) (h : ranges.rotation r) (j t : ℕ) (hj : j < 257) : sq257 (columnAt r j t) ≤ 2 ^ 81 :=
  sq257_le (columnAt_norm h j t hj) (by norm_num)
theorem column_eq (r : Rot) (j : ℕ) : column r j = columnAt r j 0 := by simp [column, columnAt, List.range_eq_range']
theorem column_le (r) (h : ranges.rotation r) (i j : ℕ) (hi : i < 257) (hj : j < 257) : |column r j i| ≤ 2 ^ 40 + 2 ^ 23 := by
  have a := (PiLp.norm_apply_le (vec (columnAt r j 0)) ⟨i, hi⟩).trans (columnAt_norm h j 0 hj)
  rw [← column_eq] at a
  have : |(column r j i : ℝ)| ≤ 2 ^ 40 + 2 ^ 23 := le_trans a (by norm_num)
  exact_mod_cast this

/-- Reflections on later coordinates keep a multiple of the unit vector at j. -/
theorem later_fix (vs : List (List ℤ)) (j : ℕ) (c : ℤ) (L : List ℕ) (h : ∀ t ∈ L, j < t) :
    (L.map fun t => mirror t vs[t]!).prod (vec fun i => if i = j then c else 0) = vec fun i => if i = j then c else 0 := by
  induction L with
  | nil => simp
  | cons t L ih =>
    have ht := h t (by simp)
    simp only [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp]
    rw [ih fun u hu => h u (by simp [hu]), mirror_apply, inner_vec, sum_eq_zero fun i _ => ?_]
    · simp
    · by_cases e : i = j
      · simp [pad, e, not_le.2 ht]
      · simp [e]
theorem column_near {r : Rot} (h : ranges.rotation r) (j : Fin 257) :
    ‖vec (column r j) - ((2 : ℝ) ^ 40) • exact (coarse r) r.signs (EuclideanSpace.single j 1)‖ ≤ 4213258 := by
  have hj := j.isLt
  have a := fold_near 20 (by norm_num) (coarse r) 16394 (fun i => if i = j.val then -r.signs[j.val]! * 2 ^ 40 else 0)
    (List.range (j + 1)) fun u hu => coarse_step h (by have := List.mem_range.1 hu; omega)
  have e : List.range 257 = List.range (j + 1) ++ List.range' (j + 1) (256 - j) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append_1 (s := 0) (m := j + 1) (n := 256 - j)
    rw [zero_add] at this
    rw [this]; congr 1; omega
  rw [exact, LinearIsometryEquiv.coe_mul, Function.comp, ← map_smul, ← start_eq h, e, List.map_append, List.prod_append,
    LinearIsometryEquiv.coe_mul, Function.comp, later_fix _ _ _ _ fun t ht => by have := List.mem_range'_1.1 ht; omega]
  have c : ((List.range (j.val + 1)).length : ℝ) ≤ 257 := by rw [List.length_range]; exact_mod_cast (by omega : j.val + 1 ≤ 257)
  exact a.trans (by linarith)
theorem range_map_get (f : ℕ → ℤ) {n k : ℕ} (h : k < n) : ((List.range n).map f)[k]! = f k := by
  rw [getElem!_pos _ _ (by simpa using h), List.getElem_map, List.getElem_range]
theorem matrix_near (H r) (h : ranges.rotation r) (i j : Fin 257) : |((matrix H r)[257 * i.val + j.val]! : ℝ) -
    2 ^ 14 * exact (coarse r) r.signs (EuclideanSpace.single j 1) i| ≤ 107 / 100 := by
  have hi := i.isLt
  have hj := j.isLt
  have a := (PiLp.norm_apply_le _ i).trans (column_near h j)
  rw [matrix, range_map_get _ (by omega),
    show (257 * i.val + j.val) % 257 = j.val by omega, show (257 * i.val + j.val) / 257 = i.val by omega]
  simp only [vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs] at a
  have hu := Nat.mod_lt (Rust.number (Mldsa.read (stream H "glaze/rotation-round" [r.tag]) (4 * (257 * i.val + j.val)) 4))
    (show 0 < 2 ^ 26 by positivity)
  generalize Rust.number _ % 2 ^ 26 = u at hu
  generalize column r j i = c at a
  generalize exact (coarse r) r.signs (EuclideanSpace.single j 1) i = x at a
  have b1 : ((2 ^ 26 * ((c + u) / 2 ^ 26) : ℤ) : ℝ) ≤ ((c + 2 ^ 26 : ℤ) : ℝ) := by exact_mod_cast (by omega)
  have b2 : ((c - 2 ^ 26 : ℤ) : ℝ) ≤ ((2 ^ 26 * ((c + u) / 2 ^ 26) : ℤ) : ℝ) := by exact_mod_cast (by omega)
  generalize (c + u) / 2 ^ 26 = m at b1 b2
  push_cast at b1 b2
  rw [abs_le] at a ⊢
  constructor <;> linarith [a.1, a.2]
theorem stretches : Stretches := by
  intro H r s h e ends
  refine ⟨fun a => ?_, ends⟩
  set Q := exact (coarse r) r.signs
  have q : ∀ t, Q (vec a) t = ∑ j : Fin 257, a j * Q (EuclideanSpace.single j 1) t := fun t => by
    have : vec a = ∑ j : Fin 257, (a j : ℝ) • (EuclideanSpace.single j 1 : Space) := by
      ext i; simp [vec, Pi.single_apply]
    rw [this, map_sum]
    simp
  have n : ‖vec a‖ ^ 2 = ∑ j : Fin 257, (a j : ℝ) ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have d := norm_sq_le (vec (Argument.rotate s a) - ((2 : ℝ) ^ 14) • Q (vec a)) (257 * (107 / 100) ^ 2 * ‖vec a‖ ^ 2) fun t => by
    have : (vec (Argument.rotate s a) - ((2 : ℝ) ^ 14) • Q (vec a)) t = ∑ j : Fin 257,
        (((matrix H r)[257 * t.val + j.val]! : ℝ) - 2 ^ 14 * Q (EuclideanSpace.single j 1) t) * a j := by
      rw [PiLp.sub_apply, PiLp.smul_apply, q, smul_eq_mul, mul_sum]
      simp only [vec, Argument.rotate, e]
      rw [← Fin.sum_univ_eq_sum_range (fun i => (matrix H r).getD (257 * t.val + i) 0 * a i)]
      push_cast
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
      show _ = ((((matrix H r)[257 * t.val + j.val]?.getD 0 : ℤ) : ℝ) - _) * _
      ring
    rw [this, n]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => by positivity))
    refine (sum_le_card_nsmul univ _ ((107 / 100 : ℝ) ^ 2) fun j _ => ?_).trans ?_
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (matrix_near H r h t j) 2
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have d' : ‖vec (Argument.rotate s a) - ((2 : ℝ) ^ 14) • Q (vec a)‖ ≤ 275 * ‖vec a‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (d.trans ?_)
    nlinarith [sq_nonneg ‖vec a‖]
  have t := norm_sub_norm_le (vec (Argument.rotate s a)) (((2 : ℝ) ^ 14) • Q (vec a))
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity)] at t
  have f : ‖vec (Argument.rotate s a)‖ ^ 2 ≤ (16659 * ‖vec a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  rw [mul_pow, norm_vec, norm_vec] at f
  have p : (0 : ℝ) ≤ sq257 a := by exact_mod_cast sq257_nonneg a
  have g : (10 : ℝ) ^ 4 * sq257 (Argument.rotate s a) ≤ 102 ^ 2 * 2 ^ 28 * sq257 a := by nlinarith
  exact_mod_cast g

end Refine.Glaze.Rotation
