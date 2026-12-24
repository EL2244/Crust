import MirroredPick.Statement.Tests
import PooledBatch.Proof.Field
import Common.Tools.Mean
import Common.Tools.GaussVec
import Common.Ladder.Proof.Convolve
/-! # What the tests of a step show -/
noncomputable section
namespace MirroredPick
open Classical Finset Function Common
open scoped ENNReal

/-- The tests in terms of uniform values and one constant. -/
def ideal (k : ℕ) (C : ZMod P) : PMF (List (ZMod P)) := do
  let u ← unif (Fin k → ZMod P)
  let s ← unif (ZMod P)
  pure (List.ofFn u ++ [(∏ j, u j) * s ^ 2 * C])

theorem exists_split {k : ℕ} {y : List (ZMod P)} (h : y.length = k + 1) :
    ∃ (a : Fin k → ZMod P) (b : ZMod P), y = List.ofFn a ++ [b] := by
  have hy : y ≠ [] := by rintro rfl; simp at h
  have hl : y.dropLast.length = k := by simp [h]
  subst hl
  exact ⟨y.dropLast.get, y.getLast hy, by rw [List.ofFn_get, List.dropLast_append_getLast]⟩

theorem split_inj {k : ℕ} {a a' : Fin k → ZMod P} {b b' : ZMod P} :
    List.ofFn a ++ [b] = List.ofFn a' ++ [b'] ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨List.ofFn_injective h1, by simpa using h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem products_eq {k : ℕ} (G : Fin k → ZMod P) (hG : ∀ j, G j ≠ 0) (f : ZMod P) (η : ℤˣ) :
    products (List.ofFn G ++ [f]) η = ideal k ((2 + (η : ℤ)) * f / ∏ j, G j) := by
  have aux (m : ℕ) (hm : m = k) (c : ZMod P) :
      (do let t ← unif (Fin m → ZMod P)
          let s ← unif (ZMod P)
          pure (List.zipWith (· * ·) (List.ofFn t ++ [(∏ j, t j) * s ^ 2 * c]) (List.ofFn G ++ [f])) :
        PMF (List (ZMod P))) = ideal k (c * f / ∏ j, G j) := by
    subst hm
    refine ext_mean fun g => ?_
    simp only [ideal, mean_bind', mean_pure']
    rw [← mean_unif_equiv (Equiv.piCongrRight fun j => Equiv.mulRight₀ (G j) (hG j)) fun u =>
      mean (unif (ZMod P)) fun s => g (List.ofFn u ++ [(∏ j, u j) * s ^ 2 * (c * f / ∏ j, G j)])]
    refine mean_congr _ fun t _ => mean_congr _ fun s _ => congrArg g ?_
    have hp : ∏ j, G j ≠ 0 := prod_ne_zero_iff.2 fun j _ => hG j
    rw [List.zipWith_append (by simp)]
    congr 1
    · refine List.ext_getElem (by simp) fun i h1 h2 => by simp
    · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, Equiv.piCongrRight_apply, Pi.map_apply,
        Equiv.mulRight₀_apply, prod_mul_distrib]
      congr 1
      field_simp
  exact aux _ (by simp) _

theorem ideal_split {k : ℕ} (C : ZMod P) (a : Fin k → ZMod P) (b : ZMod P) :
    ideal k C (List.ofFn a ++ [b]) =
      (P : ℝ≥0∞)⁻¹ ^ k * mean (unif (ZMod P)) fun s => ind ((∏ j, a j) * s ^ 2 * C = b) := by
  rw [← mean_ind_eq]
  simp only [ideal, mean_bind', mean_pure', split_inj, ind_and]
  have (u : Fin k → ZMod P) : (mean (unif (ZMod P)) fun s => ind (u = a) * ind ((∏ j, u j) * s ^ 2 * C = b)) =
      ind (u = a) * mean (unif (ZMod P)) fun s => ind ((∏ j, a j) * s ^ 2 * C = b) := by
    rw [mean_mul]
    by_cases h : u = a
    · rw [h]
    · simp [ind_neg h]
  simp only [this]
  rw [mean_mul_const, mean_ind_eq, unif_apply, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

theorem ideal_length {k : ℕ} (C : ZMod P) {y : List (ZMod P)} (h : y.length ≠ k + 1) : ideal k C y = 0 := by
  rw [← mean_ind_eq]
  simp only [ideal, mean_bind', mean_pure']
  refine le_antisymm (mean_le _ fun u _ => mean_le _ fun s _ => (ind_neg ?_).le) bot_le
  rintro rfl
  simp at h

theorem unif_P (a : ZMod P) : unif (ZMod P) a = (P : ℝ≥0∞)⁻¹ := by rw [unif_apply, ZMod.card]

theorem ideal_zero {k : ℕ} {C C' : ZMod P} (hC : C ≠ 0) (hC' : C' ≠ 0) {y : List (ZMod P)} (h : 0 ∈ y) :
    ideal k C y = ideal k C' y := by
  by_cases hl : y.length = k + 1
  swap
  · rw [ideal_length C hl, ideal_length C' hl]
  obtain ⟨a, b, rfl⟩ := exists_split hl
  rw [ideal_split, ideal_split]
  refine congrArg _ (mean_congr _ fun s _ => ind_congr ?_)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
    rw [prod_eq_zero (mem_univ j) hj]; simp
  · obtain rfl : 0 = b := by simpa using h
    simp [hC, hC']

theorem char_ne_two : ringChar (ZMod P) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; decide

theorem roots {c : ZMod P} (hc : c ≠ 0) :
    mean (unif (ZMod P)) (fun s => ind (s ^ 2 = c)) = if IsSquare c then 2 * (P : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨k, h, e⟩ : ∃ k : ℕ, (k : ℤ) = quadraticChar (ZMod P) c + 1 ∧ ∑ s : ZMod P, ind (s ^ 2 = c) = k :=
    ⟨_, quadraticChar_card_sqrts char_ne_two c, by
      rw [Set.toFinset_ofPred, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun s _ => by by_cases h : s ^ 2 = c <;> simp [ind, h]⟩
  rw [mean_unif, e, ZMod.card, div_eq_mul_inv]
  split_ifs with hs
  · rw [(quadraticChar_one_iff_isSquare hc).2 hs] at h
    obtain rfl : k = 2 := by omega
    rfl
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs] at h
    obtain rfl : k = 0 := by omega
    rw [Nat.cast_zero, zero_mul]

/-- The character of a product of nonzero values counts the non-squares. -/
theorem char_prod : ∀ {y : List (ZMod P)}, 0 ∉ y → quadraticChar (ZMod P) y.prod = (-1) ^ y.countP (¬ IsSquare ·)
  | [], _ => by simp
  | a :: y, h => by
    have ha : a ≠ 0 := fun e => h (by simp [e])
    rw [List.prod_cons, map_mul, char_prod fun e => h (by simp [e]), List.countP_cons]
    by_cases hs : IsSquare a
    · simp [(quadraticChar_one_iff_isSquare ha).2 hs, hs]
    · simp [quadraticChar_neg_one_iff_not_isSquare.2 hs, hs, pow_succ]

theorem ideal_live {k : ℕ} {C : ZMod P} (hC : C ≠ 0) {y : List (ZMod P)} (h : 0 ∉ y) (hl : y.length = k + 1) :
    ideal k C y = if quadraticChar (ZMod P) (y.prod * C) = 1 then 2 * (P : ℝ≥0∞)⁻¹ ^ (k + 1) else 0 := by
  obtain ⟨a, b, rfl⟩ := exists_split hl
  have ha : ∏ j, a j ≠ 0 := prod_ne_zero_iff.2 fun j _ e => h (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, e⟩))
  have hb : b ≠ 0 := fun e => h (by simp [e])
  have hc : b / ((∏ j, a j) * C) ≠ 0 := div_ne_zero hb (mul_ne_zero ha hC)
  have e1 (s : ZMod P) : (∏ j, a j) * s ^ 2 * C = b ↔ s ^ 2 = b / ((∏ j, a j) * C) := by
    rw [eq_div_iff (mul_ne_zero ha hC)]
    constructor <;> intro e <;> linear_combination e
  have e2 : (List.ofFn a ++ [b]).prod * C = b / ((∏ j, a j) * C) * ((∏ j, a j) * C) ^ 2 := by
    rw [List.prod_append, List.prod_ofFn, List.prod_singleton]; field_simp
  rw [ideal_split]
  simp only [e1]
  rw [roots hc, e2, map_mul, quadraticChar_sq_one' (mul_ne_zero ha hC), mul_one]
  simp only [quadraticChar_one_iff_isSquare hc]
  split_ifs
  · ring
  · simp

theorem ideal_chance {k : ℕ} {C : ZMod P} (hC : C ≠ 0) :
    (ideal k C).toOuterMeasure {y | 0 ∈ y} = 1 - (1 - (P : ℝ≥0∞)⁻¹) ^ (k + 1) := by
  have one : mean (unif (ZMod P)) (fun s => ind (s ≠ 0)) = 1 - (P : ℝ≥0∞)⁻¹ := by
    have h := mean_ind_add_not (unif (ZMod P)) (· = 0)
    rw [mean_ind_eq, unif_P, add_comm] at h
    exact ENNReal.eq_sub_of_add_eq (by simp [NeZero.ne]) h
  have live : mean (ideal k C) (fun y => ind (0 ∉ y)) = (1 - (P : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    simp only [ideal, mean_bind', mean_pure']
    have (u : Fin k → ZMod P) (s : ZMod P) : ind (0 ∉ List.ofFn u ++ [(∏ j, u j) * s ^ 2 * C]) =
        (∏ j, ind (u j ≠ 0)) * ind (s ≠ 0) := by
      by_cases hu : ∀ j, u j ≠ 0
      · have hp : ∏ j, u j ≠ 0 := prod_ne_zero_iff.2 fun j _ => hu j
        rw [prod_eq_one fun j _ => ind_pos (hu j), one_mul]
        refine ind_congr ?_
        simp [List.mem_ofFn, hu, hp, hC, eq_comm (a := (0 : ZMod P))]
      · obtain ⟨j, hj⟩ := not_forall.1 hu
        rw [prod_eq_zero (f := fun j => ind (u j ≠ 0)) (mem_univ j) (ind_neg hj), zero_mul]
        exact ind_neg (not_not.2 (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, not_not.1 hj⟩)))
    simp only [this, mean_mul, one]
    rw [mean_mul_const, ← Ladder.each_unif, Gauss.mean_each_prod (fun _ => unif (ZMod P)) fun _ s => ind (s ≠ 0)]
    simp only [one, prod_const, card_univ, Fintype.card_fin, pow_succ]
  have h := mean_ind_add_not (ideal k C) (0 ∈ ·)
  rw [live, mean_ind] at h
  exact ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) h

/-- The tests on nonzero forms, with the constant that holds their class. -/
theorem products_ideal (hp : Place) {F : List (ZMod P)} {k : ℕ} (hl : F.length = k + 1) (h0 : 0 ∉ F) (η : ℤˣ) :
    ∃ C ≠ 0, products F η = ideal k C ∧
      quadraticChar (ZMod P) C = (-1) ^ (F.countP (¬ IsSquare ·) + if η = 1 then 1 else 0) := by
  have hc := char_prod h0
  obtain ⟨G, f, rfl⟩ := exists_split hl
  have hG (j) : G j ≠ 0 := fun e => h0 (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, e⟩))
  have hf : f ≠ 0 := fun e => h0 (by simp [e])
  have hP : ∏ j, G j ≠ 0 := prod_ne_zero_iff.2 fun j _ => hG j
  have hη : quadraticChar (ZMod P) (2 + (η : ℤ)) = (-1) ^ if η = 1 then 1 else 0 := by
    rcases Int.units_eq_one_or η with rfl | rfl
    · rw [if_pos rfl, pow_one, quadraticChar_neg_one_iff_not_isSquare]
      convert hp.2.1 using 2; push_cast; norm_num
    · rw [if_neg (by decide), pow_zero]
      convert map_one (quadraticChar (ZMod P)) using 2; push_cast; norm_num
  have h2 : (2 + (η : ℤ) : ZMod P) ≠ 0 := fun e => by
    rw [e, MulChar.map_zero] at hη
    exact pow_ne_zero _ (by norm_num) hη.symm
  refine ⟨_, div_ne_zero (mul_ne_zero h2 hf) hP, products_eq G hG f η, ?_⟩
  have e : (2 + (η : ℤ)) * (List.ofFn G ++ [f]).prod = (2 + (η : ℤ)) * f / (∏ j, G j) * (∏ j, G j) ^ 2 := by
    rw [List.prod_append, List.prod_ofFn, List.prod_singleton]; field_simp
  have := congrArg (quadraticChar (ZMod P)) e
  rw [map_mul, map_mul, quadraticChar_sq_one' hP, mul_one, hc, hη] at this
  rw [← this, pow_add, mul_comm]

theorem topZero_iff {m v ρ : ℕ} (hv : v < 2 ^ (m + 1)) (hρ : ρ < 2 ^ (m + 1)) :
    v / 2 ^ m ≤ 1 ∧ ρ / 2 ^ m ≤ 1 ∧
      (TopZero (m + 1) v ρ ↔ (v / 2 ^ m + ρ / 2 ^ m + if v % 2 ^ m < ρ % 2 ^ m then 1 else 0) % 2 = 0) := by
  unfold TopZero
  rw [Nat.add_sub_cancel, pow_succ] at *
  have H0 : 0 < 2 ^ m := by positivity
  have c : (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) := by push_cast; rfl
  rw [c]
  generalize 2 ^ m = H at *
  have a1 : v / H < 2 := by rw [Nat.div_lt_iff_lt_mul H0]; omega
  have a2 : ρ / H < 2 := by rw [Nat.div_lt_iff_lt_mul H0]; omega
  have e1 := Nat.div_add_mod v H
  have e2 := Nat.div_add_mod ρ H
  have b1 := Nat.mod_lt v H0
  have b2 := Nat.mod_lt ρ H0
  have md : ((v : ℤ) - ρ) % (H * 2) = if ρ ≤ v then (v : ℤ) - ρ else v - ρ + H * 2 := by
    split_ifs
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [md]
  clear md c
  refine ⟨by omega, by omega, ?_⟩
  generalize v / H = a, ρ / H = a', v % H = b, ρ % H = b' at *
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals
    obtain rfl | rfl : a' = 0 ∨ a' = 1 := by omega
    all_goals
      by_cases le : ρ ≤ v <;> by_cases lt : b < b' <;> simp [le, lt] <;> omega

theorem parity {c₁ c₂ c₃ g a a' : ℕ} {lt : Prop} [Decidable lt] (σ σ' : ℤˣ) (cnt : g = c₃ + c₂) (odd : Odd c₃ ↔ lt)
    (ha : a' ≤ 1) : Even (c₁ + (c₂ + if (if a' = 1 then σ' else -σ') = 1 then 1 else 0)) ↔
      (Even (g + a + c₁ + if σ * σ' = -1 then 1 else 0) ↔ ((a + a' + if lt then 1 else 0) % 2 = 0 ↔ σ = 1)) := by
  have u1 : (-1 : ℤˣ) ≠ 1 := by decide
  have u2 : (1 : ℤˣ) ≠ -1 := by decide
  rw [Nat.odd_iff] at odd
  rw [Nat.even_iff, Nat.even_iff]
  obtain rfl | rfl : a' = 0 ∨ a' = 1 := by omega
  all_goals
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
      by_cases h : lt <;> simp [h, u1, u2] at odd ⊢ <;> omega

theorem groups_pos {n : ℕ} (h : 11 ≤ n) : ∃ k, (groups n).length = k + 1 := by
  unfold groups fit
  rw [if_neg (by omega)]
  exact ⟨_, rfl⟩

theorem tests_ideal (h : Forms) (hp : Place) {n k v ρ : ℕ} (n0 : 11 ≤ n) (n1 : n ≤ 27) (hk : (groups n).length = k + 1)
    (hv : v < 2 ^ n) (hρ : ρ < 2 ^ n) (σ' : ℤˣ) :
    ∃ C ≠ 0, tests n v ρ σ' = ideal k C ∧ ∀ σ y, 0 ∉ y →
      (quadraticChar (ZMod P) (y.prod * C) = 1 ↔ (Says n v y (σ * σ') ↔ Above n v ρ σ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨len, -, hb⟩ := h _ n0 n1 (v % 2 ^ m) (Nat.mod_lt _ (by positivity))
  obtain ⟨nz, odd⟩ := hb (ρ % 2 ^ m) (Nat.mod_lt _ (by positivity))
  obtain ⟨C, hC, e, ch⟩ := products_ideal hp (k := k)
    (F := (forms (m + 1) (v % 2 ^ m)).map fun F => (F (ρ % 2 ^ m) : ZMod P)) (by rw [List.length_map, len, hk])
    (fun e => by obtain ⟨F, hF, e⟩ := List.mem_map.1 e; exact nz F hF e) (if ρ / 2 ^ m = 1 then σ' else -σ')
  refine ⟨C, hC, e, fun σ y hy => ?_⟩
  rw [map_mul, char_prod hy, ch, ← pow_add, neg_one_pow_eq_one_iff_even (by norm_num)]
  have cnt (l : List (ℕ → ℤ)) : l.length = l.countP (fun F => IsSquare (F (ρ % 2 ^ m) : ZMod P)) +
      (l.map fun F => (F (ρ % 2 ^ m) : ZMod P)).countP (¬ IsSquare ·) := by
    induction l with
    | nil => rfl
    | cons F l ih =>
      rw [List.map_cons, List.countP_cons, List.countP_cons, List.length_cons, ih]
      by_cases s : IsSquare (F (ρ % 2 ^ m) : ZMod P)
      · rw [if_pos (decide_eq_true s), if_neg (by rw [decide_eq_true_eq]; exact not_not.2 s)]; ring
      · rw [if_neg (by rw [decide_eq_true_eq]; exact s), if_pos (decide_eq_true s)]; ring
  obtain ⟨-, a2, top⟩ := topZero_iff hv hρ
  refine (parity (a := v / 2 ^ m) σ σ' (len.symm.trans (cnt _)) odd a2).trans ?_
  exact iff_congr Iff.rfl (iff_congr top.symm Iff.rfl)

theorem tests_of (h : Forms) (hp : Place) : Tests := fun n n0 n1 v hv ρ hρ σ σ' => by
  obtain ⟨k, hk⟩ := groups_pos n0
  obtain ⟨C, hC, e, par⟩ := tests_ideal h hp n0 n1 hk hv hρ σ'
  simp only [hk, e]
  refine ⟨ideal_chance hC, fun ρ₂ hρ₂ σ₂ y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨C', hC', e', -⟩ := tests_ideal h hp n0 n1 hk hv hρ₂ σ₂
    rw [e', ideal_zero hC hC' hy]
  · by_cases hl : y.length = k + 1
    · simp only [ideal_live hC hy hl, par σ y hy, hl, true_and]
    · rw [ideal_length C hl, if_neg fun c => hl c.1]

theorem tests_same (ht : Tests) {n v ρ ρ₂ : ℕ} (n0 : 11 ≤ n) (n1 : n ≤ 27) (hv : v < 2 ^ n) (hρ : ρ < 2 ^ n) (hρ₂ : ρ₂ < 2 ^ n)
    {σ σ' σ₂ σ₂' : ℤˣ} (hs : σ * σ' = σ₂ * σ₂') (ha : Above n v ρ σ ↔ Above n v ρ₂ σ₂) :
    tests n v ρ σ' = tests n v ρ₂ σ₂' := by
  ext y
  by_cases hy : 0 ∈ y
  · exact (ht n n0 n1 v hv ρ hρ σ σ').2.1 ρ₂ hρ₂ σ₂' y hy
  · rw [(ht n n0 n1 v hv ρ hρ σ σ').2.2 y hy, (ht n n0 n1 v hv ρ₂ hρ₂ σ₂ σ₂').2.2 y hy, hs]
    simp only [ha]

theorem shown_of (h : Forms) (hp : Place) : Shown := fun n n0 n1 w w' v ρ ρ₂ σ σ₂ hr => by
  have ht := tests_of h hp
  refine ⟨fun ha => ext_mean fun g => ?_, ext_mean fun g => ?_⟩
  · simp only [shown, mean_bind', mean_pure']
    have front (i : Fin w) : tests n (v (.inl i)) (ρ (.inl i)) σ = tests n (v (.inl i)) (ρ₂ (.inl i)) σ₂ :=
      tests_same ht n0 n1 (hr _).1 (hr _).2.1 (hr _).2.2 (by rw [Int.units_mul_self, Int.units_mul_self]) (ha _)
    simp only [front]
    refine mean_congr _ fun y _ => ?_
    rw [← mean_unif_equiv (Equiv.mulLeft (σ₂ * σ)) fun σ' => mean (unif (ZMod P)) fun r =>
      mean (each w' fun i => tests n (v (.inr i)) (ρ₂ (.inr i)) σ') fun y' => g (y, σ₂ * σ', (σ₂ : ℤ) - r, y')]
    refine mean_congr _ fun σ' _ => ?_
    have e : σ * σ' = σ₂ * (σ₂ * σ * σ') := by rw [← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]
    have back (i : Fin w') : tests n (v (.inr i)) (ρ (.inr i)) σ' = tests n (v (.inr i)) (ρ₂ (.inr i)) (σ₂ * σ * σ') :=
      tests_same ht n0 n1 (hr _).1 (hr _).2.1 (hr _).2.2 e (ha _)
    simp only [back, Equiv.coe_mulLeft, e]
    have hide (c : ZMod P) (G : ZMod P → ℝ≥0∞) : (mean (unif (ZMod P)) fun r => G (c - r)) = mean (unif (ZMod P)) G :=
      mean_unif_equiv (Equiv.subLeft c) G
    exact (hide _ fun r => mean _ fun y' => g (y, _, r, y')).trans (hide _ fun r => mean _ fun y' => g (y, _, r, y')).symm
  · simp only [shown, mean_map, mean_bind', mean_pure', mean_const]
    exact mean_unif_equiv (Equiv.mulLeft σ) g

end MirroredPick
