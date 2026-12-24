import ExactSeeds.Proof.ValuesTools
/-! # In the middle run the leaks read no shift

The zone has exactly `p` distances. So turning the live distances of a cell by `e` modulo `p` is a permutation of the cell
that keeps all kinds, and it carries the leak under the shift `e` to the leak under no shift. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common
open scoped ENNReal

/-! ## The low part -/

/-- The live values of each cell, turned by `e` modulo `p`. Other values stay. -/
def turnW (e : ℤ) (w : Fq) : Fq :=
  let a := (distW w + e + 509) % 1021 - 509
  if kindW w = .live then point (top w) (if 0 ≤ a then a else a + 523776) else w

theorem turnW_live (e : ℤ) {w : Fq} (h : kindW w = .live) : top (turnW e w) = top w ∧ kindW (turnW e w) = .live ∧
    distW (turnW e w) = (distW w + e + 509) % 1021 - 509 := by
  have v : Valid (top w) (if 0 ≤ (distW w + e + 509) % 1021 - 509 then (distW w + e + 509) % 1021 - 509
      else (distW w + e + 509) % 1021 - 509 + 523776) := .inl (by split_ifs <;> omega)
  have d := distW_cases (turnW e w)
  rw [kindW_live]
  simp only [turnW, if_pos h, top_point v, kappa_point v, true_and] at d ⊢
  split_ifs at d ⊢ <;> omega
theorem turnW_other (e : ℤ) {w : Fq} (h : kindW w ≠ .live) : turnW e w = w := by
  simp only [turnW, if_neg h]
theorem top_turnW (e : ℤ) (w : Fq) : top (turnW e w) = top w := by
  by_cases h : kindW w = .live
  · exact (turnW_live e h).1
  · rw [turnW_other e h]
theorem kindW_turnW (e : ℤ) (w : Fq) : kindW (turnW e w) = kindW w := by
  by_cases h : kindW w = .live
  · rw [h, (turnW_live e h).2.1]
  · rw [turnW_other e h]
theorem turnW_back (e : ℤ) (w : Fq) : turnW (-e) (turnW e w) = w := by
  by_cases h : kindW w = .live
  · obtain ⟨a1, a2, a3⟩ := turnW_live e h
    obtain ⟨b1, b2, b3⟩ := turnW_live (-e) a2
    refine ext_top_kappa (b1.trans a1) ?_
    have d := distW_cases w
    have d' := distW_cases (turnW (-e) (turnW e w))
    rw [kindW_live] at h b2
    omega
  · rw [turnW_other e h, turnW_other _ h]
theorem cast_turn (a e b : ℤ) : (((a + e + b) % 1021 - b + 0 : ℤ) : Fp) = ((a + e : ℤ) : Fp) :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 1021).2 (by push_cast; omega)
/-- The leak of the turned value under no shift is the leak of the value under the shift. -/
theorem leakAt_turnW (e : ℤ) (w : Fq) :
    leakAt (kindW (turnW e w)) (distW (turnW e w)) 0 = leakAt (kindW w) (distW w) e := by
  rw [kindW_turnW]
  by_cases h : kindW w = .live
  · simp only [leakAt, if_pos h, (turnW_live e h).2.2, cast_turn]
  · simp only [leakAt, if_neg h]
/-- The turn at all places, by shifts that the high bits pick. -/
def turnsW (e : Tops → Vec 6 ℤ) (w : Vec 6 Fq) : Vec 6 Fq := fun k => turnW (e (tops w) k) (w k)
theorem tops_turnsW (e : Tops → Vec 6 ℤ) (w : Vec 6 Fq) : tops (turnsW e w) = tops w := funext fun _ => top_turnW _ _
theorem leakW_turnsW (e : Tops → Vec 6 ℤ) (w : Vec 6 Fq) : leakW (turnsW e w) 0 = leakW w (e (tops w)) :=
  funext fun _ => leakAt_turnW _ _
theorem turnsW_back (e : Tops → Vec 6 ℤ) (w : Vec 6 Fq) : turnsW (-e) (turnsW e w) = w := funext fun k => by
  rw [turnsW, tops_turnsW]; exact turnW_back _ _
/-- The turn is a permutation. -/
def turnsEquiv (e : Tops → Vec 6 ℤ) : Vec 6 Fq ≃ Vec 6 Fq where
  toFun := turnsW e
  invFun := turnsW (-e)
  left_inv := turnsW_back e
  right_inv w := by have := turnsW_back (-e) w; rwa [neg_neg] at this
/-- For a uniform `w`, the high bits with the leak have one distribution, whatever shifts the high bits pick. -/
theorem mean_leakW (e : Tops → Vec 6 ℤ) (g : Tops → Leak 6 → ℝ≥0∞) :
    mean (unif (Vec 6 Fq)) (fun w => g (tops w) (leakW w (e (tops w)))) =
      mean (unif (Vec 6 Fq)) fun w => g (tops w) (leakW w 0) := by
  rw [← mean_unif_equiv (turnsEquiv e) fun w => g (tops w) (leakW w 0)]
  refine mean_congr _ fun w _ => ?_
  have : turnsEquiv e w = turnsW e w := by simp only [turnsEquiv, Equiv.coe_fn_mk]
  rw [this, tops_turnsW, leakW_turnsW]

/-! ## The nonce -/

/-- The live values in the range of the nonce, turned by `e` modulo `p`. Other values stay. -/
def turnY (e y : ℤ) : ℤ :=
  let a := (distY y + e + 508) % 1021 - 508
  if (-524287 ≤ y ∧ y ≤ 524288) ∧ kindY y = .live then (if 0 < a then a - 524288 else a + 524288) else y

theorem turnY_live (e : ℤ) {y : ℤ} (r : -524287 ≤ y ∧ y ≤ 524288) (h : kindY y = .live) :
    (-524287 ≤ turnY e y ∧ turnY e y ≤ 524288) ∧ kindY (turnY e y) = .live ∧
      distY (turnY e y) = (distY y + e + 508) % 1021 - 508 := by
  have r' : -524287 ≤ turnY e y ∧ turnY e y ≤ 524288 := by
    simp only [turnY, if_pos (And.intro r h)]; split_ifs <;> omega
  have d := distY_cases (turnY e y)
  rw [kindY_live r'.1 r'.2]
  refine ⟨r', ?_⟩
  simp only [turnY, if_pos (And.intro r h)] at d ⊢
  split_ifs at d ⊢ <;> omega
theorem turnY_other (e : ℤ) {y : ℤ} (h : ¬ ((-524287 ≤ y ∧ y ≤ 524288) ∧ kindY y = .live)) : turnY e y = y := if_neg h
theorem range_turnY (e y : ℤ) : (-524287 ≤ turnY e y ∧ turnY e y ≤ 524288) ↔ -524287 ≤ y ∧ y ≤ 524288 := by
  by_cases h : (-524287 ≤ y ∧ y ≤ 524288) ∧ kindY y = .live
  · exact iff_of_true (turnY_live e h.1 h.2).1 h.1
  · rw [turnY_other e h]
theorem kindY_turnY (e y : ℤ) : kindY (turnY e y) = kindY y := by
  by_cases h : (-524287 ≤ y ∧ y ≤ 524288) ∧ kindY y = .live
  · rw [h.2, (turnY_live e h.1 h.2).2.1]
  · rw [turnY_other e h]
theorem turnY_back (e y : ℤ) : turnY (-e) (turnY e y) = y := by
  by_cases h : (-524287 ≤ y ∧ y ≤ 524288) ∧ kindY y = .live
  · obtain ⟨a1, a2, a3⟩ := turnY_live e h.1 h.2
    obtain ⟨b1, b2, b3⟩ := turnY_live (-e) a1 a2
    have d := distY_cases y
    have d' := distY_cases (turnY (-e) (turnY e y))
    have l := (kindY_live h.1.1 h.1.2).1 h.2
    rw [kindY_live b1.1 b1.2] at b2
    omega
  · rw [turnY_other e h, turnY_other _ h]
/-- In the range of the nonce, the leak of the turned value under no shift is the leak of the value under the shift. -/
theorem leakAt_turnY (e : ℤ) {y : ℤ} (r : -524287 ≤ y ∧ y ≤ 524288) :
    leakAt (kindY (turnY e y)) (distY (turnY e y)) 0 = leakAt (kindY y) (distY y) e := by
  rw [kindY_turnY]
  by_cases h : kindY y = .live
  · simp only [leakAt, if_pos h, (turnY_live e r h).2.2, cast_turn]
  · simp only [leakAt, if_neg h]
/-- The turn keeps the distribution of a nonce. -/
theorem nonce_turn {n : ℕ} (e : Vec n ℤ) : (nonce n).map (fun y i => turnY (e i) (y i)) = nonce n := by
  ext y
  rw [map_apply_of_unique _ _ (a := fun i => turnY (-e i) (y i))
    (funext fun i => by have := turnY_back (-e i) (y i); rwa [neg_neg] at this)
    fun x h => funext fun i => by rw [← congrFun h i, turnY_back]]
  simp only [nonce_apply, range_turnY]
/-- The leak of a uniform nonce has one distribution, whatever the shift. -/
theorem mean_leakY {n : ℕ} (e : Vec n ℤ) (g : Leak n → ℝ≥0∞) :
    mean (nonce n) (fun y => g (leakY y e)) = mean (nonce n) fun y => g (leakY y 0) := by
  conv_rhs => rw [← nonce_turn e, mean_map]
  exact mean_congr _ fun y hy => congrArg g (funext fun i => (leakAt_turnY (e i) (nonce_range hy i)).symm)
theorem leakY_law {n : ℕ} (e : Vec n ℤ) : (nonce n).map (leakY · e) = (nonce n).map (leakY · 0) :=
  ext_mean fun g => by rw [mean_map, mean_map]; exact mean_leakY e g

/-! ## Both sides -/

theorem mean_middleDraw (g : Vec 5 ℤ × Vec 6 Fq → ℝ≥0∞) :
    mean middleDraw g = mean (nonce 5) fun y => mean (unif (Vec 6 Fq)) fun w => g (y, w) := by
  simp only [middleDraw, mean_bind', mean_pure']
/-- In the middle run the high bits with all leaks have one distribution, as a statement on means. -/
theorem mean_leaks (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) (g : Tops → Leak 6 → Leak 5 → ℝ≥0∞) :
    mean middleDraw (fun x => g (tops x.2) (leakW x.2 (eW (tops x.2))) (leakY x.1 (eY (tops x.2)))) =
      mean middleDraw fun x => g (tops x.2) (leakW x.2 0) (leakY x.1 0) := by
  rw [mean_middleDraw, mean_middleDraw, mean_comm]
  rw [mean_congr _ fun w _ => mean_leakY (eY (tops w)) (g (tops w) (leakW w (eW (tops w)))), mean_comm]
  exact mean_congr _ fun y _ => mean_leakW eW fun a l => g a l (leakY y 0)

theorem middleLeaks : MiddleLeaks := fun eW eY =>
  ext_mean fun g => by rw [mean_map', mean_map']; exact mean_leaks eW eY fun a l l' => g (a, l, l')
end ExactSeeds.Proof
