import Refine.GraupelKeygen.Statement.Meaning
import Refine.GraupelKeygen.Proof.Program.Lines
/-! # Signs, squares, products and trits on true values -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Mean
open Classical _root_.Moulin Finset Refine.MoulinUnaided Layout
open _root_.MoulinUnaided.Box (root unity cubeRoot)

/-- True products and true openings, before any test. -/
structure Opened (τ V : ℕ → Fp) : Prop where
  one : τ one = 1
  products : ∀ a b, (a / 16384, b / 16384) ∈ pairs → a % 16384 = b % 16384 → τ (prod a b) = τ a * τ b
  openings : ∀ i f, (Layout.shown.map cell ++ forms V order)[i]? = some f → V i = f τ
theorem _root_.Refine.GraupelKeygen.Program.Truly.opened {τ V} (h : Truly τ V) : Opened τ V := ⟨h.one, h.products, h.openings⟩
def IsBit (x : Fp) : Prop := x = 0 ∨ x = 1
def IsTrit (x : Fp) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem two_ne : (2 : Fp) ≠ 0 := by decide +kernel
theorem half_two : (2 : Fp)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne
theorem root_mul (a : Fp) : root (a * a) * root (a * a) = a * a := by
  have ex : ∃ s : Fp, 2 * s.val < Moulin.P ∧ s * s = a * a := by
    by_cases lt : 2 * a.val < Moulin.P
    · exact ⟨a, lt, rfl⟩
    · have a0 : a ≠ 0 := fun z => lt (by rw [z, ZMod.val_zero]; decide)
      refine ⟨-a, ?_, neg_mul_neg a a⟩
      have : NeZero a := ⟨a0⟩
      rw [ZMod.val_neg_of_ne_zero]
      have := a.val_lt
      simp only [Moulin.P] at *
      omega
  exact (epsilon_spec ex).2
theorem sign_cases {a : Fp} (h : a * a ≠ 0) : (root (a * a))⁻¹ * a = 1 ∨ (root (a * a))⁻¹ * a = -1 := by
  have e := root_mul a
  have r : root (a * a) ≠ 0 := fun z => h (by rw [← e, z, mul_zero])
  refine mul_self_eq_one_iff.1 ?_
  rw [mul_mul_mul_comm, ← mul_inv, e, inv_mul_cancel₀ h]
theorem unity_sum : unity ^ 2 + unity + 1 = 0 := by decide +kernel
theorem unity_gap : unity - unity ^ 2 ≠ 0 := by decide +kernel
theorem cubeRoot_cube {a : Fp} (h : a ≠ 0) : cubeRoot (a ^ 3) ^ 3 = a ^ 3 := by
  have e : a ^ (Moulin.P - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
  rw [cubeRoot, ← pow_mul, ← pow_mul, show 3 * (3661460056747 * 3) = (Moulin.P - 1) * 2 + 3 by decide, pow_add, pow_mul, e, one_pow,
    one_mul]
theorem trit_cases {z : Fp} (h : z ^ 3 = 1) : IsTrit ((unity - unity ^ 2)⁻¹ * (z - z ^ 2)) := by
  have s := unity_sum
  have f : (z - 1) * ((z - unity) * (z - unity ^ 2)) = 0 := by
    linear_combination h + (z - 1) * (unity - 1 - z) * s
  rcases mul_eq_zero.1 f with e | e
  · exact .inr (.inl (by rw [sub_eq_zero.1 e]; simp))
  rcases mul_eq_zero.1 e with e | e
  · exact .inr (.inr (by rw [sub_eq_zero.1 e]; exact inv_mul_cancel₀ unity_gap))
  · refine .inl ?_
    rw [sub_eq_zero.1 e, show unity ^ 2 - (unity ^ 2) ^ 2 = -(unity - unity ^ 2) by linear_combination (-(unity ^ 2 - unity)) * s,
      mul_neg, inv_mul_cancel₀ unity_gap]
theorem abs_le_of {x : Fp} {j : ℤ} (e : x = j) : |x.valMinAbs| ≤ |j| := by
  have := ZMod.natAbs_min_of_le_div_two Moulin.P x.valMinAbs j (by rw [ZMod.coe_valMinAbs, e]) (ZMod.natAbs_valMinAbs_le x)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this
theorem IsTrit.int {x : Fp} (h : IsTrit x) : ∃ j : ℤ, |j| ≤ 1 ∧ x = j := by
  rcases h with e | e | e
  exacts [⟨-1, by decide, by simp [e]⟩, ⟨0, by decide, by simp [e]⟩, ⟨1, by decide, by simp [e]⟩]

variable {τ V : ℕ → Fp} (h : Opened τ V) {l : Line} {i a b : ℕ}
include h
theorem Opened.meets (m : Meets a b) : τ (prod a b) = τ a * τ b := by
  obtain ⟨j, hj, j1, -, e⟩ := m
  refine h.products a b ?_ j1.1
  have : pairs.idxOf (a / 16384, b / 16384) = j := by unfold prod at e; omega
  exact List.idxOf_lt_length_iff.1 (by rw [this, pairs_len]; exact hj)
theorem Opened.told (hl : l ∈ order) (hi : i < l.len) : told V l i = value V l i τ - (l.mask i).elim 0 cell τ := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem hl
  have s := start_eq (ls := pre) (l := l) ⟨post, by rw [e]; simp⟩
  refine h.openings _ (value V l i - (l.mask i).elim 0 cell) ?_
  have f : forms V order = forms V pre ++ (((List.range l.len).map fun i => value V l i - (l.mask i).elim 0 cell) ++ forms V post) := by
    rw [e]; simp [forms]
  rw [s, f, Nat.add_assoc, List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [forms_length]; omega), forms_length, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hi)]
  simp [hi]
theorem Opened.bare (hl : l ∈ order) (hi : i < l.len) (e : l.mask i = none) : Program.told V l i = value V l i τ := by
  rw [h.told hl hi, e]; simp
theorem Opened.masked (hl : l ∈ order) (hi : i < l.len) (e : l.mask i = some a) : Program.told V l i = value V l i τ - τ a := by
  rw [h.told hl hi, e]; rfl
theorem Opened.sq (s : Source a) : sq V a = τ a * τ a := by
  rw [← h.meets (meets_source s).1]
  refine h.openings _ (cell (prod a a)) ?_
  have := source_shown s
  rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 this).1), List.getElem?_map, this]; rfl
omit h in
theorem blind_fits : ∀ l ∈ order, l.Squares = true → l.blind + l.len ≤ 347409 := by decide +kernel
omit h in
theorem mask_of_squares (s : l.Squares = true) (i) : l.mask i = some (free (l.blind + i)) := by
  cases l <;> first | rfl | cases s
theorem Opened.square (hl : l ∈ order) (s : l.Squares = true) (hi : i < l.len) : square V l i τ = value V l i τ ^ 2 := by
  have := blind_fits l hl s
  have m := h.meets (meets_free (n := l.blind + i) (by omega))
  simp only [Program.square, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, cell, h.one, m, h.masked hl hi (mask_of_squares s i)]
  ring
omit h in
theorem both_bits {x y : Val} (e : Program.square V l i τ = (x τ + y τ) ^ 2) (hx : IsBit (x τ)) (hy : IsBit (y τ)) :
    both V l i x y τ = x τ * y τ := by
  have := half_two
  simp only [both, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e]
  rcases hx with a | a <;> rcases hy with b | b <;> rw [a, b]
  · ring
  · ring
  · ring
  · linear_combination this
theorem Opened.times {t : ℕ} (hl : l ∈ order) (hi : 2 * i + 1 < l.len) (ht : t < 343680) (m0 : l.mask (2 * i) = some (twin t 0))
    (m1 : l.mask (2 * i + 1) = some (twin t 1)) : times V l t i τ = value V l (2 * i) τ * value V l (2 * i + 1) τ := by
  simp only [Program.times, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit, cell, h.one, h.meets (meets_twin ht),
    h.masked hl (by omega) m0, h.masked hl hi m1]
  ring
theorem Opened.cube (hi : i < 5632) : Program.told V .cubes i = τ (twin (153728 + i) 1) ^ 3 := by
  rw [h.bare (by decide) hi rfl]
  simp only [value, Program.cube, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, h.meets (meets_twin (t := 153728 + i) (by omega)),
    h.masked (l := .trits) (by decide) hi rfl, h.meets (meets_trit (t := 153728 + i) (by omega) (by omega))]
  ring
theorem Opened.trit (hi : i < 5632) (ne : Program.told V .cubes i ≠ 0) : IsTrit (trit V i τ) := by
  have c := h.cube hi
  have a0 : τ (twin (153728 + i) 1) ≠ 0 := fun z => ne (by rw [c, z]; simp)
  have := trit_cases (z := (cubeRoot (Program.told V .cubes i))⁻¹ * τ (twin (153728 + i) 1)) (by
    rw [mul_pow, inv_pow, c, cubeRoot_cube a0, inv_mul_cancel₀ (pow_ne_zero 3 a0)])
  simp only [Program.trit, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cell, h.meets (meets_trit (t := 153728 + i) (by omega) (by omega))]
  convert this using 3
  ring

variable (S : Squares V)
include S
theorem Opened.sign (s : Source a) : (root (Program.sq V a))⁻¹ * τ a = 1 ∨ (root (Program.sq V a))⁻¹ * τ a = -1 := by
  have := (S a s).2
  rw [h.sq s] at this ⊢
  exact sign_cases this
theorem Opened.bit (s : Source a) : IsBit (bit V a τ) := by
  have t := half_two
  simp only [Program.bit, Pi.smul_apply, Pi.add_apply, smul_eq_mul, unit, cell, h.one]
  rcases h.sign S s with e | e <;> rw [e]
  · exact .inr (by linear_combination t)
  · exact .inl (by ring)
theorem Opened.half {f n k : ℕ} (hk : f + n + k < 163464) : IsTrit (half V f n k τ) := by
  simp only [Program.half, Pi.sub_apply, Pi.add_apply, unit, cell, h.one]
  rcases h.bit S (.inr ⟨f + k, by omega, rfl⟩) with a | a <;> rcases h.bit S (.inr ⟨f + n + k, hk, rfl⟩) with b | b <;> rw [a, b] <;>
    simp [IsTrit]
theorem Opened.sk {k : ℕ} (hk : k < 61440) : ∀ s ≤ 3, IsTrit (sk V s k τ)
  | 0, _ => h.half S (by omega)
  | s + 1, hs => by
    have ih := Opened.sk hk s (by omega)
    have mem : Line.thin s ∈ order := by
      obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      all_goals decide
    have t := half_two
    have e : Program.sk V (s + 1) k τ = 2⁻¹ * Program.sk V s k τ * (1 + (root (Program.sq V (twin (159360 + 61440 * s + k) 0)))⁻¹ *
        τ (twin (159360 + 61440 * s + k) 0)) := by
      simp only [Program.sk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cell, h.meets (meets_twin (t := 159360 + 61440 * s + k) (by omega)),
        h.masked mem hk rfl, value]
      ring
    rw [e]
    rcases h.sign S (.inl ⟨159360 + 61440 * s + k, by omega, by omega, rfl⟩) with a | a <;> rw [a]
    · rwa [show 2⁻¹ * Program.sk V s k τ * (1 + 1) = Program.sk V s k τ by linear_combination Program.sk V s k τ * t]
    · exact .inr (.inl (by ring))
end Refine.GraupelKeygen.Program.Mean
