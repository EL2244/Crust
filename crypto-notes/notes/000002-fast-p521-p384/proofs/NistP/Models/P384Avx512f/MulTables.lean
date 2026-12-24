import NistP.Models.P384Avx512f.MulModel

/-!
# P-384 in eight lanes of double-precision floating point: the chain of doublings and the tables of `[k] P`
-/
namespace NistP.Models.P384Avx512f
open NistP.Formulas

variable {P : P384.Point} {x y : P384.F} {st : ℕ → List P384.F}

theorem twice_eq (a : P384.F) : twice a = 2 * a := by rw [twice, Int.cast_ofNat]

/-- The states follow the run from `(x, y)`. -/
structure Follows (x y : P384.F) (st : ℕ → List P384.F) : Prop where
  first : st 0 = (plane_enter_twice_ordinate.prog.eval [x, twice y]).take 4
  next : ∀ i < 338, st (i + 1) = (plane_dbl_two_terms_5m3s.prog.eval (st i)).take 4

theorem follows_run (x y : P384.F) : Follows x y (run x y) := ⟨rfl, fun _ _ => rfl⟩

/-- State `i` belongs to `2 ^ i P`. The scale of state `i`, which the program does not compute. -/
def scale (k₀ : P384.F) (st : ℕ → List P384.F) : ℕ → P384.F
  | 0 => k₀
  | i + 1 => scale k₀ st i * (nth (st i) 1 - nth (st i) 2) * factor st i

theorem small_ne {Q : P384.Point} (h : Q ≠ 0) (m : ℤ) (hm : 0 < m ∧ m < 100 := by decide) : m • Q ≠ 0 :=
  P384.small_smul_ne h hm.1 (hm.2.trans (by norm_num))

theorem run_spec (hP : IsAff P x y) (h : Follows x y st) : ∃ k₀, ∀ i ≤ 338, ∃ H K S eta, st i = [H, K, S, eta] ∧
    Rep.planeEta ((2 : ℤ) ^ i • P) (K - S) (H - K) S eta (scale k₀ st i) := by
  obtain ⟨H, K, S, eta, d, ε⟩ := plane_enter_twice_ordinate.shape x (twice y)
  have h0 := plane_enter_twice_ordinate.correct two_ne384 three_ne384 ⟨x, y, hP, rfl, twice_eq y⟩ ε
    (small_ne hP.ne_zero 2) (small_ne hP.ne_zero 3) (small_ne hP.ne_zero 4)
  refine ⟨eta * d, fun i => ?_⟩
  induction i with
  | zero => exact fun _ => ⟨H, K, S, eta, by rw [h.first, ε]; rfl, by simpa [scale] using h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨H, K, S, eta', e, r⟩ := ih (by omega)
    obtain ⟨H', K', S', eta'', F, ε⟩ := plane_dbl_two_terms_5m3s.shape H K S eta'
    have nz : (2 : ℤ) ^ i • P ≠ 0 := by obtain ⟨_, _, r, -⟩ := r; exact r.ne_zero
    have := plane_dbl_two_terms_5m3s.correct two_ne384 three_ne384 r (by ring) (by ring) ε
      (k' := scale (eta * d) st (i + 1)) (by rw [scale, factor, e, ε]; rfl) (small_ne nz 6) (small_ne nz 8)
    exact ⟨H', K', S', eta'', by rw [h.next i (by omega), e, ε]; rfl, by rwa [pow_succ', mul_smul]⟩

private theorem diff_ne {A B : P384.Point} {x₁ y₁ x₂ y₂ Z : P384.F} (h₁ : Rep.jac A x₁ y₁ Z) (h₂ : Rep.jac B x₂ y₂ Z)
    (n : B ≠ A ∧ B ≠ -A) : x₁ - x₂ ≠ 0 :=
  (Over.sub_ne_zero_iff h₁.over.2 h₁.over.1 h₂.over.1).2
    ⟨sub_ne_zero.2 n.1.symm, fun e => n.2 (eq_neg_of_add_eq_zero_right e)⟩

private theorem apart {Q : P384.Point} (h : Q ≠ 0) (u v : ℤ) (hm : 0 < u ∧ u < v ∧ v < 50 := by decide) :
    u • Q ≠ v • Q ∧ u • Q ≠ -(v • Q) :=
  ⟨fun e => small_ne h (v - u) (by omega) (by rw [sub_smul, e, sub_self]),
    fun e => small_ne h (u + v) (by omega) (by rw [add_zsmul, e, neg_add_cancel])⟩

private theorem lane_spec (hP : IsAff P x y) (h : Follows x y st) {l : ℕ} (hl : l < 8) :
    let Q := (2 : ℤ) ^ (48 * lanePoint l) • P
    ∃ x1 y1 x3 y3 x4 y4 x12 y12 Z, low st l = [x1, y1, x3, y3] ∧ high st l = [x4, y4, x12, y12, Z ^ 3, Z ^ 4] ∧
      Rep.jac ((1 : ℤ) • Q) x1 y1 Z ∧ Rep.jac ((3 : ℤ) • Q) x3 y3 Z ∧ Rep.jac ((4 : ℤ) • Q) x4 y4 Z ∧
      Rep.jac ((12 : ℤ) • Q) x12 y12 Z ∧ Q ≠ 0 ∧
      share st l = Z ^ 4 * ((x4 - x1) * (x4 - x3) * (x12 - x1) * (x12 - x3)) ∧ share st l ≠ 0 := by
  intro Q
  have hj : 48 * lanePoint l + 2 ≤ 338 := by unfold lanePoint; omega
  obtain ⟨k₀, r⟩ := run_spec hP h
  obtain ⟨H0, K0, S0, eta0, e0, x₀, y₀, a₀, b₀, c₀, d₀, f₀, -⟩ := r (48 * lanePoint l) (by omega)
  obtain ⟨H1, K1, S1, eta1, e1, -⟩ := r (48 * lanePoint l + 1) (by omega)
  obtain ⟨H2, K2, S2, eta2, e2, r2⟩ := r _ hj
  have sc : scale k₀ st (48 * lanePoint l + 2) = scale k₀ st (48 * lanePoint l) * (K0 - S0) *
      factor st (48 * lanePoint l) * (K1 - S1) * factor st (48 * lanePoint l + 1) := by
    rw [scale, scale, e0, e1]; rfl
  have nz : scale k₀ st (48 * lanePoint l + 2) ≠ 0 := by obtain ⟨_, _, -, r, -⟩ := r2; exact r
  have nz' := sc ▸ nz
  simp only [ne_eq, mul_eq_zero, not_or] at nz'
  obtain ⟨x1, y1, x3, y3, ε₁⟩ := plane_read_scaled.shape H0 S0 K0 S1 K1 (factor st (48 * lanePoint l))
    (factor st (48 * lanePoint l + 1))
  obtain ⟨p1, p3⟩ := plane_read_scaled.correct two_ne384 three_ne384 (P := Q) ⟨x₀, y₀, a₀, b₀, c₀, d₀, f₀⟩ nz'.1.2
    nz'.1.1.2 nz'.2 nz'.1.1.1.2 (by ring) (by ring) ε₁
  rw [← sc] at p1 p3
  obtain ⟨x4, y4, x12, y12, z3, z4, ε₂⟩ := plane_read_powers.shape H2 S2 K2 eta2
  obtain ⟨p4, p12, rfl, rfl⟩ := plane_read_powers.correct two_ne384 three_ne384 r2 (by ring) (by ring) ε₂
  have e4 : (2 : ℤ) ^ (48 * lanePoint l + 2) • P = (4 : ℤ) • Q := by rw [pow_add, mul_comm, mul_smul]; rfl
  rw [e4] at p4 p12
  rw [smul_smul] at p12
  have el : low st l = [x1, y1, x3, y3] := by simp only [low, e0, e1]; exact ε₁
  have eh : high st l = _ := (by simp only [high, e2]; rfl : high st l = _).trans ε₂
  obtain ⟨fd, ε₃⟩ := four_differences.shape x1 x3 x4 x12 ((6 * scale k₀ st (48 * lanePoint l + 2)) ^ 4)
  have es : share st l = fd := by
    rw [share, el, eh]; exact congrArg (nth · 0) ε₃
  have ef := four_differences.correct (a := 0) (b := 0) two_ne384 three_ne384 ε₃
  have hQ : Q ≠ 0 := a₀.ne_zero
  rw [← one_smul ℤ Q] at p1
  refine ⟨_, _, _, _, _, _, _, _, _, el, eh, p1, p3, p4, p12, hQ, es.trans ef, ?_⟩
  rw [es, ef]
  exact mul_ne_zero (pow_ne_zero 4 p4.over.2) (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (diff_ne p4 p1 (apart hQ 1 4)) (diff_ne p4 p3 (apart hQ 3 4))) (diff_ne p12 p1 (apart hQ 1 12)))
    (diff_ne p12 p3 (apart hQ 3 12)))

/-- Lane `l` holds the odd multiples of its point over the frame `f`. -/
def TablesOk (P : P384.Point) (tbl : ℕ → List P384.F) (f : P384.F) : Prop :=
  ∀ l < 8, ∀ i : ℕ, i < 8 → Rep.jac ((2 * (i : ℤ) + 1) • (2 : ℤ) ^ (48 * lanePoint l) • P) (nth (tbl l) (2 * i))
    (nth (tbl l) (2 * i + 1)) f

/-- STATUS: P-384, eight lanes of doubles: from the states of the chain of consecutive doublings, the eight lanes make the odd multiples
up to 15 of the points `2 ^ (48 j) P` over one common non-zero scale. -/
theorem tables_spec (hP : IsAff P x y) (h : Follows x y st) : TablesOk P (table st) (prodAll (share st)) := by
  intro l hl
  have nz : ∀ m < 8, share st m ≠ 0 := fun m hm => by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, h⟩ := lane_spec hP h hm
    exact h
  obtain ⟨x1, y1, x3, y3, x4, y4, x12, y12, Z, el, eh, p1, p3, p4, p12, hQ, es, -⟩ := lane_spec hP h hl
  obtain ⟨X1, Y1, X3, Y3, X5, Y5, X7, Y7, X9, Y9, X11, Y11, X13, Y13, X15, Y15, ε⟩ :=
    odd_15_foreign.shape x1 y1 x3 y3 x4 y4 x12 y12 (others (share st) l * Z ^ 3)
  have := odd_15_foreign.correct two_ne384 three_ne384 p1 p3 p4 p12
    (mul_ne_zero (others_ne_zero nz hl) (pow_ne_zero 3 p1.over.2)) ε (apart hQ 1 4).1 (apart hQ 1 4).2
    (apart hQ 3 4).1 (apart hQ 3 4).2 (apart hQ 1 12).1 (apart hQ 1 12).2 (apart hQ 3 12).1 (apart hQ 3 12).2
  rw [show Z * ((x4 - x1) * (x4 - x3) * (x12 - x1) * (x12 - x3)) * (others (share st) l * Z ^ 3) =
    prodAll (share st) by rw [← mul_others _ hl, es]; ring] at this
  simp only [← neg_smul, ← add_smul] at this
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15⟩ := this
  have et : table st l = _ := (by rw [table, el, eh]; rfl : table st l = _).trans ε
  intro i hi
  rw [et]
  interval_cases i <;> assumption

end NistP.Models.P384Avx512f
