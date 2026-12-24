import NistP.Models.Vartime.P384Avx2
import NistP.Models.Vartime.P384Avx512f
import NistP.Formulas.Shipped.OneThreeSixTwelveTwice
import NistP.Formulas.Shipped.Odd15FromTwelveForeign
import NistP.Formulas.Lanes.Win256Pair23r4

/-!
# P-384 on four lanes of doubles, variable time: scalars of half the length

`±[k₀] P₀ ± [k₁] P₁ + [w] G` by 24 columns of eight places: odd multiples up to 15 of `P₀, 16 P₀, P₁, 16 P₁` on one
frame, odd multiples up to 255 of `G` and `2 ^ 192 G`, and windows `256 R + (A + B)`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Avx2.Half
open NistP.Formulas NistP.Sched
open NistP.Models.P384Avx512f (nth pick jac_one_aff negIf negIf_jac small_ne)

def lowP (h c : Nat) : List Tooth := (List.range 3).map fun v => (8 * c + 4 * h + v, 4 * h + v)

def topP (h c : Nat) : Tooth := (8 * c + 4 * h + 3, 4 * h + 3)

def lowG (h c : Nat) : List Tooth := (List.range 7).map fun v => (192 * h + 8 * c + v, 192 * h + v)

def topG (h c : Nat) : Tooth := (192 * h + 8 * c + 7, 192 * h + 7)

section Model
variable {F : Type} [CommRing F] (p : ℕ → F × F)

/-- Lane `l`: `1, 3, 6, 12` times its point, as `x` and `2 y`, and their frame. -/
def lane (l : ℕ) : List F :=
  ((one_three_six_twelve_twice.prog.eval [(p (l / 2)).1, (p (l / 2)).2]).drop (9 * (l % 2))).take 9

def share (v : List F) : F := nth v 8 * ((nth v 4 - nth v 0) * (nth v 6 - nth v 0) * (nth v 6 - nth v 2))

def table (l : ℕ) : List F := odd_15_from_twelve_foreign.prog.eval ((lane p l).take 8 ++
  [share (lane p (l ^^^ 1)) * share (lane p (l ^^^ 2)) * share (lane p (l ^^^ 3))])

def frame : F := 2 * share (lane p 0) * (share (lane p 1) * share (lane p 2) * share (lane p 3))

/-- The state `[a₁, a₂, P₁, P₂, 3 X, Z]`, with `N = a₁ - a₂` and `L = P₁ - P₂`, after `i` windows; `s` are the sums of
the second level, `f` is their frame. -/
def state (third : F) (s : ℕ → ℕ → F × F) (f : F) : ℕ → List F
  | 0 =>
    let r := columnOf s 23
    [nth r 1, 0, 3 * (nth r 0 ^ 2 - (nth r 2 * f) ^ 4), 0, 3 * nth r 0, nth r 2]
  | i + 1 =>
    let a := s (6 + (22 - i) / 4) ((22 - i) % 4)
    let b := s ((22 - i) / 4) ((22 - i) % 4)
    win256_pair_23r4.prog.eval (state third s f i ++ [a.1, a.2, b.1 - a.1, b.2 - a.2, third])

def result (third : F) (s : ℕ → ℕ → F × F) (f : F) : List F :=
  let r := state third s f 23
  [4 * nth r 4 * third, 4 * (nth r 0 - nth r 1), 2 * nth r 5 * f]

def fromTables (third : F) (tbl : ℕ → List F) (f : F) (gt : ℕ → ℕ → F × F) (k : ℕ → ℕ) (minus : ℕ → Bool) (w : ℕ) :
    List F :=
  let e := fun j c => negIf (minus (j / 2)) (pick (fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1)))
    ((k (j / 2) + 2 ^ 192) >>> 1) (.bit (topP (j % 2) c).1) (sels (lowP (j % 2) c)))
  let g := fun h c => pick (gt h) (oddSigns w) (.bit (topG h c).1) (sels (lowG h c))
  result third (second e g f) (secondFrame e g f)

/-- `±[k₀] P₀ ± [k₁] P₁ + [w] G`, Jacobian; `Z = 0` if inconclusive. -/
def coreHalf (third : F) (gt : ℕ → ℕ → F × F) (k : ℕ → ℕ) (minus : ℕ → Bool) (w : ℕ) : List F :=
  fromTables third (table p) (frame p) gt k minus w

end Model

private theorem apart {Q : P384.Point} (h : Q ≠ 0) (u v : ℤ) (hm : 0 < u ∧ u < v ∧ v < 50 := by decide) :
    u • Q ≠ v • Q ∧ u • Q ≠ -(v • Q) :=
  ⟨fun e => small_ne h (v - u) (by omega) (by rw [sub_smul, e, sub_self]),
    fun e => small_ne h (u + v) (by omega) (by rw [add_zsmul, e, neg_add_cancel])⟩

private theorem diff_ne {A B : P384.Point} {x₁ y₁ x₂ y₂ Z : P384.F} (h₁ : Rep.jacN A x₁ y₁ Z) (h₂ : Rep.jacN B x₂ y₂ Z)
    (n : B ≠ A ∧ B ≠ -A) : x₁ - x₂ ≠ 0 :=
  (Over.sub_ne_zero_iff h₁.over.2 h₁.over.1 h₂.over.1).2
    ⟨sub_ne_zero.2 n.1.symm, fun e => n.2 (eq_neg_of_add_eq_zero_right e)⟩

variable {P : ℕ → P384.Point} {p : ℕ → P384.F × P384.F}

private theorem lane_spec (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2) {l : ℕ} (hl : l < 4) {Q : P384.Point}
    (hQ : Q = (2 : ℤ) ^ (4 * (l % 2)) • P (l / 2)) :
    ∃ x1 y1 x3 y3 x6 y6 x12 y12 f, lane p l = [x1, y1, x3, y3, x6, y6, x12, y12, f] ∧ Rep.jacN ((1 : ℤ) • Q) x1 y1 f ∧
      Rep.jacN ((3 : ℤ) • Q) x3 y3 f ∧ Rep.jacN ((6 : ℤ) • Q) x6 y6 f ∧ Rep.jacN ((12 : ℤ) • Q) x12 y12 f := by
  have a := hP (l / 2) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ε⟩ :=
    one_three_six_twelve_twice.shape (p (l / 2)).1 (p (l / 2)).2
  obtain ⟨h1, h3, h6, h12, k1, k3, k6, k12⟩ := one_three_six_twelve_twice.correct two_ne384 three_ne384
    ⟨_, _, a, rfl, rfl⟩ ε (P384.small_smul_ne a.ne_zero (by norm_num) (by norm_num))
  rw [lane, ε, hQ]
  simp only [smul_smul]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h]
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl, by simpa using h1, h3, h6, h12⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl, k1, k3, k6, k12⟩

/-- Table `l` holds the odd multiples of `Q l` over `f`. -/
def TablesOk (Q : ℕ → P384.Point) (tbl : ℕ → List P384.F) (f : P384.F) : Prop :=
  ∀ l < 4, ∀ i : ℕ, i < 8 → Rep.jac ((2 * (i : ℤ) + 1) • Q l) (nth (tbl l) (2 * i)) (nth (tbl l) (2 * i + 1)) f

theorem tables_spec (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2) :
    TablesOk (fun l => (2 : ℤ) ^ (4 * (l % 2)) • P (l / 2)) (table p) (frame p) := by
  intro l hl
  have nz : ∀ m < 4, share (lane p m) ≠ 0 := fun m hm => by
    obtain ⟨_, _, _, _, _, _, _, _, _, e, p1, p3, p6, p12⟩ := lane_spec hP hm rfl
    have hQ := fun e => p1.over.1.ne_zero ((congrArg _ e).trans (zsmul_zero 1))
    rw [e]
    exact mul_ne_zero p1.over.2 (mul_ne_zero (mul_ne_zero (diff_ne p6 p1 (apart hQ 1 6)) (diff_ne p12 p1 (apart hQ 1 12)))
      (diff_ne p12 p3 (apart hQ 3 12)))
  obtain ⟨x1, y1, x3, y3, x6, y6, x12, y12, f, e, p1, p3, p6, p12⟩ := lane_spec hP hl rfl
  have hQ := fun e => p1.over.1.ne_zero ((congrArg _ e).trans (zsmul_zero 1))
  obtain ⟨X1, Y1, X3, Y3, X5, Y5, X7, Y7, X9, Y9, X11, Y11, X13, Y13, X15, Y15, ε⟩ := odd_15_from_twelve_foreign.shape
    x1 y1 x3 y3 x6 y6 x12 y12 (share (lane p (l ^^^ 1)) * share (lane p (l ^^^ 2)) * share (lane p (l ^^^ 3)))
  have := odd_15_from_twelve_foreign.correct two_ne384 three_ne384 p1 p3 p6 p12
    (mul_ne_zero (mul_ne_zero (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega)))
      (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega)))) (nz _ (Nat.xor_lt_two_pow (n := 2) hl (by omega)))) ε
    (apart hQ 1 6).1 (apart hQ 1 6).2 (apart hQ 1 12).1 (apart hQ 1 12).2 (apart hQ 3 12).1 (apart hQ 3 12).2
  have es : share (lane p l) = f * ((x6 - x1) * (x12 - x1) * (x12 - x3)) := by rw [e]; rfl
  have ef : frame p = 2 * share (lane p l) *
      (share (lane p (l ^^^ 1)) * share (lane p (l ^^^ 2)) * share (lane p (l ^^^ 3))) := by
    unfold frame; interval_cases l <;> simp only [Nat.reduceXor] <;> ring
  rw [show 2 * ((x6 - x1) * (x12 - x1) * (x12 - x3)) * _ * f = frame p by rw [ef, es]; ring] at this
  simp only [← neg_smul, ← add_smul] at this
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15⟩ := this
  have et : table p l = _ := (by rw [table, e]; rfl : table p l = _).trans ε
  intro i hi
  rw [et]
  interval_cases i <;> assumption

theorem result_exact {third f : P384.F} (h3 : 3 * third = 1) {s : ℕ → ℕ → P384.F × P384.F} {A B S : ℕ → P384.Point}
    (hs : f ≠ 0 → ∀ c < 24, Rep.jac (A c) (s (6 + c / 4) (c % 4)).1 (s (6 + c / 4) (c % 4)).2 f ∧
      Rep.jac (B c) (s (c / 4) (c % 4)).1 (s (c / 4) (c % 4)).2 f) (h0 : S 0 = A 23 + B 23)
    (hS : ∀ i, S (i + 1) = (256 : ℤ) • S i + A (22 - i) + B (22 - i)) :
    ∃ X Y Z, result third s f = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (S 23) X Y Z) := by
  refine ⟨_, _, _, rfl, fun hz => ?_⟩
  have hf : f ≠ 0 := right_ne_zero_of_mul hz
  have aff : ∀ {Q : P384.Point} {x y : P384.F}, Rep.jac Q x y f → Rep.aff (frameHom hf Q) x y := fun h =>
    jac_one_aff.1 ((jac_frameHom_iff hf).2 (by rwa [one_mul]))
  have all : ∀ i ≤ 23, ∃ a1 a2 P1 P2 Y Z, state third s f i = [a1, a2, P1, P2, Y, Z] ∧
      (Z ≠ 0 → Rep.jac3L (frameHom hf (S i)) Y (a1 - a2) Z (P1 - P2)) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, n, h, ε⟩ := sum_over_difference.shape (s 11 3).1 (s 11 3).2 (s 5 3).1 (s 5 3).2
      have e : columnOf s 23 = [x, n, h, 1] := congrArg (· ++ [1]) ε
      refine fun _ => ⟨_, _, _, _, _, _, by rw [state, e], fun hh => ?_⟩
      obtain ⟨x', y', q, hZ, hX, hN⟩ := (jacN_frameHom_iff hf).2 (sum_over_difference.core two_ne384 three_ne384
        (hs hf 23 (by omega)).1 (hs hf 23 (by omega)).2 ε (.inl hh)).2.2
      simp only [nth, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨x', y', h0 ▸ q, hZ, by rw [hX]; ring, by rw [hN]; ring, by rw [hX]; ring⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, P1, P2, Y, Z, e, h⟩ := ih (by omega)
      obtain ⟨a1', a2', P1', P2', Y', Z', ε⟩ := win256_pair_23r4.shape a1 a2 P1 P2 Y Z _ _ _ _ third
      refine ⟨_, _, _, _, _, _, by rw [state, e]; exact ε, fun hz' => ?_⟩
      have z : Z ≠ 0 := fun e => hz' (win256_pair_23r4.lines ε (by intros; simp only [*, mul_zero, zero_mul]))
      obtain ⟨a, b⟩ := hs hf (22 - i) (by omega)
      rw [hS, map_add, map_add, map_zsmul]
      exact (win256_pair_23r4.core two_ne384 three_ne384 (h z) (aff a)
        (by rw [add_sub_cancel, add_sub_cancel]; exact aff b) h3 ε (.inl hz')).2.2
  obtain ⟨a1, a2, P1, P2, Y, Z, e, h⟩ := all 23 le_rfl
  simp only [e, nth, List.getD_cons_zero, List.getD_cons_succ] at hz ⊢
  obtain ⟨x, y, q, hZ, hY, hN, -⟩ := h (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
  exact (jac_frameHom_iff hf).1 ⟨x, y, q, mul_ne_zero two_ne384 hZ, by rw [hY]; linear_combination 4 * x * Z ^ 2 * h3,
    by rw [hN]; ring⟩

/-- The two tables hold the odd multiples of `G` and `2 ^ 192 G`. -/
def OddOk (gt : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ h < 2, ∀ i < 128, IsAff ((tableOf (lowG h 0) (topG h 0)).entry i • P384.G) (gt h i).1 (gt h i).2

variable {third : P384.F} {gt : ℕ → ℕ → P384.F × P384.F} {k : ℕ → ℕ} {w : ℕ}

private def teethP (c : ℕ) : List Tooth := (lowP 0 c ++ [topP 0 c]) ++ (lowP 1 c ++ [topP 1 c])

private def teethG (c : ℕ) : List Tooth := (lowG 0 c ++ [topG 0 c]) ++ (lowG 1 c ++ [topG 1 c])

private theorem permP : (gathered 8 24 teethP 23).Perm (places 192) := by decide +kernel

private theorem permG : (gathered 8 24 teethG 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384 on four lanes of doubles, variable time: from right tables, the model gives `Z = 0` or Jacobian coordinates of
`±[k₀] P₀ ± [k₁] P₁ + [w] G`, for odd `k₀, k₁ < 2 ^ 192` and `w < 2 ^ 384`. -/
theorem fromTables_correct {tbl : ℕ → List P384.F} {f : P384.F} (h3 : 3 * third = 1)
    (hT : TablesOk (fun l => (2 : ℤ) ^ (4 * (l % 2)) • P (l / 2)) tbl f) (hG : OddOk gt)
    (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) (minus : ℕ → Bool) (hw : w < 2 ^ 384) :
    ∃ X Y Z, fromTables third tbl f gt k minus w = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  have ent : ∀ h < 2, ∀ i < 8, (tableOf (lowP h 0) (topP h 0)).entry i = (2 * (i : ℤ) + 1) * 2 ^ (4 * h) := by
    decide +kernel
  obtain ⟨X, Y, Z, e, h⟩ := result_exact h3
    (S := fun i => sgn (minus 0) • val ((k 0 + 2 ^ 192) >>> 1) (gathered 8 24 teethP i) • P 0 +
      sgn (minus 1) • val ((k 1 + 2 ^ 192) >>> 1) (gathered 8 24 teethP i) • P 1 +
      val (oddSigns w) (gathered 8 24 teethG i) • P384.G)
    (fun hf c hc => second_exact
      (E := fun j c => sgn (minus (j / 2)) • val ((k (j / 2) + 2 ^ 192) >>> 1) (lowP (j % 2) c ++ [topP (j % 2) c]) •
        P (j / 2))
      (G := fun h c => val (oddSigns w) (lowG h c ++ [topG h c]) • P384.G)
      (e := fun j c => negIf (minus (j / 2)) (pick (fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1)))
        ((k (j / 2) + 2 ^ 192) >>> 1) (.bit (topP (j % 2) c).1) (sels (lowP (j % 2) c))))
      (g := fun h c => pick (gt h) (oddSigns w) (.bit (topG h c).1) (sels (lowG h c)))
      (fun j hj c => negIf_jac (pick_val (tab := fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1))) _ fun i hi => by
        rw [show tableOf (lowP (j % 2) c) (topP (j % 2) c) = tableOf (lowP (j % 2) 0) (topP (j % 2) 0) from rfl,
          ent _ (by omega) i hi, mul_smul]
        exact hT j hj i hi) (minus (j / 2)))
      (fun h hh c => pick_val (tab := gt h) _ fun i hi => jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩) hf hc)
    (by simp only [gathered, teethP, teethG, val_append, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]; module)
    fun i => by simp only [val_gathered, teethP, teethG, val_append, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]; module
  refine ⟨X, Y, Z, e, fun hz => ?_⟩
  have := h hz
  simp only [val_perm _ permP,
    val_perm _ permG] at this
  rwa [short_signs (hk 0 (by omega)), short_signs (hk 1 (by omega)), natCast_zsmul, natCast_zsmul,
    oddSigns_val P384.G_ne_zero hw] at this

/-- STATUS: The same from the points: for all `P₀, P₁` of the curve. -/
theorem coreHalf_correct (h3 : 3 * third = 1) (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2) (hG : OddOk gt)
    (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) (minus : ℕ → Bool) (hw : w < 2 ^ 384) :
    ∃ X Y Z, coreHalf p third gt k minus w = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) :=
  fromTables_correct h3 (tables_spec hP) hG hk minus hw

end NistP.Models.Vartime.P384Avx2.Half
