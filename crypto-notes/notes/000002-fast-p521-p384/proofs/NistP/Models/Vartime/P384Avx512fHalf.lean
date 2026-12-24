import NistP.Models.Vartime.P384Avx512f
import NistP.Formulas.Shipped.PlaneReadThirds
import NistP.Formulas.Shipped.Odd15ThirdsForeign
import NistP.Formulas.Shipped.Column6OneLane

/-!
# P-384 in eight lanes of doubles, variable time: scalars of half the length

`±[k₀] P₀ ± [k₁] P₁ + [w] G` by 24 columns of eight places: odd multiples up to 15 of `P₀, 16 P₀, P₁, 16 P₁` on one
frame, and odd multiples up to 255 of `G / 2` and `2 ^ 191 G`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx512f.Half
open NistP.Formulas NistP.Sched NistP.Models.Vartime

def lowP (h c : Nat) : List Tooth := (List.range 3).map fun v => (8 * c + 4 * h + v, 4 * h + v)

def topP (h c : Nat) : Tooth := (8 * c + 4 * h + 3, 4 * h + 3)

def lowG (h c : Nat) : List Tooth := (List.range 7).map fun v => (192 * h + 8 * c + v, 192 * h + v)

def topG (h c : Nat) : Tooth := (192 * h + 8 * c + 7, 192 * h + 7)

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- `[x₁, y₁, x₃, y₃, v, u]` from a state `[H, K, S, eta]`. -/
def read (s : List R) : List R := plane_read_thirds.prog.eval [nth s 0, nth s 2, nth s 1, nth s 3]

/-- The two points of `r`, scaled by `u` of `r` and `v` of the neighbouring lane `r'`. -/
def scaled (r r' : List R) : List R :=
  let m := nth r 5 * nth r' 4
  [nth r 0 * (m * m), nth r 1 * (m * m * m), nth r 2 * (m * m), nth r 3 * (m * m * m)]

/-! `st l` is the state in lane `l`: of point `h` in lane `2 h`, of four times it in lane `2 h + 1`. -/
variable (st : Nat → List R)

def four (h : Nat) : List R :=
  scaled (read (st (2 * h))) (read (st (2 * h + 1))) ++ scaled (read (st (2 * h + 1))) (read (st (2 * h)))

def share (h : Nat) : R :=
  let p := four st h
  nth (four_differences.prog.eval
    [nth p 0, nth p 2, nth p 4, nth p 6, nth (read (st (2 * h + 1))) 4 * nth (read (st (2 * h))) 4]) 0

def table (h : Nat) : List R :=
  odd_15_thirds_foreign.prog.eval (four st h ++ [share st (h ^^^ 1) * (share st (h ^^^ 2) * share st (h ^^^ 3))])

def frame : R := share st 0 * share st 1 * (share st 2 * share st 3)

/-- The sum `[x, y, z]` of column `c`, over `4 z`. -/
def column (tbl : Nat → List R) (f : R) (tab : Nat → Nat → R × R) (k : Nat → Nat) (minus : Nat → Bool) (w c : Nat) :
    List R :=
  let e := fun j => negIf (minus (j / 2)) (pick (fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1)))
    ((k (j / 2) + 2 ^ 192) >>> 1) (.bit (topP (j % 2) c).1) (sels (lowP (j % 2) c)))
  let g := fun h => pick (tab h) (halfSigns w) (.bit (topG h c).1) (sels (lowG h c))
  column_6_one_lane.prog.eval (f :: pairArgs (e 0) (e 1) ++ pairArgs (e 2) (e 3) ++
    [(g 0).1, twice (g 0).2, (g 1).1, twice (g 1).2])

/-- Two doublings that leave `C` of `[X, N, L, H, C]` alone. The method moves `C` into `H` here; only the product `H C`
is used afterwards. -/
def early (s : List R) : List R := double_twice_open.prog.eval (s.take 4 ++ [((1 : Int) : R)]) ++ [nth s 4]

def horner (col : Nat → List R) (g : R) : Nat → List R
  | 0 => [nth (col 23) 0, twice (nth (col 23) 1), tangent g (col 23), ((1 : Int) : R), nth (col 23) 2]
  | i + 1 =>
    let a := col (22 - i)
    window (early (early (horner col g i))) (if i = 22 then twice (nth a 2) * g else twice (nth a 2)) a

def fromTables (half : R) (tbl : Nat → List R) (f : R) (tab : Nat → Nat → R × R) (k : Nat → Nat) (minus : Nat → Bool)
    (w : Nat) : List R :=
  close half (horner (column tbl f tab k minus w) ((4 : Int) : R) 23)

/-- The states of `1, 4, 16, 64` times each of the points `p 0`, `p 1`. -/
def states (p : Nat → R × R) (l : Nat) : List R := run (p (l / 4)).1 (p (l / 4)).2 (2 * (l % 4))

/-- `±[k₀] P₀ ± [k₁] P₁ + [w] G`, Jacobian; `Z = 0` if inconclusive. -/
def coreHalf (half : R) (tab : Nat → Nat → R × R) (k : Nat → Nat) (minus : Nat → Bool) (w : Nat) (p : Nat → R × R) :
    List R :=
  fromTables half (table (states p)) (frame (states p)) tab k minus w

end Model

/-- The list is a state of the slope plane for `Q`. -/
def InPlane (Q : P384.Point) (s : List P384.F) : Prop :=
  ∃ H K S eta k, s = [H, K, S, eta] ∧ Rep.planeEta Q (K - S) (H - K) S eta k

private theorem read_spec {Q : P384.Point} {s : List P384.F} (h : InPlane Q s) :
    ∃ x1 y1 x3 y3 v u Z, read s = [x1, y1, x3, y3, v, u] ∧ Rep.jac Q (3 * x1) (9 * y1) Z ∧
      Rep.jac ((3 : ℤ) • Q) (3 * x3) (9 * y3) Z ∧ 9 * v = Z ^ 4 ∧ 9 * u = Z ^ 3 := by
  obtain ⟨H, K, S, eta, k, rfl, h⟩ := h
  obtain ⟨x1, y1, x3, y3, v, u, ε⟩ := plane_read_thirds.shape H S K eta
  exact ⟨_, _, _, _, _, _, _, ε, plane_read_thirds.correct two_ne384 three_ne384 h (by ring) (by ring) ε⟩

private theorem lift {Q : P384.Point} {x y Z m W : P384.F} (h : Rep.jac Q (3 * x) (9 * y) Z) (hW : W ≠ 0)
    (e : Z * m = W) : Rep.jac Q (3 * (x * (m * m))) (9 * (y * (m * m * m))) W := by
  obtain ⟨a, b, p, -, hx, hy⟩ := h
  exact ⟨a, b, p, hW, by rw [← e]; linear_combination m ^ 2 * hx, by rw [← e]; linear_combination m ^ 3 * hy⟩

private theorem apart {Q : P384.Point} (h : Q ≠ 0) (u v : ℤ) (hm : 0 < u ∧ u < v ∧ v < 50 := by decide) :
    u • Q ≠ v • Q ∧ u • Q ≠ -(v • Q) :=
  ⟨fun e => small_ne h (v - u) (by omega) (by rw [sub_smul, e, sub_self]),
    fun e => small_ne h (u + v) (by omega) (by rw [add_zsmul, e, neg_add_cancel])⟩

private theorem diff_ne {A B : P384.Point} {x₁ y₁ x₂ y₂ Z : P384.F} (h₁ : Rep.jac A (3 * x₁) y₁ Z)
    (h₂ : Rep.jac B (3 * x₂) y₂ Z) (n : B ≠ A ∧ B ≠ -A) : x₁ - x₂ ≠ 0 := fun e =>
  (Over.sub_ne_zero_iff h₁.over.2 h₁.over.1 h₂.over.1).2
    ⟨sub_ne_zero.2 n.1.symm, fun e => n.2 (eq_neg_of_add_eq_zero_right e)⟩ (by rw [← mul_sub, e, mul_zero])

private theorem four_spec {st : ℕ → List P384.F} {Q : P384.Point} {h : ℕ} (h₀ : InPlane Q (st (2 * h)))
    (h₁ : InPlane ((4 : ℤ) • Q) (st (2 * h + 1))) :
    ∃ x1 y1 x3 y3 x4 y4 x12 y12 W, four st h = [x1, y1, x3, y3, x4, y4, x12, y12] ∧
      Rep.jac ((1 : ℤ) • Q) (3 * x1) (9 * y1) W ∧ Rep.jac ((3 : ℤ) • Q) (3 * x3) (9 * y3) W ∧
      Rep.jac ((4 : ℤ) • Q) (3 * x4) (9 * y4) W ∧ Rep.jac ((12 : ℤ) • Q) (3 * x12) (9 * y12) W ∧ Q ≠ 0 ∧
      share st h = W * ((x4 - x1) * (x4 - x3) * (x12 - x1) * (x12 - x3)) ∧ share st h ≠ 0 := by
  obtain ⟨x1, y1, x3, y3, v, u, Z, e, p1, p3, hv, hu⟩ := read_spec h₀
  obtain ⟨x4, y4, x12, y12, v', u', Z', e', p4, p12, hv', hu'⟩ := read_spec h₁
  have h9 : (9 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 9) (by omega) (by norm_num)
  have hW : v' * v ≠ 0 := mul_ne_zero (right_ne_zero_of_mul (hv' ▸ pow_ne_zero 4 p4.over.2))
    (right_ne_zero_of_mul (hv ▸ pow_ne_zero 4 p1.over.2))
  have a : Z * (u * v') = v' * v := mul_left_cancel₀ h9 (by linear_combination Z * v' * hu - v' * hv)
  have b : Z' * (u' * v) = v' * v := mul_left_cancel₀ h9 (by linear_combination Z' * v * hu' - v * hv')
  rw [smul_smul] at p12
  have hQ : Q ≠ 0 := p1.over.1.ne_zero
  rw [← one_smul ℤ Q] at p1
  have q1 := lift p1 hW a
  have q3 := lift p3 hW a
  have q4 := lift p4 hW b
  have q12 := lift p12 hW b
  have ef : four st h = [x1 * ((u * v') * (u * v')), y1 * ((u * v') * (u * v') * (u * v')), x3 * ((u * v') * (u * v')), y3 * ((u * v') * (u * v') * (u * v')),
      x4 * ((u' * v) * (u' * v)), y4 * ((u' * v) * (u' * v) * (u' * v)),
      x12 * ((u' * v) * (u' * v)), y12 * ((u' * v) * (u' * v) * (u' * v))] := by rw [four, e, e']; rfl
  obtain ⟨fd, ε⟩ := four_differences.shape (𝔽 := P384.F) _ _ _ _ (v' * v)
  have es : share st h = fd := by rw [share, ef, e, e']; exact congrArg (nth · 0) ε
  have ed := four_differences.correct (a := 0) (b := 0) two_ne384 three_ne384 ε
  refine ⟨_, _, _, _, _, _, _, _, _, ef, q1, q3, q4, q12, hQ, es.trans ed, ?_⟩
  rw [es, ed]
  exact mul_ne_zero hW (mul_ne_zero (mul_ne_zero (mul_ne_zero (diff_ne q4 q1 (apart hQ 1 4))
    (diff_ne q4 q3 (apart hQ 3 4))) (diff_ne q12 q1 (apart hQ 1 12))) (diff_ne q12 q3 (apart hQ 3 12)))

/-- Table `h` holds the odd multiples of `Q h` over `f`. -/
def TablesOk (Q : ℕ → P384.Point) (tbl : ℕ → List P384.F) (f : P384.F) : Prop :=
  ∀ h < 4, ∀ i : ℕ, i < 8 → Rep.jac ((2 * (i : ℤ) + 1) • Q h) (nth (tbl h) (2 * i)) (nth (tbl h) (2 * i + 1)) f

theorem tables_spec {st : ℕ → List P384.F} {Q : ℕ → P384.Point}
    (hs : ∀ h < 4, InPlane (Q h) (st (2 * h)) ∧ InPlane ((4 : ℤ) • Q h) (st (2 * h + 1))) :
    TablesOk Q (table st) (frame st) := by
  intro h hh
  have nz : ∀ m < 4, share st m ≠ 0 := fun m hm => by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ := four_spec (hs m hm).1 (hs m hm).2
    exact h
  obtain ⟨x1, y1, x3, y3, x4, y4, x12, y12, W, ef, p1, p3, p4, p12, hQ, es, -⟩ := four_spec (hs h hh).1 (hs h hh).2
  obtain ⟨X1, Y1, X3, Y3, X5, Y5, X7, Y7, X9, Y9, X11, Y11, X13, Y13, X15, Y15, ε⟩ := odd_15_thirds_foreign.shape
    x1 y1 x3 y3 x4 y4 x12 y12 (share st (h ^^^ 1) * (share st (h ^^^ 2) * share st (h ^^^ 3)))
  have := odd_15_thirds_foreign.correct two_ne384 three_ne384 p1 p3 p4 p12
    (mul_ne_zero (nz _ (Nat.xor_lt_two_pow (n := 2) hh (by omega)))
      (mul_ne_zero (nz _ (Nat.xor_lt_two_pow (n := 2) hh (by omega))) (nz _ (Nat.xor_lt_two_pow (n := 2) hh (by omega)))))
    rfl rfl rfl rfl rfl rfl rfl rfl ε (apart hQ 1 4).1 (apart hQ 1 4).2
    (apart hQ 3 4).1 (apart hQ 3 4).2 (apart hQ 1 12).1 (apart hQ 1 12).2 (apart hQ 3 12).1 (apart hQ 3 12).2
  rw [← es, show share st h * (share st (h ^^^ 1) * (share st (h ^^^ 2) * share st (h ^^^ 3))) = frame st by
    unfold frame; interval_cases h <;> simp only [Nat.reduceXor] <;> ring] at this
  simp only [← neg_smul, ← add_smul] at this
  obtain ⟨h1, h3, h5, h7, h9, h11, h13, h15⟩ := this
  have et : table st h = _ := (by rw [table, ef]; rfl : table st h = _).trans ε
  intro i hi
  rw [et]
  interval_cases i <;> assumption

private theorem early_exact {a b : P384.F} (X N L H C : P384.F) :
    ∃ X' N' L' H', early [X, N, L, H, C] = [X', N', L', H', C] ∧ (H' * C ≠ 0 → H * C ≠ 0 ∧
      ∀ A : Pt a b, Rep.jacL A X N (H * C) L → (4 : ℤ) • A ≠ 0 → Rep.jacL ((4 : ℤ) • A) X' N' (H' * C) L') := by
  obtain ⟨X', N', L', H', ε⟩ := double_twice_open.shape X N L H 1
  obtain ⟨X₂, N₂, L₂, Z₂, ε₂⟩ := double_twice_open.shape X N L H C
  obtain ⟨rfl, rfl, rfl, rfl, z⟩ : X₂ = X' ∧ N₂ = N' ∧ L₂ = L' ∧ Z₂ = H' * C ∧ (H = 0 → H' = 0) := by
    refine double_twice_open.lines ε ?_
    refine double_twice_open.lines ε₂ ?_
    intros; subst_vars
    exact ⟨rfl, rfl, rfl, by ring, fun h => by rw [h]; ring⟩
  refine ⟨_, _, _, _, by rw [early, Int.cast_one]; exact congrArg (· ++ [C]) ε, fun hz => ⟨mul_ne_zero
    (fun h => left_ne_zero_of_mul hz (z h)) (right_ne_zero_of_mul hz), fun A hA n => ?_⟩⟩
  exact double_twice_open.correct two_ne384 three_ne384 hA ε₂ n

theorem horner_exact {col : ℕ → List P384.F} {g : P384.F} (hg : g ≠ 0) {C A : ℕ → P384.Point}
    (hc : ∀ c, ∃ x y z, col c = [x, y, z] ∧ (z ≠ 0 → Rep.jac (C c) x y (z * g))) (h0 : A 0 = C 23)
    (hA : ∀ i, A (i + 1) = (256 : ℤ) • A i + C (22 - i)) :
    ∃ X N L H Z, horner col g 23 = [X, N, L, H, Z] ∧ (H * Z ≠ 0 → Rep.jacN (A 23) X N (H * Z)) := by
  have all : ∀ i ≤ 23, ∃ X N L H Z, horner col g i = [X, N, L, H, Z * if i = 23 then g else 1] ∧
      (H * Z ≠ 0 → Rep.jacL (frameHom hg (A i)) X N (H * Z) L) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, z, e, h⟩ := hc 23
      refine fun _ => ⟨x, 2 * y, tangent g [x, y, z], 1, z, ?_, fun hz => ?_⟩
      · simp only [horner, e, twice_eq, Int.cast_one]; simp [nth]
      · rw [one_mul] at hz ⊢; exact (jacL_frameHom_iff hg).2 (h0 ▸ tangent_jacL (h hz))
    | succ i ih =>
      intro hi
      obtain ⟨X, N, L, H, Z, e, h⟩ := ih (by omega)
      obtain ⟨x, y, z, ec, hcol⟩ := hc (22 - i)
      obtain ⟨X₁, N₁, L₁, H₁, e₁, h₁⟩ := early_exact X N L H Z
      obtain ⟨X₂, N₂, L₂, H₂, e₂, h₂⟩ := early_exact X₁ N₁ L₁ H₁ Z
      obtain ⟨X', N', L', H', Z', ew, hw⟩ := window_exact X₂ N₂ L₂ H₂ Z x y z (if i + 1 = 23 then g else 1)
      refine ⟨X', N', L', H', Z', ?_, fun hz => ?_⟩
      · rw [horner, e, ec, ite_eq_right (by omega), mul_one, e₁, e₂, ← ew, twice_eq]
        by_cases h22 : i = 22 <;> simp [h22, nth]
      · obtain ⟨a, b, k⟩ := hw hz
        obtain ⟨a₁, k₂⟩ := h₂ a
        obtain ⟨a₀, k₁⟩ := h₁ a₁
        have nz : ∀ m : ℤ, 0 < m → m < 2 ^ 255 → m • frameHom hg (A i) ≠ 0 := fun m h0 hm => by
          rw [← map_zsmul, Ne, frameHom_eq_zero]
          exact P384.small_smul_ne (fun e => (h a₀).over.1.ne_zero (by rw [e, map_zero])) h0 hm
        have := k _ _ (k₂ _ (k₁ _ (h a₀) (nz 4 (by norm_num) (by norm_num)))
          (by rw [smul_smul]; exact nz _ (by norm_num) (by norm_num))) ((jac_frameHom_iff hg).2 (hcol b))
          (by rw [smul_smul, smul_smul]; exact nz _ (by norm_num) (by norm_num))
        rw [hA, map_add, map_zsmul]
        rwa [smul_smul, smul_smul] at this
  obtain ⟨X, N, L, H, Z, e, h⟩ := all 23 le_rfl
  refine ⟨_, _, _, _, _, e, fun hz => ?_⟩
  rw [ite_eq_left rfl, ← mul_assoc] at hz ⊢
  obtain ⟨x', y', h, hZ, hX, hN, -⟩ := h (left_ne_zero_of_mul hz)
  exact (jacN_frameHom_iff hg).1 ⟨x', y', h, hZ, hX, hN⟩

private theorem six {E G : ℕ → P384.Point} {e g : ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 4, Rep.jac (E j) (e j).1 (e j).2 f) (hG : ∀ h < 2, Rep.jac (G h) (g h).1 (g h).2 1) :
    ∃ x y z, column_6_one_lane.prog.eval (f :: pairArgs (e 0) (e 1) ++ pairArgs (e 2) (e 3) ++
        [(g 0).1, twice (g 0).2, (g 1).1, twice (g 1).2]) = [x, y, z] ∧
      (z ≠ 0 → Rep.jac (E 0 + E 1 + E 2 + E 3 + G 0 + G 1) x y (z * 4)) := by
  have eg : ∀ h < 2, Rep.affN (G h) (g h).1 (twice (g h).2) := fun h hh => by
    obtain ⟨x, y, p, ex, ey⟩ := jac_one_aff.1 (hG h hh)
    exact ⟨x, y, p, ex, by rw [twice_eq, ey]⟩
  obtain ⟨x, y, z, ε⟩ := column_6_one_lane.shape f _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨x, y, z, ε, fun hz => mul_comm z 4 ▸ (column_6_one_lane.core two_ne384 three_ne384 (hE 0 (by omega))
    (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) (eg 0 (by omega)) (eg 1 (by omega))
    rfl rfl rfl rfl rfl rfl rfl rfl ε (.inl hz)).2.2⟩

/-- The two tables hold the odd multiples of `H` and `2 ^ 192 H`. -/
def OddOk (H : P384.Point) (tab : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ h < 2, ∀ i < 128, IsAff ((tableOf (lowG h 0) (topG h 0)).entry i • H) (tab h i).1 (tab h i).2

variable {P : ℕ → P384.Point} {H : P384.Point} {half : P384.F} {tab : ℕ → ℕ → P384.F × P384.F} {k : ℕ → ℕ} {w : ℕ}

private def teethP (c : ℕ) : List Tooth := (lowP 0 c ++ [topP 0 c]) ++ (lowP 1 c ++ [topP 1 c])

private def teethG (c : ℕ) : List Tooth := (lowG 0 c ++ [topG 0 c]) ++ (lowG 1 c ++ [topG 1 c])

private theorem permP : (gathered 8 24 teethP 23).Perm (places 192) := by decide +kernel

private theorem permG : (gathered 8 24 teethG 23).Perm (places 384) := by decide +kernel

/-- STATUS: P-384 on eight lanes of doubles, variable time: from right tables, the model gives `Z = 0` or Jacobian coordinates
of `±[k₀] P₀ ± [k₁] P₁ + [w] G`, for odd `k₀, k₁ < 2 ^ 192` and all `w` whose signs fit 384 bits. -/
theorem fromTables_correct {tbl : ℕ → List P384.F} {f : P384.F} (hh : 2 * half = 1)
    (hT : TablesOk (fun h => (2 : ℤ) ^ (4 * (h % 2)) • P (h / 2)) tbl f) (hH : (2 : ℤ) • H = P384.G) (hG : OddOk H tab)
    (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) (minus : ℕ → Bool) (hw : halfSigns w < 2 ^ 384) :
    ∃ X Y Z, fromTables half tbl f tab k minus w = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  have h4 : (4 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 4) (by omega) (by norm_num)
  have ent : ∀ h < 2, ∀ i < 8, (tableOf (lowP h 0) (topP h 0)).entry i = (2 * (i : ℤ) + 1) * 2 ^ (4 * h) := by
    decide +kernel
  obtain ⟨X, N, L, Hh, Z, e, h⟩ := horner_exact (col := column tbl f tab k minus w) h4
    (C := fun c => sgn (minus 0) • val ((k 0 + 2 ^ 192) >>> 1) (teethP c) • P 0 +
      sgn (minus 1) • val ((k 1 + 2 ^ 192) >>> 1) (teethP c) • P 1 + val (halfSigns w) (teethG c) • H)
    (A := fun i => sgn (minus 0) • val ((k 0 + 2 ^ 192) >>> 1) (gathered 8 24 teethP i) • P 0 +
      sgn (minus 1) • val ((k 1 + 2 ^ 192) >>> 1) (gathered 8 24 teethP i) • P 1 +
      val (halfSigns w) (gathered 8 24 teethG i) • H)
    (fun c => by
      obtain ⟨x, y, z, ε, h⟩ := six (f := f)
        (E := fun j => sgn (minus (j / 2)) • val ((k (j / 2) + 2 ^ 192) >>> 1) (lowP (j % 2) c ++ [topP (j % 2) c]) •
          P (j / 2))
        (G := fun h => val (halfSigns w) (lowG h c ++ [topG h c]) • H)
        (e := fun j => negIf (minus (j / 2)) (pick (fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1)))
          ((k (j / 2) + 2 ^ 192) >>> 1) (.bit (topP (j % 2) c).1) (sels (lowP (j % 2) c))))
        (g := fun h => pick (tab h) (halfSigns w) (.bit (topG h c).1) (sels (lowG h c)))
        (fun j hj => negIf_jac (pick_val _ fun i hi => by
          rw [show tableOf (lowP (j % 2) c) (topP (j % 2) c) = tableOf (lowP (j % 2) 0) (topP (j % 2) 0) from rfl,
            ent _ (by omega) i hi, mul_smul]
          exact hT j hj i hi) _)
        fun h hh => pick_val _ fun i hi => jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩
      refine ⟨x, y, z, ε, fun hz => ?_⟩
      convert h hz using 1
      simp only [teethP, teethG, val_append, Nat.reduceDiv, Nat.reduceMod]
      module) rfl fun i => by simp only [val_gathered, Nat.reduceSub]; module
  refine ⟨X, N * half, Hh * Z, by rw [fromTables, Int.cast_ofNat, e]; rfl, fun hz => ?_⟩
  have := close_jac hh (h hz)
  simp only [val_perm _ permP,
    val_perm _ permG] at this
  rwa [short_signs (hk 0 (by omega)), short_signs (hk 1 (by omega)), natCast_zsmul, natCast_zsmul,
    show val (halfSigns w) (places 384) • H = _ from half_signs hH hw] at this

/-- STATUS: The same from the points: for all `P₀, P₁` of the curve. -/
theorem coreHalf_correct {p : ℕ → P384.F × P384.F} (hh : 2 * half = 1) (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2)
    (hH : (2 : ℤ) • H = P384.G) (hG : OddOk H tab) (hk : ∀ t < 2, k t % 2 = 1 ∧ k t < 2 ^ 192) (minus : ℕ → Bool)
    (hw : halfSigns w < 2 ^ 384) : ∃ X Y Z, coreHalf half tab k minus w p = [X, Y, Z] ∧
      (Z ≠ 0 → Rep.jac (sgn (minus 0) • k 0 • P 0 + sgn (minus 1) • k 1 • P 1 + w • P384.G) X Y Z) := by
  have st : ∀ l < 8, InPlane ((2 : ℤ) ^ (2 * (l % 4)) • P (l / 4)) (states p l) := fun l hl => by
    obtain ⟨k₀, r⟩ := run_spec (hP (l / 4) (by omega)) (follows_run _ _)
    obtain ⟨H, K, S, eta, e, r⟩ := r (2 * (l % 4)) (by omega)
    exact ⟨H, K, S, eta, _, e, r⟩
  refine fromTables_correct hh (tables_spec fun h hh => ⟨?_, ?_⟩) hH hG hk minus hw
  · have := st (2 * h) (by omega)
    rwa [show 2 * (2 * h % 4) = 4 * (h % 2) by omega, show 2 * h / 4 = h / 2 by omega] at this
  · have := st (2 * h + 1) (by omega)
    rwa [show 2 * ((2 * h + 1) % 4) = 2 + 4 * (h % 2) by omega, show (2 * h + 1) / 4 = h / 2 by omega, pow_add,
      mul_smul] at this

end NistP.Models.P384Avx512f.Half
