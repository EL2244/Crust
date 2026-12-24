import NistP.Models.Vartime.Signs
import NistP.Models.P384Avx512f.MulTables
import NistP.Models.Common.Frame
import NistP.Formulas.Shipped.Column12OneLane
import NistP.Formulas.Shipped.Column12TwoLanes

/-!
# P-384 in eight lanes of doubles, variable time: `[a] G + [b] P`

The run, the tables and the twelve columns of `[k] P`, each column with four more points, sums of eight multiples of
`G / 2`. Nothing tests for exceptional additions: they make `Z = 0`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx512f
open NistP.Formulas NistP.Sched NistP.Models.Vartime

/-- The number whose bits are the signs of `2 a - n`. -/
def halfSigns (a : Nat) : Nat := a + (2 ^ 384 - 1 - params384.n) / 2

/-- The teeth of digit `c` of point `j`, and of table `q` of `G / 2` in column `c`. -/
def lowP (j c : Nat) : List Tooth := (List.range 3).map fun v => (48 * j + 4 * c + v, 48 * j + v)

def topP (j c : Nat) : Tooth := (48 * j + 4 * c + 3, 48 * j + 3)

def lowG (q c : Nat) : List Tooth := [0, 1, 2, 3, 48, 49, 50].map fun v => (96 * q + 4 * c + v, 96 * q + v)

def topG (q c : Nat) : Tooth := (96 * q + 4 * c + 51, 96 * q + 51)

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

def negIf (s : Bool) (e : R × R) : R × R := (e.1, if s then -e.2 else e.2)

/-- The sum `[x, y, z]` of column `c`, over `8 z`; `f` is the scale of the tables `tbl`. -/
def columnG (tbl : Nat → List R) (f : R) (tab : Nat → Nat → R × R) (a b c : Nat) : List R :=
  let e := fun j => negIf (oddScalar b).2 (pick
    (fun i => (nth (tbl (pointLane j)) (2 * i), nth (tbl (pointLane j)) (2 * i + 1))) (mulSigns b)
    (.bit (topP j c).1) (sels (lowP j c)))
  let g := fun q => pick (tab q) (halfSigns a) (.bit (topG q c).1) (sels (lowG q c))
  (if c < 8 then column_12_one_lane.prog else column_12_two_lanes.prog).eval
    (f :: eightArgs e ++ pairArgs (g 0) (g 1) ++ pairArgs (g 2) (g 3))

/-- `[X, N / 2, H C]` from a state. -/
def close (half : R) (s : List R) : List R := [nth s 0, nth s 1 * half, nth s 3 * nth s 4]

def mul2FromTables (half : R) (tbl : Nat → List R) (f : R) (tab : Nat → Nat → R × R) (a b : Nat) : List R :=
  close half (horner (columnG tbl f tab a b) ((8 : Int) : R) 11)

/-- `[a] G + [b] (x, y)`, Jacobian; `Z = 0` if inconclusive. -/
def coreMul2 (half : R) (tab : Nat → Nat → R × R) (a b : Nat) (x y : R) : List R :=
  mul2FromTables half (table (run x y)) (prodAll (share (run x y))) tab a b

end Model

theorem negIf_jac {F : Type} [Field F] [DecidableEq F] {a b f : F} {P : Pt a b} {e : F × F} (h : Rep.jac P e.1 e.2 f)
    (s : Bool) : Rep.jac (sgn s • P) (negIf s e).1 (negIf s e).2 f := by
  cases s
  · simpa [sgn, negIf] using h
  · simpa [sgn, negIf] using jac_neg h

/-- A window keeps `Z = 0`, and is right if it does not set it. -/
theorem window_exact {a b : P384.F} (X N L H C x y z w : P384.F) :
    ∃ X' N' L' H' C', window [X, N, L, H, C] (2 * z * w) [x, y, z] = [X', N', L', H', C' * w] ∧
      (H' * C' ≠ 0 → H * C ≠ 0 ∧ z ≠ 0 ∧ ∀ A B : Pt a b, Rep.jacL A X N (H * C) L → Rep.jac B x y z →
        (16 : ℤ) • A ≠ 0 → Rep.jacL ((16 : ℤ) • A + B) X' N' (H' * C') L') := by
  obtain ⟨X₁, N₁, L₁, Z₁, ε₁⟩ := double_twice_open.shape X N L H C
  obtain ⟨X₂, N₂, Z₂, ε₂⟩ := double_twice_last.shape X₁ N₁ L₁ Z₁
  obtain ⟨X', N', L', H', C', ε₃⟩ := add_tangent_open.shape X₂ N₂ Z₂ (2 * z * w) (2 * y) z x
  have z₁ : H * C = 0 → Z₁ = 0 := double_twice_open.lines ε₁ (by intros; simp [*])
  have z₂ : Z₁ = 0 → Z₂ = 0 := double_twice_last.lines ε₂ (by intros; simp [*])
  have z₃ : H' = x * Z₂ ^ 2 - X₂ * z ^ 2 ∧ C' = 2 * z * Z₂ * w :=
    add_tangent_open.lines ε₃ (by intros; subst_vars; exact ⟨rfl, by ring⟩)
  refine ⟨X', N', L', H', 2 * z * Z₂, ?_, fun hz => ?_⟩
  · rw [window, ε₁, ε₂, twice_eq, ← z₃.2]; exact ε₃
  have hc := right_ne_zero_of_mul hz
  refine ⟨fun e => right_ne_zero_of_mul hc (z₂ (z₁ e)), right_ne_zero_of_mul (left_ne_zero_of_mul hc),
    fun A B hA hB n => ?_⟩
  have e : (4 : ℤ) • (4 : ℤ) • A = (16 : ℤ) • A := by module
  have h₁ := double_twice_open.correct two_ne384 three_ne384 hA ε₁ fun h => n (by rw [← e, h, zsmul_zero])
  have h₂ := double_twice_last.correct two_ne384 three_ne384 h₁ ε₂ (e ▸ n)
  rw [e] at h₂
  have ne : ¬ ((16 : ℤ) • A = B ∨ (16 : ℤ) • A = -B) := fun h => left_ne_zero_of_mul hz (by
    obtain ⟨_, _, p, -, eX, -⟩ := h₂
    obtain ⟨_, _, q, -, ex, -⟩ := hB
    rw [z₃.1, eX, ex, (p.x_eq_iff q).2 h]; ring)
  exact (add_tangent_open.correct two_ne384 three_ne384 h₂ (hB.over.1.jacN hB.over.2) rfl ε₃
    (fun h => ne (.inl h)) fun h => ne (.inr h)).1

theorem tangent_jacL {A : P384.Point} {x y z g : P384.F} (h : Rep.jac A x y (z * g)) :
    Rep.jacL A x (2 * y) (z * g) (tangent g [x, y, z]) := by
  obtain ⟨L, ε⟩ := tangent_over_frame.shape x z g
  rw [show tangent g [x, y, z] = L from congrArg (nth · 0) ε]
  exact tangent_over_frame.correct two_ne384 three_ne384 h ε

theorem close_jac {half X N H C : P384.F} (hh : 2 * half = 1) {A : P384.Point} (h : Rep.jacN A X N (H * C)) :
    Rep.jac A X (N * half) (H * C) := by
  obtain ⟨x, y, a, hZ, hX, hN⟩ := h
  exact ⟨x, y, a, hZ, hX, by rw [hN]; linear_combination y * (H * C) ^ 3 * hh⟩

/-- Horner's rule over twelve columns, without tests. -/
theorem horner_exact {col : ℕ → List P384.F} {g : P384.F} (hg : g ≠ 0) {C A : ℕ → P384.Point}
    (hc : ∀ c < 12, ∃ x y z, col c = [x, y, z] ∧ (z ≠ 0 → Rep.jac (C c) x y (z * g))) (h0 : A 0 = C 11)
    (hA : ∀ i, A (i + 1) = (16 : ℤ) • A i + C (10 - i)) :
    ∃ X N L H Z, horner col g 11 = [X, N, L, H, Z] ∧ (H * Z ≠ 0 → Rep.jacN (A 11) X N (H * Z)) := by
  have all : ∀ i ≤ 11, ∃ X N L H Z, horner col g i = [X, N, L, H, Z * if i = 11 then g else 1] ∧
      (H * Z ≠ 0 → Rep.jacL (frameHom hg (A i)) X N (H * Z) L) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, z, e, h⟩ := hc 11 (by omega)
      refine fun _ => ⟨x, 2 * y, tangent g [x, y, z], 1, z, ?_, fun hz => ?_⟩
      · simp only [horner, e, twice_eq, Int.cast_one]; simp [nth]
      · rw [one_mul] at hz ⊢; exact (jacL_frameHom_iff hg).2 (h0 ▸ tangent_jacL (h hz))
    | succ i ih =>
      intro hi
      obtain ⟨X, N, L, H, Z, e, h⟩ := ih (by omega)
      obtain ⟨x, y, z, ec, hcol⟩ := hc (10 - i) (by omega)
      obtain ⟨X', N', L', H', Z', ew, hw⟩ := window_exact X N L H Z x y z (if i + 1 = 11 then g else 1)
      refine ⟨X', N', L', H', Z', ?_, fun hz => ?_⟩
      · rw [horner, e, ec, ite_eq_right (by omega), mul_one, ← ew, twice_eq]
        by_cases h10 : i = 10 <;> simp [h10, nth]
      · obtain ⟨a, b, k⟩ := hw hz
        rw [hA, map_add, map_zsmul]
        refine k _ _ (h a) ((jac_frameHom_iff hg).2 (hcol b)) ?_
        rw [← map_zsmul, Ne, frameHom_eq_zero]
        exact small_ne (fun e => (h a).over.1.ne_zero (by rw [e, map_zero])) 16
  obtain ⟨X, N, L, H, Z, e, h⟩ := all 11 le_rfl
  refine ⟨_, _, _, _, _, e, fun hz => ?_⟩
  rw [ite_eq_left rfl, ← mul_assoc] at hz ⊢
  obtain ⟨x', y', h, hZ, hX, hN, -⟩ := h (left_ne_zero_of_mul hz)
  exact (jacN_frameHom_iff hg).1 ⟨x', y', h, hZ, hX, hN⟩

private theorem twelve {E G : ℕ → P384.Point} {e g : ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 8, Rep.jac (E j) (e j).1 (e j).2 f) (hG : ∀ q < 4, Rep.aff (G q) (g q).1 (g q).2) (c : ℕ) :
    ∃ x y z, (if c < 8 then column_12_one_lane.prog else column_12_two_lanes.prog).eval
        (f :: eightArgs e ++ pairArgs (g 0) (g 1) ++ pairArgs (g 2) (g 3)) = [x, y, z] ∧
      (z ≠ 0 → Rep.jac (E 0 + E 1 + E 2 + E 3 + E 4 + E 5 + E 6 + E 7 + (G 0 + G 1 + G 2 + G 3)) x y (z * 8)) := by
  split
  · obtain ⟨x, y, z, ε⟩ := column_12_one_lane.shape f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨x, y, z, ε, fun hz => ?_⟩
    have := (column_12_one_lane.core two_ne384 three_ne384
      (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) (hE 4 (by omega)) (hE 5 (by omega)) (hE 6 (by omega)) (hE 7 (by omega))
      (hG 0 (by omega)) (hG 1 (by omega)) (hG 2 (by omega)) (hG 3 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε (.inl hz)).2.2
    rw [mul_comm z]; convert this using 1; abel
  · obtain ⟨x, y, z, ε⟩ := column_12_two_lanes.shape f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨x, y, z, ε, fun hz => ?_⟩
    have := (column_12_two_lanes.core two_ne384 three_ne384
      (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega)) (hE 3 (by omega)) (hE 4 (by omega)) (hE 5 (by omega)) (hE 6 (by omega)) (hE 7 (by omega))
      (hG 0 (by omega)) (hG 1 (by omega)) (hG 2 (by omega)) (hG 3 (by omega))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε (.inl hz)).2.2
    rw [mul_comm z]; convert this using 1; abel

def teethP (c : ℕ) : List Tooth := (List.range 8).flatMap fun j => lowP j c ++ [topP j c]

def teethG (c : ℕ) : List Tooth := (List.range 4).flatMap fun q => lowG q c ++ [topG q c]

/-- The four tables hold the combinations of their teeth, times `H`. -/
def SumsOk (H : P384.Point) (tab : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ q < 4, ∀ i < 128, IsAff ((tableOf (lowG q 0) (topG q 0)).entry i • H) (tab q i).1 (tab q i).2

variable {P H : P384.Point} {tbl : ℕ → List P384.F} {f half : P384.F} {tab : ℕ → ℕ → P384.F × P384.F} {a b : ℕ}

theorem entryP_eq : ∀ j < 8, ∀ i < 8, (tableOf (lowP j 0) (topP j 0)).entry i =
    (2 * (i : ℤ) + 1) * 2 ^ (48 * lanePoint (pointLane j)) := by decide +kernel

private theorem column_exact (hT : TablesOk P tbl f) (hG : SumsOk H tab) (c : ℕ) :
    ∃ x y z, columnG tbl f tab a b c = [x, y, z] ∧ (z ≠ 0 → Rep.jac
      ((sgn (oddScalar b).2 * val (mulSigns b) (teethP c)) • P + val (halfSigns a) (teethG c) • H) x y (z * 8)) := by
  obtain ⟨x, y, z, e, h⟩ := twelve (f := f)
    (E := fun j => sgn (oddScalar b).2 • val (mulSigns b) (lowP j c ++ [topP j c]) • P)
    (G := fun q => val (halfSigns a) (lowG q c ++ [topG q c]) • H) 
    (fun j hj => negIf_jac (pick_val
      (tab := fun i => (nth (tbl (pointLane j)) (2 * i), nth (tbl (pointLane j)) (2 * i + 1))) _ fun i hi => by
        rw [show tableOf (lowP j c) (topP j c) = tableOf (lowP j 0) (topP j 0) from rfl, entryP_eq j hj i hi, mul_smul]
        exact hT _ (by unfold pointLane; omega) i hi) _)
    (fun q hq => jac_one_aff.1 (pick_val _ fun i hi => jac_one_aff.2 ⟨_, _, hG q hq i hi, rfl, rfl⟩)) c
  refine ⟨x, y, z, e, fun hz => ?_⟩
  convert h hz using 1
  simp only [teethP, teethG, List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, val_append]
  module

/-- STATUS: P-384 on eight lanes of doubles, variable time: from right tables, the model gives `Z = 0` or Jacobian coordinates
of `[a] G + [b] P`, for all `a, b < n`. -/
theorem mul2FromTables_correct (hh : 2 * half = 1) (hP : P ≠ 0) (hT : TablesOk P tbl f) (hH : (2 : ℤ) • H = P384.G)
    (hG : SumsOk H tab) (ha : a < P384.n) (hb : b < P384.n) :
    ∃ X Y Z, mul2FromTables half tbl f tab a b = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) := by
  have h8 : (8 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 8) (by omega) (by norm_num)
  obtain ⟨X, N, L, Hh, Z, e, h⟩ := horner_exact h8 (fun c _ => column_exact (a := a) (b := b) hT hG c)
    (A := fun i => (sgn (oddScalar b).2 * val (mulSigns b) (gathered 4 12 teethP i)) • P +
      val (halfSigns a) (gathered 4 12 teethG i) • H) rfl fun i => by
        simp only [val_gathered, Nat.reduceSub]; module
  refine ⟨X, N * half, Hh * Z, by rw [mul2FromTables, Int.cast_ofNat, e]; rfl, fun hz => ?_⟩
  have := close_jac hh (h hz)
  rw [val_perm _ (by decide +kernel : (gathered 4 12 teethP 11).Perm (places 384)),
    val_perm _ (by decide +kernel : (gathered 4 12 teethG 11).Perm (places 384))] at this
  rwa [show (sgn (oddScalar b).2 * val (mulSigns b) (places 384)) • P = b • P from odd_signs ((P384.zsmul_eq_zero_iff hP _).2 dvd_rfl) hb.le,
    show val (halfSigns a) (places 384) • H = _ from half_signs hH (half_fits ha), add_comm] at this

/-- STATUS: The same from the point: for every `P = (x, y)` of the curve and all `a, b < n`. -/
theorem coreMul2_correct {x y : P384.F} (hh : 2 * half = 1) (hP : IsAff P x y) (hH : (2 : ℤ) • H = P384.G)
    (hG : SumsOk H tab) (ha : a < P384.n) (hb : b < P384.n) :
    ∃ X Y Z, coreMul2 half tab a b x y = [X, Y, Z] ∧ (Z ≠ 0 → Rep.jac (a • P384.G + b • P) X Y Z) :=
  mul2FromTables_correct hh hP.ne_zero (tables_spec hP (follows_run x y)) hH hG ha hb

end NistP.Models.P384Avx512f
