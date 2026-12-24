import NistP.Models.P384Avx512f.Lanes
import NistP.Models.Common.Frame
import NistP.Formulas.Shipped.EightToPair
import NistP.Formulas.Shipped.PairSumForeign
import NistP.Formulas.Shipped.ParabolaJacAff
import NistP.Formulas.Shipped.FrameToHomogeneous
import NistP.Scalar.CombData.P384Avx512fBase

/-!
# P-384 in eight lanes of double-precision floating point: `[k] G` on field elements

Each lane adds eight table entries in a tree, all lanes ending at one scale; the eight sums are joined by
`R = 2 R + A` with the parabola formula. All lanes but one sum with the other sign, and the final combination negates them again.
The result is homogeneous.
-/
namespace NistP.Models.P384Avx512f
open NistP.Formulas NistP.Sched

/-- The number whose bits are the signs: `k + (2 ^ 384 - 1 - n - T) / 2` for the offset `T` of the first table. -/
def combSigns (k : Nat) : Nat := k + 0x1648f7f14798868969f6d2792dfd73f9ccf93c9bcd519b6e

/-- Tooth `v` of table `t` in column `j`; all columns but the highest are summed with the other sign. -/
def tooth (j t v : Nat) : Sel := if j = 7 then .bit (8 * (6 * t + v) + j) else .nbit (8 * (6 * t + v) + j)

/-- The entries of the first table include `T G / 2`, so it has no sign and 64 entries. -/
def combTop (j t : Nat) : Sel := if t = 0 then .one else tooth j t 5

def combLow (j t : Nat) : List Sel := (List.range (if t = 0 then 6 else 5)).map (tooth j t)

/-- The column of a lane, and the lane of a column. -/
def laneColumn (l : Nat) : Nat := 2 * (l % 4) + l / 4

def columnLane (j : Nat) : Nat := 4 * (j % 2) + j / 2

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The nine stored tables of 32 entries as the eight tables of the schedule. -/
def tablesOf (stored : Nat → Nat → R × R) (t i : Nat) : R × R :=
  if t = 0 then (if 32 ≤ i then stored 0 (i - 32) else stored 8 (31 - i)) else stored t i

variable (tab : Nat → Nat → R × R) (k : Nat)

/-- The two sums of four entries in lane `l`, their frame, and the lane's own factor of the last frame. -/
def combFront (l : Nat) : List R :=
  eight_to_pair.prog.eval (eightArgs fun t =>
    pick (tab t) (combSigns k) (combTop (laneColumn l) t) (combLow (laneColumn l) t))

def combFactor (l : Nat) : R := nth (combFront tab k l) 5

/-- The sum of lane `l` at the common scale. -/
def combSum (l : Nat) : List R :=
  pair_sum_foreign.prog.eval ((combFront tab k l).take 4 ++ [others (combFactor tab k) l])

def combJoin : Nat → List R
  | 0 => combSum tab k 7 ++ [((1 : Int) : R)]
  | i + 1 =>
    let a := combSum tab k (columnLane (6 - i))
    parabola_jac_aff.prog.eval (combJoin i ++ [nth a 0, -nth a 1])

/-- `[k] G` as homogeneous `[X, Y, Z]`. -/
def coreBase : List R := frame_to_homogeneous.prog.eval (combJoin tab k 7 ++ [prodAll (combFactor tab k)])

end Model

variable {tab : ℕ → ℕ → P384.F × P384.F} {T : ℕ → ℕ → P384.Point} {k : ℕ}

private theorem steps_look : ∀ j < 8, ∀ t < 8, p384_avx512f_base.steps[16 * j + t]? = some (.look t (combTop j t) (combLow j t)) ∧
    (combLow j t).length = (p384_avx512f_base.tables.getD t default).low.length := by decide +kernel

private theorem steps_tree : ∀ j < 8, IsTree p384_avx512f_base (16 * j) := by decide +kernel

private theorem steps_join : ∀ i < 7, p384_avx512f_base.steps[16 * (6 - i) + 15]? = some (.neg (16 * (6 - i) + 14)) ∧
    p384_avx512f_base.steps[127 + i]? = some (.dblAdd (126 + i) (16 * (6 - i) + 15) true) := by decide +kernel

/-- The stored numbers are the coordinates of the points `T`. -/
def Stored (T : ℕ → ℕ → P384.Point) (tab : ℕ → ℕ → P384.F × P384.F) : Prop :=
  ∀ t < 8, ∀ i < 2 ^ (p384_avx512f_base.tables.getD t default).low.length, IsAff (T t i) (tab t i).1 (tab t i).2

private theorem front_spec (ht : Stored T tab) (hs : p384_avx512f_base.Safe T (combSigns k)) {l : ℕ} (hl : l < 8) :
    ∃ (A B : P384.Point) (xA yA xB yB f g : P384.F), combFront tab k l = [xA, yA, xB, yB, f, g] ∧
      Rep.jacN A xA yA f ∧ Rep.jacN B xB yB f ∧ g = (xB - xA) * f ∧ g ≠ 0 ∧ AddOk A B ∧
      p384_avx512f_base.reg T (combSigns k) (16 * laneColumn l + 14) = A + B := by
  have hj : laneColumn l < 8 := by unfold laneColumn; omega
  obtain ⟨o, e⟩ := tree_spec hs (steps_tree _ hj)
  have en : ∀ t < 8, Rep.aff (p384_avx512f_base.reg T (combSigns k) (16 * laneColumn l + t))
      (pick (tab t) (combSigns k) (combTop (laneColumn l) t) (combLow (laneColumn l) t)).1
      (pick (tab t) (combSigns k) (combTop (laneColumn l) t) (combLow (laneColumn l) t)).2 := fun t h8 => by
    rw [Schedule.reg_look (steps_look _ hj t h8).1]
    exact jac_one_aff.1 (pick_jac fun i hi =>
      jac_one_aff.2 ⟨_, _, ht t h8 i ((steps_look _ hj t h8).2 ▸ hi), rfl, rfl⟩)
  obtain ⟨xA, yA, xB, yB, f, g, ε⟩ := eight_to_pair.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hA, hB, hg⟩ := eight_to_pair.correct two_ne384 three_ne384 (en 0 (by omega)) (en 1 (by omega))
    (en 2 (by omega)) (en 3 (by omega)) (en 4 (by omega)) (en 5 (by omega)) (en 6 (by omega)) (en 7 (by omega))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε o.o01.ne o.o01.ne_neg o.o23.ne o.o23.ne_neg
    o.o45.ne o.o45.ne_neg o.o67.ne o.o67.ne_neg o.lo o.lo' o.hi o.hi'
  refine ⟨_, _, _, _, _, _, _, _, ε, hA, hB, hg, ?_, o.top, e⟩
  rw [hg]
  exact mul_ne_zero ((Over.sub_ne_zero_iff hA.over.2 hB.over.1 hA.over.1).2
    ⟨sub_ne_zero.2 o.top.symm.ne, o.top.symm.add_ne⟩) hA.over.2

private theorem sum_spec (ht : Stored T tab) (hs : p384_avx512f_base.Safe T (combSigns k)) {l : ℕ} (hl : l < 8) :
    ∃ x y, combSum tab k l = [x, y] ∧
      Rep.jac (p384_avx512f_base.reg T (combSigns k) (16 * laneColumn l + 14)) x y (2 * prodAll (combFactor tab k)) := by
  have nz : ∀ m < 8, combFactor tab k m ≠ 0 := fun m hm => by
    obtain ⟨_, _, _, _, _, _, _, _, e, -, -, -, h, -⟩ := front_spec ht hs hm
    rw [combFactor, e]; exact h
  obtain ⟨A, B, xA, yA, xB, yB, f, g, e, hA, hB, hg, -, o, r⟩ := front_spec ht hs hl
  obtain ⟨x, y, ε⟩ := pair_sum_foreign.shape xA yA xB yB (others (combFactor tab k) l)
  have := pair_sum_foreign.correct two_ne384 three_ne384 hA hB (others_ne_zero nz hl) ε o.ne o.ne_neg
  refine ⟨x, y, by rw [combSum, e]; exact ε, ?_⟩
  have eg : combFactor tab k l = g := by rw [combFactor, e]; rfl
  rw [r, ← mul_others _ hl, eg, hg]
  convert this using 1; ring

/-- STATUS: P-384, eight lanes of doubles: with tables of multiples of `H = G / 2`, the field-level model of fixed-base
multiplication gives homogeneous coordinates of `[k] G` with `Z ≠ 0` for every `1 ≤ k < n`. -/
theorem coreBase_correct {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) (hT : p384_avx512f_base.TablesOk H T) (ht : Stored T tab)
    (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreBase tab k = [X, Y, Z] ∧ Rep.hom (k • P384.G) X Y Z := by
  obtain ⟨out, hs⟩ := p384_avx512f_base.certified.fixedBase P384 H T hH hT k h0 hk
  replace hs : p384_avx512f_base.Safe T (combSigns k) := hs List.not_mem_nil
  replace out : p384_avx512f_base.reg T (combSigns k) 133 = k • P384.G := (one_smul ℤ _).symm.trans out
  obtain ⟨x7, y7, e7, h7⟩ := sum_spec ht hs (by omega : 7 < 8)
  have hf := h7.over.2
  have join : ∀ i ≤ 7, ∃ X Y Z, combJoin tab k i = [X, Y, Z] ∧
      Rep.jac (frameHom hf (p384_avx512f_base.reg T (combSigns k) (126 + i))) X Y Z := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨x7, y7, 1, by rw [combJoin, e7, Int.cast_one]; rfl, jac_one_aff.2 (aff_frameHom h7)⟩
    | succ i ih =>
      intro hi
      obtain ⟨X, Y, Z, e, h⟩ := ih (by omega)
      obtain ⟨x, y, ea, ha⟩ := sum_spec ht hs (l := columnLane (6 - i)) (by unfold columnLane; omega)
      rw [show laneColumn (columnLane (6 - i)) = 6 - i by unfold laneColumn columnLane; omega] at ha
      obtain ⟨s₁, s₂⟩ := steps_join i (by omega)
      have hn := jac_neg ha
      rw [← Schedule.reg_neg (T := T) (x := combSigns k) s₁ (by omega)] at hn
      have ha' := aff_frameHom hn
      obtain ⟨v, n₁, n₂⟩ := Schedule.reg_dblAdd_opp hs s₂ (by omega) (by omega)
      obtain ⟨X', Y', Z', ε⟩ := parabola_jac_aff.shape X Y Z x (-y)
      have := parabola_jac_aff.correct two_ne384 three_ne384 h ha' ε
        (fun e => n₁ (frameHom_injective hf e).symm)
        (fun e => n₂ (by
          rw [← map_zsmul] at e
          rw [frameHom_injective hf e]; module))
      refine ⟨X', Y', Z', by rw [combJoin, e, ea]; exact ε, ?_⟩
      rw [show 126 + (i + 1) = 127 + i by omega, v, map_add, map_add]
      rwa [two_zsmul] at this
  obtain ⟨X, Y, Z, e, h⟩ := join 7 le_rfl
  obtain ⟨X', Y', Z', ε⟩ := frame_to_homogeneous.shape X Y Z (prodAll (combFactor tab k))
  refine ⟨X', Y', Z', by rw [coreBase, e]; exact ε, ?_⟩
  rw [← out]
  exact frame_to_homogeneous.correct two_ne384 three_ne384 ((jac_frameHom_iff hf).1 h) ε

end NistP.Models.P384Avx512f
