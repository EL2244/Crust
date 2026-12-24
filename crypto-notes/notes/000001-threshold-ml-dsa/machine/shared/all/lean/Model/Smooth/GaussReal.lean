import Model.Smooth.GaussTable
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000
namespace Sm.Gauss
open Lean.Grind Std Sig
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] S lo hi M Zlo Zhi

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def rho (E : K → K) (k : Nat) : K := E (-(((25 * (k * k) : Nat) : K) / ((8712 : Nat) : K)))
def part (E : K → K) : Nat → K
  | 0 => 1
  | n + 1 => part E n + 2 * rho E (n + 1)
theorem part_succ (E : K → K) (n : Nat) : part E (n + 1) = part E n + 2 * rho E (n + 1) := rfl
structure IsTheta (E : K → K) (Z : K) : Prop where
  ge : ∀ n, part E n ≤ Z
  least : ∀ U, (∀ n, part E n ≤ U) → Z ≤ U

theorem cmp {a b xl xh yl yh : Nat} {x y : K} (hx : Enc S x xl xh) (hy : Enc S y yl yh) (h : a * xh ≤ b * yl) :
    (a : K) * x ≤ (b : K) * y := by
  have h0 := cast_le (K := K) h
  rw [cast_mul, cast_mul] at h0
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hx.2 (cast_nonneg (K := K) a)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hy.1 (cast_nonneg (K := K) b)
  apply le_of_mul_le_mul_pos _ (cast_pos (K := K) S_pos)
  grind

variable {E : K → K} (hE : IsExp E)
include hE

theorem enc_rho (k : Nat) (hk : k ≤ 312) : Enc S (rho E k) (lo k) (hi k) := by
  unfold lo hi rho
  refine enc_neg hE S_pos (by omega) ?_
  have : k * k ≤ 312 * 312 := Nat.mul_le_mul hk hk
  have : 2 ^ 10 ≤ 2 ^ 200 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem rho_pos (k : Nat) : 0 < rho E k := hE.pos _

theorem enc_part (n : Nat) (hn : n ≤ 312) : Enc S (part E n) (pLo n) (pHi n) := by
  induction n with
  | zero => constructor <;> simp only [part, pLo, pHi] <;> grind
  | succ n ih =>
    have a := ih (by omega)
    have b := enc_rho hE (n + 1) hn
    constructor
    · simp only [part, pLo]; rw [cast_add, cast_mul, cast_ofNat 2]; have := a.1; have := b.1; grind
    · simp only [part, pHi]; rw [cast_add, cast_mul, cast_ofNat 2]; have := a.2; have := b.2; grind

theorem half (k : Nat) (hk : 121 ≤ k) : 2 * rho E (k + 1) ≤ rho E k := by
  have hd : ((8712 : Nat) : K) ≠ 0 := by have := cast_pos (K := K) (a := 8712) (by omega); grind
  have hp : (0 : K) < ((8712 : Nat) : K) := cast_pos (by omega)
  have e0 : 25 * ((k + 1) * (k + 1)) = 25 * (k * k) + (6075 + 50 * (k - 121)) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = 121 + j := ⟨k - 121, by omega⟩
    rw [show 121 + j - 121 = j by omega]; grind
  have e1 : rho E (k + 1) = rho E k * E (-(((6075 : Nat) : K) / ((8712 : Nat) : K)))
      * E (-(((50 * (k - 121) : Nat) : K) / ((8712 : Nat) : K))) := by
    unfold rho
    rw [← hE.add, ← hE.add, e0, cast_add, cast_add]; congr 1; grind
  have e2 : E (-(((50 * (k - 121) : Nat) : K) / ((8712 : Nat) : K))) ≤ 1 := by
    rw [← hE.zero]; apply hE.mono
    have h1 := cast_nonneg (K := K) (50 * (k - 121))
    have h2 : (0 : K) ≤ ((50 * (k - 121) : Nat) : K) / ((8712 : Nat) : K) := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg h1 (Field.IsOrdered.inv_nonneg_iff.2 (by grind))
    grind
  have e3 : ((2 : Nat) : K) * E (-(((6075 : Nat) : K) / ((8712 : Nat) : K))) ≤ ((1 : Nat) : K) * 1 :=
    cmp (enc_neg hE S_pos (by omega) (k := 200) (by decide +kernel)) (y := 1) (yl := S) (yh := S)
      (by constructor <;> grind) chk_half
  rw [cast_ofNat 2, cast_one] at e3
  have p1 := rho_pos hE k
  have p2 := hE.pos (-(((6075 : Nat) : K) / ((8712 : Nat) : K)))
  rw [e1]
  generalize E (-(((6075 : Nat) : K) / ((8712 : Nat) : K))) = u at *
  generalize E (-(((50 * (k - 121) : Nat) : K) / ((8712 : Nat) : K))) = v at *
  generalize rho E k = r at *
  have t1 : r * u * v ≤ r * u * 1 :=
    OrderedRing.mul_le_mul_of_nonneg_left e2 (OrderedRing.mul_nonneg (by grind) (by grind))
  have t2 : r * (2 * u) ≤ r * 1 := OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)
  grind

theorem part_le (n : Nat) : part E n ≤ part E 200 + 2 * rho E 200 := by
  have mono : ∀ a b, part E a ≤ part E (a + b) := by
    intro a b
    induction b with
    | zero => exact Std.le_refl _
    | succ b ih => rw [← Nat.add_assoc, part_succ]; have := rho_pos hE (a + b + 1); grind
  have far : ∀ m, part E (200 + m) + 2 * rho E (200 + m) ≤ part E 200 + 2 * rho E 200 := by
    intro m
    induction m with
    | zero => exact Std.le_refl _
    | succ m ih => rw [← Nat.add_assoc, part_succ]; have := half hE (200 + m) (by omega); grind
  have a := mono n 200
  have b := far n
  have c := rho_pos hE (200 + n)
  rw [Nat.add_comm n 200] at a
  grind

theorem enc_Z {Z : K} (hZ : IsTheta E Z) : Enc S Z Zlo Zhi := by
  have a := enc_part hE 200 (by omega)
  have b := enc_rho hE 200 (by omega)
  have s : (0 : K) ≤ (S : K) := cast_nonneg S
  constructor
  · have := OrderedRing.mul_le_mul_of_nonneg_left (hZ.ge 200) s
    unfold Zlo; have := a.1; grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left (hZ.least _ (part_le hE)) s
    unfold Zhi; rw [cast_add, cast_mul, cast_ofNat 2]; have := a.2; have := b.2; grind

theorem table_is_floor (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 155) :
    (M k : K) * part E 155 ≤ ((2 ^ 128 : Nat) : K) * rho E k ∧
      ((2 ^ 128 : Nat) : K) * rho E k < ((M k + 1 : Nat) : K) * part E 155 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have c := chk_floor j (by omega)
  have a := enc_part hE 155 (by omega)
  have b := enc_rho hE (j + 1) (by omega)
  refine ⟨cmp a b c.1, ?_⟩
  have h0 := cast_le (K := K) c.2
  rw [cast_add, cast_mul, cast_mul, cast_one] at h0
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left b.2 (cast_nonneg (K := K) (2 ^ 128))
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left a.1 (cast_nonneg (K := K) (M (j + 1) + 1))
  apply lt_of_mul_lt_mul_pos _ (cast_pos (K := K) S_pos)
  grind

theorem forward {Z : K} (hZ : IsTheta E Z) (k : Nat) (hk : k ≤ 155) :
    ((M k * 2 ^ 140 : Nat) : K) * Z ≤ (((2 ^ 140 + 66510513544) * 2 ^ 128 : Nat) : K) * rho E k :=
  cmp (enc_Z hE hZ) (enc_rho hE k (by omega)) (chk_forward k (by omega))

end

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def p (g : Nat) : K := (M g : K) * ((2 ^ 128 : Nat) : K)⁻¹
theorem inv_pos' (n : Nat) (h : 0 < n) : (0 : K) < (n : K)⁻¹ := Field.IsOrdered.inv_pos_iff.2 (cast_pos h)
theorem mul_inv' (n : Nat) (h : 0 < n) : (n : K) * (n : K)⁻¹ = 1 :=
  Field.mul_inv_cancel (by have := cast_pos (K := K) h; grind)
theorem p_nonneg (g : Nat) : (0 : K) ≤ p g :=
  OrderedRing.mul_nonneg (cast_nonneg _) (by have := inv_pos' (K := K) _ (Nat.two_pow_pos 128); grind)
end
end Sm.Gauss
