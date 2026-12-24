import Common.Regularity.Proof.Ring
import Common.Regularity.Proof.Span
/-! # The plan of the proof, with one proposition for each step -/
noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
open scoped BigOperators

/-! ## One matrix -/

/-- With w uniform, the law of the view depends on the sizes of the pieces alone. -/
def SameSizes : Prop := ∀ (κ β γ : Type) [Fintype κ] [Fintype β] [Fintype γ] (Y : Finset Fq) (cell : Fq → κ)
    (f f' : Vec 6 κ → Vec 5 (Fq → β)) (g g' : Vec 6 κ → Vec 6 (Fq → γ)) (D : Vec 6 κ × Vec 5 β × Vec 6 γ → ℝ),
  (∀ a i b, #{s ∈ Y | f a i s = b} = #{s ∈ Y | f' a i s = b}) →
  (∀ a k c, #{s ∈ ({w | cell w = a k} : Finset Fq) | g a k s = c} =
    #{s ∈ ({w | cell w = a k} : Finset Fq) | g' a k s = c}) →
  (𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (view cell f g y w)) =
    𝔼 y ∈ Fintype.piFinset fun _ => Y, 𝔼 w, D (view cell f' g' y w)

/-! ## The mean over a uniform matrix -/

def Shape (psi : Fq → ℝ) : Prop := psi 0 = 1 ∧ ∀ x, 0 ≤ psi x ∧ psi x ≤ 1
def power (psi : Fq → ℝ) (m : ℕ) : ℝ := ∑ x, psi x ^ m
/-- The first term is for vectors v that live in one slot of the ring, and term s is for those that live in s slots. -/
def Mean : Prop := ∀ (psiY psiW : Fq → ℝ) (δ : ℝ), Shape psiY → Shape psiW →
  (∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psiW x ≤ δ) →
  𝔼 A, bound psiY psiW A ≤ 256 * (power psiY 256 / q) ^ 5 * ((1 + q * δ ^ 128) ^ 6 - 1) +
    ∑ s ∈ Icc 2 256, Nat.choose 256 s * (power psiY (256 / s) ^ 5 * power psiW (256 / s) ^ 6 / q ^ 5) ^ s

/-- The elements of the ring that vanish at each root outside J. -/
def ideal (J : Finset (Fin 256)) : Finset (Fin 256 → Fq) := {x | ∀ i ∉ J, ev (rt i) x = 0}
/-- The roots at which some element of v does not vanish. -/
def slots (v : Vec 6 Fq) : Finset (Fin 256) := {i | ∃ r, ev (rt i) (elt v r) ≠ 0}
def total (psi : Fq → ℝ) (J : Finset (Fin 256)) : ℝ := ∑ x ∈ ideal J, ∏ e, psi (x e)
def IdealCard : Prop := ∀ J, #(ideal J) = q ^ #J
/-- For a uniform A, the five elements of the adjoint image of v are independent and uniform on the ideal. -/
def AdjMean : Prop := ∀ (v : Vec 6 Fq) (Φ : (Fin 256 → Fq) → ℝ),
  𝔼 A, ∏ j, Φ (elt (adj A v) j) = (𝔼 x ∈ ideal (slots v), Φ x) ^ 5
/-- Any |J| consecutive coefficients determine an element of the ideal. -/
def Determined : Prop := ∀ J (b : ℕ), b + #J ≤ 256 → ∀ x ∈ ideal J,
  (∀ e : Fin 256, b ≤ e → e < b + #J → x e = 0) → x = 0
def Blocks : Prop := ∀ psi J (m : ℕ), Shape psi → 0 < m → m * #J ≤ 256 → total psi J ≤ power psi m ^ #J
def OneSlot : Prop := ∀ psi (δ : ℝ) i, Shape psi → (∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psi x ≤ δ) →
  total psi {i} ≤ 1 + q * δ ^ 128

/-! ## The numbers -/

/-- A coarser envelope for a coefficient of A y, at a frequency of size n. -/
def phiW (n : ℕ) : ℝ := if n ≤ 10 then 1 - 3 * n ^ 2 / 2000 else if n ≤ 35 then 93 / 100 else 33 / n
def psiW (x : Fq) : ℝ := phiW x.valMinAbs.natAbs
def eps (A : Mat) : ℝ := bound psiY psiW A
def MeanEps : Prop := 𝔼 A, eps A ≤ 1 / 2 ^ 189
def EnvW : Prop := ∀ (a b : ℤ) (C n₁ n₂ : ℕ), C = 523776 ∨ C = 523777 → n₁ + n₂ = 523383 → span b 523383 ⊆ span a C →
  ∀ x, ‖hat (span a C \ span b 523383) x‖ + ‖hat (span b n₁) x‖ + ‖hat (span (b + n₁) n₂) x‖ ≤ C * psiW x
def Shapes : Prop := Shape psiY ∧ Shape psiW ∧ ∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psiW x ≤ 1 / 62
def Powers : Prop := (power psiY 128 ≤ 1.1 ∧ power psiW 128 ≤ 4.1) ∧ (power psiY 32 ≤ 3 ∧ power psiW 32 ≤ 32) ∧
  (power psiY 2 ≤ 64 ∧ power psiW 2 ≤ 256) ∧ power psiY 1 ≤ 512 ∧ power psiW 1 ≤ 2048
theorem fine_eq (A : Mat) : fine A = bound psiY psiF A := rfl
def ShapeF : Prop := Shape psiF ∧ ∀ x, psiF x ≤ psiW x
def FineLe : Prop := ∀ A, 0 ≤ fine A ∧ fine A ≤ eps A
/-- Each nonzero element that lives in s slots has at least b coefficients of size r or more. -/
def Large (s r b : ℕ) : Prop := ∀ J, #J = s → ∀ x ∈ ideal J, x ≠ 0 → b ≤ #{e | r ≤ (x e).valMinAbs.natAbs}
def FewSlots : Prop := Large 2 1308 32 ∧ Large 3 5641 11 ∧ Large 4 770 8

end Common.Regularity
