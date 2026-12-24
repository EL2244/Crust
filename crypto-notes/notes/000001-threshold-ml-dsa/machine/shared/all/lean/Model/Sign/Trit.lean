import Model.Sign.VecSum
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind

def cubeE : Nat := 3661460056747

theorem cubeE_spec : 3 * cubeE = 1 + (𝐏ₙ - 1) / 3 * 2 ∧ 3 * ((𝐏ₙ - 1) / 3) = 𝐏ₙ - 1 := by decide

def CubeTest (y : FP) : Prop := y ^ ((𝐏ₙ - 1) / 3) = 1

instance (y : FP) : Decidable (CubeTest y) := inferInstanceAs (Decidable (_ = _))

def tritOf (a a2 y : FP) : FP :=
  (a * y ^ (-((cubeE : Nat) : Int)) - a2 * y ^ (-((2 * cubeE : Nat) : Int))) / (ς - ς ^ 2)

def trit (a : FP) : FP := tritOf a (a ^ 2) (a ^ 3)

def tritMap (ω : FP) : FP := (ω - ω ^ 2) / (ς - ς ^ 2)

theorem ς_sum : ς ^ 2 + ς + 1 = 0 := by decide +kernel
theorem ς_sq_ne_one : ς ^ 2 ≠ 1 := by decide +kernel
theorem ς_sq_ne : ς ^ 2 ≠ ς := by decide +kernel

theorem tritOf_eq (a a2 y : FP) :
    tritOf a a2 y = (a * (y ^ cubeE)⁻¹ - a2 * ((y ^ cubeE)⁻¹) ^ 2) / (ς - ς ^ 2) := by
  unfold tritOf
  rw [Field.zpow_neg, Field.zpow_neg, Field.zpow_natCast, Field.zpow_natCast, Nat.mul_comm 2,
    pow_mul', Semiring.pow_two (y ^ cubeE), Field.inv_mul, Semiring.pow_two (y ^ cubeE)⁻¹]

theorem trit_eq (a : FP) : trit a = tritMap (a * ((a ^ 3) ^ cubeE)⁻¹) := by
  unfold trit tritMap
  rw [tritOf_eq]
  generalize ((a ^ 3) ^ cubeE)⁻¹ = w
  congr 1
  grind

theorem tritMap_roots : tritMap 1 = 0 ∧ tritMap ς = 1 ∧ tritMap (ς ^ 2) = -1 := by decide +kernel

theorem cube_roots_of_unity {ω : FP} (h : ω ^ 3 = 1) : ω = 1 ∨ ω = ς ∨ ω = ς ^ 2 := by
  have hs := ς_sum
  have e : (ω - 1) * ((ω - ς) * (ω - ς ^ 2)) = 0 := by
    generalize ς = s at *
    grind
  rcases Field.of_mul_eq_zero e with h1 | h1
  · left; grind
  · rcases Field.of_mul_eq_zero h1 with h2 | h2
    · right; left; grind
    · right; right; grind

theorem CubeTest.ne_zero {y : FP} (h : CubeTest y) : y ≠ 0 := by
  intro e
  unfold CubeTest at h
  rw [e, show (𝐏ₙ - 1) / 3 = 5492190085119 + 1 by decide, Semiring.pow_succ, Semiring.mul_zero] at h
  exact Field.zero_ne_one h

theorem CubeTest.root {y : FP} (h : CubeTest y) : (y ^ cubeE) ^ 3 = y := by
  unfold CubeTest at h
  rw [← pow_mul', Nat.mul_comm, cubeE_spec.1, Semiring.pow_add, pow_mul', h, Semiring.one_pow,
    Semiring.mul_one, Semiring.pow_one]

theorem cubeTest_cube {a : FP} (ha : a ≠ 0) : CubeTest (a ^ 3) := by
  unfold CubeTest
  rw [← pow_mul', cubeE_spec.2]
  exact FP.fermat ha

theorem omega_cube {a : FP} (ha : a ≠ 0) : (a * (a ^ 3) ^ (-((cubeE : Nat) : Int))) ^ 3 = 1 := by
  rw [Field.zpow_neg, Field.zpow_natCast]
  have h := (cubeTest_cube ha).root
  have hw : (a ^ 3) ^ cubeE ≠ 0 := by
    intro e; rw [e] at h; exact (cubeTest_cube ha).ne_zero (by rw [← h]; grind)
  generalize (a ^ 3) ^ cubeE = w at *
  grind

theorem trit_mem {a : FP} (ha : a ≠ 0) : trit a = 0 ∨ trit a = 1 ∨ trit a = -1 := by
  have h := omega_cube ha
  rw [Field.zpow_neg, Field.zpow_natCast] at h
  rw [trit_eq]
  rcases cube_roots_of_unity h with e | e | e <;> rw [e]
  · exact Or.inl tritMap_roots.1
  · exact Or.inr (Or.inl tritMap_roots.2.1)
  · exact Or.inr (Or.inr tritMap_roots.2.2)

theorem trit_fibre {y : FP} (h : CubeTest y) :
    (∀ a, a ^ 3 = y ↔ a = y ^ cubeE ∨ a = y ^ cubeE * ς ∨ a = y ^ cubeE * ς ^ 2) ∧
    y ^ cubeE ≠ y ^ cubeE * ς ∧ y ^ cubeE ≠ y ^ cubeE * ς ^ 2 ∧ y ^ cubeE * ς ≠ y ^ cubeE * ς ^ 2 ∧
    trit (y ^ cubeE) = 0 ∧ trit (y ^ cubeE * ς) = 1 ∧ trit (y ^ cubeE * ς ^ 2) = -1 := by
  have hr := h.root
  have hy := h.ne_zero
  have hw : y ^ cubeE ≠ 0 := by intro e; rw [e] at hr; exact hy (by rw [← hr]; grind)
  have c1 := ς_cube
  have n1 := ς_ne_one
  have n2 := ς_sq_ne_one
  have n3 := ς_sq_ne
  have t0 : (y ^ cubeE * ς) ^ 3 = y := by
    generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  have t1 : (y ^ cubeE * ς ^ 2) ^ 3 = y := by
    generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  refine ⟨fun a => ⟨fun ha => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (a * (y ^ cubeE)⁻¹) ^ 3 = 1 := by generalize y ^ cubeE = w at *; grind
    rcases cube_roots_of_unity this with e | e | e
    · left; generalize y ^ cubeE = w at *; grind
    · right; left; generalize y ^ cubeE = w at *; generalize ς = s at *; grind
    · right; right; generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  · intro h'
    rcases h' with e | e | e <;> rw [e]
    · exact hr
    · exact t0
    · exact t1
  · generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  · generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  · generalize y ^ cubeE = w at *; generalize ς = s at *; grind
  · rw [trit_eq, hr, Field.mul_inv_cancel hw]; exact tritMap_roots.1
  · rw [trit_eq, t0, show y ^ cubeE * ς * (y ^ cubeE)⁻¹ = ς by generalize y ^ cubeE = w at *; grind]
    exact tritMap_roots.2.1
  · rw [trit_eq, t1, show y ^ cubeE * ς ^ 2 * (y ^ cubeE)⁻¹ = ς ^ 2 by
      generalize y ^ cubeE = w at *; generalize ς = s at *; grind]
    exact tritMap_roots.2.2

theorem trit_sound {a a2 y : FP} (h1 : a * a = a2) (h2 : a * a2 = y) (hy : y ≠ 0) :
    a ≠ 0 ∧ CubeTest y ∧ tritOf a a2 y = trit a ∧
    (tritOf a a2 y = 0 ∨ tritOf a a2 y = 1 ∨ tritOf a a2 y = -1) := by
  have ha : a ≠ 0 := by intro e; apply hy; rw [← h2, e]; grind
  have e2 : a2 = a ^ 2 := by grind
  have e3 : y = a ^ 3 := by grind
  have : tritOf a a2 y = trit a := by rw [e3, e2]; rfl
  exact ⟨ha, e3 ▸ cubeTest_cube ha, this, this ▸ trit_mem ha⟩

/-- y is a nonzero square. -/
def NzSquare (y : FP) : Prop := y ≠ 0 ∧ ∃ a, a * a = y

/-- ϱ < P/2 is the root of y. -/
def IsRoot (y ρ : FP) : Prop := ρ * ρ = y ∧ 2 * ρ.val < 𝐏ₙ

theorem sq_eq_sq {F : Type _} [Field F] {a b : F} (h : a * a = b * b) : a = b ∨ a = -b := by
  have e : (a - b) * (a + b) = 0 := by grind
  rcases Field.of_mul_eq_zero e with h1 | h1
  · left; grind
  · right; grind

theorem root_exists_unique {y : FP} (h : NzSquare y) :
    (∃ ρ, IsRoot y ρ) ∧ ∀ ρ ρ', IsRoot y ρ → IsRoot y ρ' → ρ = ρ' := by
  obtain ⟨hy, a, ha⟩ := h
  constructor
  · by_cases c : 2 * a.val < 𝐏ₙ
    · exact ⟨a, ha, c⟩
    · refine ⟨-a, by grind, ?_⟩
      have := a.val_lt
      rw [ZP.val_neg]; omega
  · intro ρ ρ' ⟨e1, l1⟩ ⟨e2, l2⟩
    rcases sq_eq_sq (e1.trans e2.symm) with e | e
    · exact e
    · exfalso
      have h0 : ρ'.val ≠ 0 := fun z => hy (by rw [← e2, ZP.val_eq_zero_iff.1 z]; grind)
      have := congrArg ZP.val e
      rw [ZP.val_neg] at this
      omega

theorem sign_sound {F : Type _} [Field F] {a y ρ : F} (h1 : a * a = y) (hρ : ρ * ρ = y) (hy : y ≠ 0) :
    a / ρ = 1 ∨ a / ρ = -1 := by
  have h0 : ρ ≠ 0 := by intro e; apply hy; rw [← hρ, e]; grind
  rcases sq_eq_sq (h1.trans hρ.symm) with e | e
  · left; grind
  · right; grind

theorem bit_of_sign : ((1 + 1) / 2 : FP) = 1 ∧ ((1 + -1) / 2 : FP) = 0 := by decide +kernel

theorem bit_sound {a y ρ : FP} (h1 : a * a = y) (hρ : IsRoot y ρ) (hy : y ≠ 0) :
    (1 + a / ρ) / 2 = 0 ∨ (1 + a / ρ) / 2 = 1 := by
  rcases sign_sound h1 hρ.1 hy with e | e <;> rw [e]
  · exact Or.inr bit_of_sign.1
  · exact Or.inl bit_of_sign.2

open Classical in
/-- The rule for the root as a function. -/
noncomputable def lowRoot (y : FP) : FP := if h : ∃ ρ, IsRoot y ρ then choose h else 0

theorem lowRoot_spec {y : FP} (h : NzSquare y) : IsRoot y (lowRoot y) := by
  have e := (root_exists_unique h).1
  unfold lowRoot; rw [dif_pos e]; exact Classical.choose_spec e

end Sig
