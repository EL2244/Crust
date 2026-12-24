import Proof.Twin.Fips204
import Spec.Real
import Proof.Twin.Fips202
/-!
# The checks of signing, coefficient by coefficient

The code keeps `w0 = LowBits(w)` and subtracts the integer c·s₂ from it, where Algorithm 7 decomposes w − c·s₂ again.
-/
namespace PQ.Math.Dsa
open PQ.Spec.Dsa

/-- The two values of γ₂. -/
def Gamma (γ : Nat) : Prop := γ = 95232 ∨ γ = 261888

theorem q_cast : ((q : Nat) : Int) = 8380417 := rfl

theorem modPM_cases (m : Int) (α : Nat) :
    (2 * (m % α) ≤ α ∧ modPM m α = m % α) ∨ (α < 2 * (m % α) ∧ modPM m α = m % α - α) := by
  unfold modPM; split <;> omega

theorem modPM_of_small {x y : Int} (h : x % q = y % q) (lo : -4190208 ≤ y) (hi : y ≤ 4190208) : modPM x q = y := by
  have := modPM_cases x q
  rw [q_cast] at *; omega

theorem decompose_congr {γ : Nat} {a b : Int} (h : a % q = b % q) : decompose γ a = decompose γ b := by
  simp only [decompose, h]

theorem decompose_cases (γ : Nat) (r : Int) : let l := modPM (r % q) (2 * γ)
    (r % q - l = q - 1 ∧ highBits γ r = 0 ∧ lowBits γ r = l - 1) ∨
      (r % q - l ≠ q - 1 ∧ highBits γ r = (r % q - l) / (2 * γ : Nat) ∧ lowBits γ r = l) := by
  simp only [highBits, lowBits, decompose]; split <;> simp [*]

theorem decompose_range {γ : Nat} (g : Gamma γ) (r : Int) :
    0 ≤ highBits γ r ∧ highBits γ r * (2 * γ) < q - 1 ∧ -γ ≤ lowBits γ r ∧ lowBits γ r ≤ γ ∧
      (highBits γ r * (2 * γ) + lowBits γ r) % q = r % q ∧ (lowBits γ r = -γ → highBits γ r = 0) := by
  have a := decompose_cases γ r
  have b := modPM_cases (r % q) (2 * γ)
  rw [q_cast] at *
  rcases g with rfl | rfl <;> omega

/-- A characterization of the decomposition. -/
theorem decompose_of {γ : Nat} (g : Gamma γ) {r h l : Int} (h0 : 0 ≤ h) (h1 : h * (2 * γ) < q - 1)
    (l0 : -γ < l ∨ l = -γ ∧ h = 0) (l1 : l ≤ γ) (e : (h * (2 * γ) + l) % q = r % q) : decompose γ r = (h, l) := by
  have a := decompose_range g r
  have : highBits γ r = h ∧ lowBits γ r = l := by
    rw [q_cast] at *
    obtain ⟨k, hk⟩ : ∃ k, h * (2 * γ) + l - (highBits γ r * (2 * γ) + lowBits γ r) = 8380417 * k :=
      ⟨(h * (2 * γ) + l) / 8380417 - (highBits γ r * (2 * γ) + lowBits γ r) / 8380417, by omega⟩
    have : k = -1 ∨ k = 0 ∨ k = 1 := by rcases g with rfl | rfl <;> omega
    clear e
    obtain ⟨a1, a2, a3, a4, -, a6⟩ := a
    rcases g with rfl | rfl <;> rcases this with rfl | rfl | rfl <;> omega
  exact Prod.ext this.1 this.2

/-- Line 23 for r₀: both tests agree, and where they pass the parts of w − e are w₁ and w₀ − e. -/
theorem low_check {γ β : Nat} (g : Gamma γ) (hβ : β ≤ 1000) {w e r : Int} (he : e.natAbs ≤ β) (hr : r % q = (w - e) % q) :
    (γ - β ≤ (modPM (lowBits γ r) q).natAbs ↔ γ - β ≤ (lowBits γ w - e).natAbs) ∧
      ((lowBits γ w - e).natAbs < γ - β → decompose γ r = (highBits γ w, lowBits γ w - e)) := by
  have a := decompose_range g w
  have b := decompose_range g r
  have m : modPM (lowBits γ r) q = lowBits γ r :=
    modPM_of_small rfl (by rcases g with rfl | rfl <;> omega) (by rcases g with rfl | rfl <;> omega)
  have pass : (lowBits γ w - e).natAbs < γ - β → decompose γ r = (highBits γ w, lowBits γ w - e) := fun h =>
    decompose_of g a.1 a.2.1 (by omega) (by omega) (by rw [q_cast] at *; rcases g with rfl | rfl <;> omega)
  refine ⟨?_, pass⟩
  rw [m]
  constructor
  · intro h; refine Nat.le_of_not_lt fun c => ?_
    have : lowBits γ r = lowBits γ w - e := congrArg Prod.snd (pass c)
    omega
  · intro h; refine Nat.le_of_not_lt fun c => ?_
    have : decompose γ w = (highBits γ r, lowBits γ r + e) :=
      decompose_of g b.1 b.2.1 (by omega) (by omega) (by rw [q_cast] at *; rcases g with rfl | rfl <;> omega)
    have : lowBits γ w = lowBits γ r + e := congrArg Prod.snd this
    omega

/-- Line 26, for r with parts (h, l) and t ≡ e = c·t₀. -/
theorem hint_form {γ : Nat} (g : Gamma γ) {r h l t e : Int} (hd : decompose γ r = (h, l)) (hl : l.natAbs < γ)
    (he : e.natAbs < γ) (ht : t % q = e % q) :
    makeHint γ (-t) (r + t) = if l + e > γ ∨ l + e < -γ ∨ (l + e = -γ ∧ h ≠ 0) then 1 else 0 := by
  have a := decompose_range g r
  have b := decompose_range g (r + t)
  have e1 : highBits γ r = h := congrArg Prod.fst hd
  have e2 : lowBits γ r = l := congrArg Prod.snd hd
  rw [e1, e2] at a
  rw [makeHint, show r + t + -t = r by omega, e1]
  by_cases c : l + e > γ ∨ l + e < -γ ∨ (l + e = -γ ∧ h ≠ 0)
  · rw [ite_eq_left c, ite_eq_left]
    intro same; rw [same] at b
    rw [q_cast] at *; rcases g with rfl | rfl <;> omega
  · have : decompose γ (r + t) = (h, l + e) :=
      decompose_of g a.1 a.2.1 (by omega) (by omega) (by rw [q_cast] at *; rcases g with rfl | rfl <;> omega)
    rw [ite_eq_right c, ite_eq_right]
    simpa [highBits] using congrArg Prod.fst this

end PQ.Math.Dsa
