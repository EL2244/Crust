import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.Proof.Coordinator.TopLend
import MoulinMajority.Counted.Proof.Coordinator.TopMain
import MoulinMajority.Counted.Proof.Programs.TopJoin
open MoulinMajority.Counted.Combined MoulinMajority.Counted.Forgery
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Cheaters
open MoulinMajority.Counted.Programs MoulinMajority
variable {c : ℕ → ℕ} {K β π : ℕ}

def spare : ℕ := 2 ^ 20 + 2 ^ 30
def rest (K : ℕ) : ℕ := (2 ^ 28 + 8 * K) / 1088 + 301
def second (lat : Bool) (y : Prices) : ℕ := if lat then near y.g else y.ζ
def Below' (lat : Bool) (K e : ℕ) (l : Lin) (c : ℕ → ℕ) (i : ℕ) : Prop := l.a + l.b * (K + 2) ≤ c i ∧ l.b ≤ c (i + 1) ∧
  l.b * e ≤ c (i + 2) ∧ l.b ≤ c (i + 3) ∧ l.t * rest K + (if lat then l.z * (2 ^ 18 + 400) else 0) ≤ c (i + 4) ∧
  (if lat then 0 else l.z) ≤ c (i + 5) ∧ l.b + 1 ≤ c 40 ∧ 8 * l.t ≤ c 41
theorem far_le (B K g : ℕ) : Forgery.far (B + K) g ≤ g * rest K + 8 * g * (B / 1088 + 1) := by
  have : big (B + K) / 1088 + 300 ≤ rest K + 8 * (B / 1088 + 1) := by simp only [big, rest]; omega
  refine (Nat.mul_le_mul_left g this).trans (le_of_eq ?_); ring
theorem Below'.le {lat : Bool} {e : ℕ} {l : Lin} {i} (h : Below' lat K e l c i) (x : Caps) (y : Prices)
    (hπ : π ≤ x.B + K + y.γ + y.σ + y.κ * e + 2) :
    l.at π (Forgery.far (x.B + K) y.g) (second lat y) ≤ priced y.toPrices c i + l.b * x.B + c 41 * y.g * (x.B / 1088 + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, h6⟩ := h
  have a0 := Nat.mul_le_mul_left l.b hπ
  have a1 := Nat.mul_le_mul_right y.σ h1; have a2 := Nat.mul_le_mul_right y.κ h2; have a3 := Nat.mul_le_mul_right y.γ h3
  have a4 := Nat.mul_le_mul_right y.g h4; have a5 := Nat.mul_le_mul_right y.ζ h5
  have a6 := Nat.mul_le_mul_right (y.g * (x.B / 1088 + 1)) h6
  have a7 := Nat.mul_le_mul_left l.t (far_le x.B K y.g)
  have e0 : l.b * (x.B + K + y.γ + y.σ + y.κ * e + 2) = l.b * (K + 2) + l.b * y.σ + l.b * e * y.κ + l.b * y.γ + l.b * x.B := by ring
  have e1 : l.t * (y.g * rest K + 8 * y.g * (x.B / 1088 + 1)) = l.t * rest K * y.g + 8 * l.t * (y.g * (x.B / 1088 + 1)) := by ring
  have e2 : l.z * second lat y = (if lat then l.z * (2 ^ 18 + 400) else 0) * y.g + (if lat then 0 else l.z) * y.ζ := by
    cases lat <;> simp only [second, near, if_true, if_false, Bool.false_eq_true] <;> ring
  rw [Lin.at, e2, priced, Nat.mul_assoc (c 41)]
  rw [e0] at a0; rw [e1] at a7; rw [Nat.add_mul] at a4
  omega
def Covers (lat : Bool) (K e : ℕ) (c : ℕ → ℕ) (size : ℕ) (once seat move : Lin) (q s r : ℕ) : Prop := size ≤ c 0 ∧ 2 ^ 48 ≤ c 1 ∧
  2 ^ 18 ≤ c 2 ∧ 4 ≤ c 6 ∧ Below' lat K e (once.add r r) c 8 ∧ Below' lat K e seat c 16 ∧ Below' lat K e (move.add (q * K * K + r) r) c 32 ∧
  move.b + r + 1 + q * 2 * K ≤ c 40 ∧ q ≤ c 42 ∧ s ≤ c 43 ∧ r * 2 ^ 26 ≤ c 44
instance {lat e} {l : Lin} {c i} : Decidable (Below' lat K e l c i) := by unfold Below'; infer_instance
instance {lat e c size once seat move q s r} : Decidable (Covers lat K e c size once seat move q s r) := by unfold Covers; infer_instance
theorem sum_le {O S V T U B r w p₈ p₁₆ p₃₂ : ℕ} (n M : ℕ) (a1 : O + r + B ≤ p₈ + w) (a2 : S ≤ p₁₆ + w) (a3 : V + r + B ≤ p₃₂ + w)
    (a4 : T ≤ U + r) : O + B + n * S + M * (V + B) + (M + 1) * T ≤ p₈ + n * p₁₆ + (M + 1) * p₃₂ + (n + M + 1) * w + (M + 1) * U := by
  have b2 := Nat.mul_le_mul_left n a2; have b3 := Nat.mul_le_mul_left M a3; have b4 := Nat.mul_le_mul_left (M + 1) a4
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at *; omega
theorem Covers.own {lat e size once seat move q s r} (h : Covers lat K e c size once seat move q s r) (G : Setup) (x : Caps)
    (y : Prices) (hπ : π ≤ x.B + K + y.γ + y.σ + y.κ * e + 2) (hB : x.B ≤ π) : let g := Forgery.far (x.B + K) y.g; let ζ := second lat y
    once.at π g ζ + x.B + G.n * seat.at π g ζ + x.M * (move.at π g ζ + q * (x.B + K) * (x.B + K) + x.B) +
      (x.M + 1) * (s * G.n + r * search x y) ≤ Combined.spent x y c G := by
  dsimp only
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have rB := Nat.mul_le_mul_left r hB
  obtain ⟨w, hw⟩ : ∃ w, w = (c 40 + c 42 * x.B) * x.B := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = c 41 * y.g * (x.B / 1088 + 1) := ⟨_, rfl⟩
  have e' : w = c 40 * x.B + c 42 * (x.B * x.B) := by rw [hw]; ring
  have a1 : once.at π (Forgery.far (x.B + K) y.g) (second lat y) + (r + r * x.B) + x.B ≤ priced y.toPrices c 8 + (w + o) := by
    have u := h1.le x y hπ; have v := Nat.mul_le_mul_right x.B h1.2.2.2.2.2.2.1
    rw [Lin.add_at, ← ho] at u
    simp only [Lin.add, Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.zero_mul] at u v; omega
  have a2 : seat.at π (Forgery.far (x.B + K) y.g) (second lat y) ≤ priced y.toPrices c 16 + (w + o) := by
    have u := h2.le x y hπ; have v := Nat.mul_le_mul_right x.B h2.2.2.2.2.2.2.1
    rw [← ho] at u
    simp only [Nat.add_mul, Nat.one_mul] at u v; omega
  have a3 : move.at π (Forgery.far (x.B + K) y.g) (second lat y) + q * (x.B + K) * (x.B + K) + (r + r * x.B) + x.B ≤
      priced y.toPrices c 32 + (w + o) := by
    have u := h3.le x y hπ; have v := Nat.mul_le_mul_right x.B h4; have v' := Nat.mul_le_mul_right (x.B * x.B) h5
    have b : q * (x.B + K) * (x.B + K) = q * K * K + q * 2 * K * x.B + q * (x.B * x.B) := by ring
    rw [Lin.add_at, ← ho] at u
    simp only [Lin.add, Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.zero_mul] at u v
    rw [b]; omega
  have a4 : s * G.n + r * search x y ≤ c 43 * G.n + (c 44 + c 45 * x.B) * y.ψ + (r + r * x.B) := by
    have := Nat.mul_le_mul_right G.n h6; have := Nat.mul_le_mul_right y.ψ h7
    have b : r * search x y = r * 2 ^ 26 * y.ψ + r * x.B + r := by simp only [search]; ring
    rw [b, Nat.add_mul]; omega
  have := sum_le G.n x.M a1 a2 a3 a4
  rw [Combined.spent, ownSteps, Counted.ownSteps, ← hw, ← ho]
  rw [Nat.mul_add (G.n + x.M + 1)] at this; omega

theorem Covers.top {lat size once seat move q s r} (h : Covers lat spare kemBits c size once seat move q s r) (G : Setup)
    (x : Caps) (y : Prices) : let g := Forgery.far (bits x) y.g; let ζ := second lat y
    once.at (price x y) g ζ + x.B + G.n * seat.at (price x y) g ζ + x.M * (move.at (price x y) g ζ + q * bits x * bits x + x.B) +
      (x.M + 1) * (s * G.n + r * search x y) ≤ Combined.spent x y c G := by
  rw [show bits x = x.B + spare from Nat.add_assoc ..]
  exact h.own G x y (price_le x y) (by have := base_le x y.toPrices; simp only [price, Counted.bits] at *; omega)

theorem at_le (p : Price) (π : ℕ) {φ ψ : Fees} {Q m₁ m₂ m₃ m₄ : ℕ} (h₁ : φ.move ≤ ψ.move + m₁ * Q) (h₂ : φ.show ≤ ψ.show + m₂ * Q)
    (h₃ : φ.sec ≤ ψ.sec + m₃ * Q) (h₄ : φ.ora ≤ ψ.ora + m₄ * Q) :
    p.at π φ ≤ p.at π ψ + (p.move * m₁ + p.show * m₂ + p.sec * m₃ + p.ora * m₄) * Q := by
  have := Nat.mul_le_mul_left p.move h₁; have := Nat.mul_le_mul_left p.show h₂
  have := Nat.mul_le_mul_left p.sec h₃; have := Nat.mul_le_mul_left p.ora h₄
  simp only [Price.at, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *; omega
namespace Above
variable (P : Above)
def times : ℕ := P.hub.move * P.gate.move.move + P.hub.show * P.gate.show.move + P.hub.sec * P.gate.sec.move + P.hub.ora * P.gate.ora.move
end Above
end MoulinMajority.Counted.Cheaters
