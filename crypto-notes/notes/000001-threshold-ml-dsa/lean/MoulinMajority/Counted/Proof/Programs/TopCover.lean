import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Programs.TopJoin
import MoulinMajority.Counted.Proof.Programs.TopLend
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Nothing)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted (Prices price kemBits)
open MoulinMajority.Counted.Forgery (near far hashTo spent)
variable {G : Setup}

def other (lat : Bool) (y : Prices) : ℕ := if lat then near y.g else y.ζ
def Lin.Under (l : Lin) (lat : Bool) (c : ℕ → ℕ) (i : ℕ) : Prop := l.a + l.b * (2 ^ 20 + 2) ≤ c i ∧ l.b ≤ c (i + 1) ∧
  l.b * kemBits ≤ c (i + 2) ∧ l.b ≤ c (i + 3) ∧ l.t * 2 ^ 18 + (if lat then l.z * (2 ^ 18 + 400) else 0) ≤ c (i + 4) ∧
  (if lat then 0 else l.z) ≤ c (i + 5) ∧ l.b + 1 ≤ c 40 ∧ l.t * 8 ≤ c 41
theorem far_le (x : Caps) (g : ℕ) : far (bits x) g ≤ 2 ^ 18 * g + 8 * (g * (x.B / 1088 + 1)) := by
  have : big (bits x) / 1088 + 300 ≤ 2 ^ 18 + 8 * (x.B / 1088 + 1) := by simp only [big, bits]; omega
  exact (Nat.mul_le_mul_left g this).trans_eq (by ring)
theorem Lin.Under.le {l : Lin} {lat c i} (h : l.Under lat c i) (x : Caps) (y : Prices) :
    l.at (price x y) (far (bits x) y.g) (other lat y) ≤ priced y c i + l.b * x.B + c 41 * y.g * (x.B / 1088 + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, -, h6⟩ := h
  have a1 := Nat.mul_le_mul_right y.σ h1; have a2 := Nat.mul_le_mul_right y.κ h2; have a3 := Nat.mul_le_mul_right y.γ h3
  have a4 := Nat.mul_le_mul_right y.g h4; have a5 := Nat.mul_le_mul_right y.ζ h5
  have a6 := Nat.mul_le_mul_right (y.g * (x.B / 1088 + 1)) h6
  have a7 := Nat.mul_le_mul_left l.t (far_le x y.g)
  have a8 : l.z * other lat y = (if lat then l.z * (2 ^ 18 + 400) else 0) * y.g + (if lat then 0 else l.z) * y.ζ := by
    cases lat <;> simp only [other, near, Bool.false_eq_true, if_false, if_true] <;> ring
  have e : l.at (price x y) (far (bits x) y.g) (other lat y) = l.a + l.b * (2 ^ 20 + 2) + l.b * y.σ + l.b * kemBits * y.κ +
      l.b * y.γ + l.t * far (bits x) y.g + l.z * other lat y + l.b * x.B := by simp only [Lin.at, price, bits]; ring
  rw [e, a8, priced, Nat.mul_assoc (c 41)]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc l.t 8] at a7
  rw [Nat.add_mul] at a4
  omega
def Covers (lat : Bool) (c : ℕ → ℕ) (size : ℕ) (once seat move : Lin) (q : ℕ) : Prop := size ≤ c 0 ∧ 2 ^ 38 ≤ c 1 ∧ 2 ^ 18 ≤ c 2 ∧ 1 ≤ c 3 ∧
  once.Under lat c 8 ∧ seat.Under lat c 16 ∧ (move.add (q * 2 ^ 40) 0).Under lat c 32 ∧ move.b + 1 + q * 2 ^ 21 ≤ c 40 ∧ q ≤ c 42
instance {l : Lin} {lat c i} : Decidable (l.Under lat c i) := by unfold Lin.Under; infer_instance
instance {lat c size once seat move q} : Decidable (Covers lat c size once seat move q) := by unfold Covers; infer_instance
theorem Lin.add_b (l : Lin) (a b : ℕ) : (l.add a b).b = l.b + b := rfl
theorem own_ge {n M a b d A B D w o : ℕ} (h1 : a ≤ A + w) (h2 : b ≤ B + w) (h3 : d ≤ D + w)
    (h : A + n * B + (M + 1) * D + (n + M + 1) * w ≤ o) : a + n * b + M * d ≤ o := by
  have := Nat.mul_le_mul_left n h2; have := Nat.mul_le_mul_left M h3
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at *; omega
theorem bit_ge {b q B c₀ c₂ : ℕ} (h : b + 1 + q * 2 ^ 21 ≤ c₀) (h' : q ≤ c₂) :
    b * B + (q * 2 ^ 21 * B + q * (B * B)) + B ≤ (c₀ + c₂ * B) * B := by
  have := Nat.mul_le_mul_right B h; have := Nat.mul_le_mul_right (B * B) h'
  generalize q * 2 ^ 21 = r at *
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc c₂] at *; omega
theorem Covers.own {lat c size once seat move q} (h : Covers lat c size once seat move q) (G : Setup) (x : Caps) (y : Prices) :
    let g := far (bits x) y.g; let ζ := other lat y
    once.at (price x y) g ζ + x.B + G.n * seat.at (price x y) g ζ +
      x.M * (move.at (price x y) g ζ + q * bits x * bits x + x.B) ≤ spent x y c G := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h5⟩ := h
  dsimp only
  refine own_ge (w := (c 40 + c 42 * x.B) * x.B + c 41 * y.g * (x.B / 1088 + 1)) ?_ ?_ ?_
    (le_of_eq (by rw [Nat.mul_add (G.n + x.M + 1), ← Nat.add_assoc]; rfl))
  · have := h1.le x y; have := bit_ge (q := 0) (B := x.B) (c₂ := c 42) h1.2.2.2.2.2.2.1 (Nat.zero_le _); omega
  · have := h2.le x y; have := bit_ge (q := 0) (B := x.B) (c₂ := c 42) h2.2.2.2.2.2.2.1 (Nat.zero_le _); omega
  · have a := h3.le x y; have := bit_ge (B := x.B) h4 h5
    have b : q * bits x * bits x = q * 2 ^ 40 + (q * 2 ^ 21 * x.B + q * (x.B * x.B)) := by simp only [bits]; ring
    rw [Lin.add_at, Lin.add_b, Nat.add_zero] at a
    have key {m r z p u s B w t v : ℕ} (a : m + r + z ≤ p + u + v) (h : u + s + B ≤ w) (b : t = r + s) : m + t + B ≤ p + (w + v) := by omega
    exact key a this b
theorem bits_ge (x : Caps) : x.B ≤ bits x := Nat.le_add_right ..
theorem lands_top {Q Z : Type} {R : Q → Type} {V : Z → Type} [Data Q] [∀ x, Data (R x)] {E : Library} {f m : ℕ} {e : Z → ℕ × Val}
    {n : (z : Z) → Val → V z} (h : ∀ x : Q, E.toll (.inl (code x)) ≤ f) :
    Lands (ontoPort E (.top R (2 ^ 14) fun _ => f) m e n) (Port.low E R (2 ^ 14) e n)
  | .inl x, _, hc => ⟨hc, fun _ _ => id, (h x).trans (by simp only [ontoPort, Port.top]; omega)⟩
  | .inr _, _, hc => ⟨hc, fun _ _ => id, le_rfl⟩
theorem lands_hash {Z : Type} {V : Z → Type} {E : Library} {b f m : ℕ} {e : Z → ℕ × Val} {n : (z : Z) → Val → V z}
    (h : ∀ y : Bytes, (code y).size ≤ b → E.toll (.inl (code y)) ≤ f) :
    Lands (ontoPort E (hashTo b f) m e n) (Port.low E (fun _ : Bytes => Out) (2 ^ 14) e n)
  | .inl x, _, hc => ⟨hc.1, fun _ _ => id, (h x hc.2).trans (by simp only [ontoPort, hashTo]; omega)⟩
  | .inr _, _, hc => ⟨hc, fun _ _ => id, le_rfl⟩
theorem meets {k : Kit G} {D} {x : Caps} (ok : k.Ok) (e : 1 / 2 ^ 1000 ≤ x.ε) (s : Samples D x.ε)
    (cap : G.n + G.maxRuns + G.maxKeys + G.maxBatches + G.maxReshares + G.maxAttempts + k.m + x.M + x.B < 2 ^ 256) (home : ∀ j, G.committee j < 2 ^ 256) (t : ∀ ρ, G.threshold ρ < 2 ^ 256)
    (len : ∀ s, (k.K.gen s).1.length ≤ 4096 ∧ (k.K.gen s).2.length ≤ 4096) : Meets k D x := ⟨ok, e, s, cap, home, t, len⟩

def hashed : Lins := ⟨.zero, .zero, .zero, ⟨0, 0, 1, 0⟩⟩
end MoulinMajority.Counted.Programs
