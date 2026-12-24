import Glaze.Centred.JointTest.Proof.Share.RestsLists
-- A copy of `JointTest.Proof.Share.RestsCode` for lists of rows, files and three widths.
/-! # The remainder in numbers: the program -/
namespace JointTest.Share.Rest
open Finset

abbrev N2 := ℕ × ℕ
def gap (β : N2) : ℕ := (β.1 - β.2) + (β.2 - β.1)
def sg (β : N2) : ℕ := if β.1 < β.2 then 0 else if β.1 = β.2 then 1 else 2
/-- The signs agree, or they are opposite. -/
def Fits (s : Bool) (β β' : N2) : Prop := if s then sg β' = sg β else sg β' + sg β = 2
instance (s β β') : Decidable (Fits s β β') := by unfold Fits; infer_instance
def kind (β β' : N2) : St := (min (gap β) 1, min (gap β) 4, min (gap β') 4, min (gap β % 2 + gap β' % 2) 1)
def fac (β : N2) : ℕ := β.1.factorial * β.2.factorial
/-- The weight of a choice at one root, rounded up. -/
def weight (μ a : ℕ) (β β' : N2) (m : ℕ) (r : N2) : ℕ :=
  (wick μ).getD a 0 * 12 ^ m * ((fac (a, a) + (fac β * fac β' * m.factorial * fac r - 1)) / (fac β * fac β' * m.factorial * fac r))
/-- The pairs of a value and its conjugate, and the rest. -/
def inner (b μ a : ℕ) (β β' r : N2) : ℕ :=
  nsum (fun m => if m ≤ r.2 then weight μ a β β' m (r.1 - m, r.2 - m) <<< (b * (r.1 - m + (r.2 - m))) else 0) (r.1 + 1)
def table (s : Bool) (b μ : ℕ) : Tab :=
  loop (fun a => cond (Nat.beq ((wick μ).getD a 0) 0) id <| loop (fun γ₁ => loop (fun γ₂ => loop (fun β₁ => loop (fun β₂ =>
    put (kind (β₁, β₂) (γ₁ - β₁, γ₂ - β₂)) (if Fits s (β₁, β₂) (γ₁ - β₁, γ₂ - β₂) then
      inner b μ a (β₁, β₂) (γ₁ - β₁, γ₂ - β₂) (a - γ₁, a - γ₂) <<< (b * (21 * (β₁ + β₂) + 441 * (γ₁ - β₁ + (γ₂ - β₂)))) else 0))
    (γ₂ + 1)) (γ₁ + 1)) (a + 1)) (a + 1)) (2 * μ + 1) []
def five (s : Bool) (b : ℕ) (μ : Fin 5 → ℕ) : Tab :=
  join (join (join (join (table s b (μ 0)) (table s b (μ 1))) (table s b (μ 2))) (table s b (μ 3))) (table s b (μ 4))
def accept (o : ℕ) (t : St) : ℕ := if 2 ≤ t.1 ∧ 4 ≤ t.2.1 ∧ 4 ≤ t.2.2.1 ∧ t.2.2.2 = o then 1 else 0
def parts : List ℚ := [1, 0, 0, 0, 1067 / 50, 0, 197 / 5, 0, 7985423 / 500, 0, 4429854 / 25, 0, 285905432853 / 5000, 0, 4757675778443 / 2500, 0,
  28984726711179341 / 50000, 0, 130982002796047478 / 3125, 0, 32414957810605256646343 / 2500000]
def times (o u : ℕ) : ℕ := if o = 1 then 1 else u / 2
def dig (b X j : ℕ) : ℕ := X >>> (b * j) % 2 ^ b
def readTwins (b o X : ℕ) : ℚ := qsum (fun v => if big v = 0 then 0 else qsum (fun u => if big u = 0 then 0 else qsum (fun w =>
  if parts.getD w 0 = 0 then 0 else times o u * big u * big v * parts.getD w 0 * dig b X (w + 21 * u + 441 * v)) 21) 21) 21
def twinsAt (s : Bool) (o b : ℕ) (μ : Fin 5 → ℕ) : ℚ := readTwins b o (tot (accept o) (five s b μ))
def Small (s : Bool) (o b : ℕ) (μ : Fin 5 → ℕ) : Prop := tot (accept o) (five s 0 μ) < 2 ^ b
def single (b μ : ℕ) : ℕ := nsum (fun a => inner b μ a (0, 0) (0, 0) (a, a)) (2 * μ + 1)
def singles (b : ℕ) (μ : Fin 5 → ℕ) : ℕ := single b (μ 0) * single b (μ 1) * single b (μ 2) * single b (μ 3) * single b (μ 4)
/-- What is computed for a kind, with digits of `b` bits. -/
def Checked (b : ℕ) (k : Kind) : Prop := k.μ 0 + k.μ 1 + k.μ 2 + k.μ 3 + k.μ 4 ≤ 5 ∧
  singles 0 k.μ < 2 ^ 96 ∧ qsum (fun w => parts.getD w 0 * dig 96 (singles 96 k.μ) w) 21 ≤ k.all ∧
  (Small true 0 b k.μ ∧ Small true 1 b k.μ ∧ Small false 0 b k.μ ∧ Small false 1 b k.μ) ∧
  twinsAt true 0 b k.μ + twinsAt true 1 b k.μ + (twinsAt false 0 b k.μ + twinsAt false 1 b k.μ) ≤ k.twins
instance (b k) : Decidable (Checked b k) := by unfold Checked Small; infer_instance

end JointTest.Share.Rest
