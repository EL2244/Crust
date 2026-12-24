import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemChain
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopBill
/-! # The fees of the solver against ML-KEM as linear forms, and what a table must cover -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Common Cost
open MoulinMajority.Counted (Caps Prices bits Forgery.steps)
open MoulinMajority.Counted.Programs (lift Lin.at Price.at Price.on Prices4.at Fees.up)
open MoulinMajority.Counted.Forgery (far)
variable {G : Setup} {k : Kit G} {x : Caps} {y : Prices} {η : ℕ} {c c' : ℕ → ℕ}

/-- A form in the price π, the fee t for a call of a hash, the price g of a permutation and the price ζ of a call of the game. -/
structure Rate where (l : MoulinMajority.Counted.Programs.Lin) (z : ℕ)
structure Rates where (move «show» sec ora : Rate)
def Rate.add (f : Rate) (a b t g z : ℕ) : Rate := ⟨⟨f.l.a + a, f.l.b + b, f.l.t + t, f.l.z + g⟩, f.z + z⟩
def nought : Rate := ⟨⟨0, 0, 0, 0⟩, 0⟩
def Rates.one (f : Rates) (p : Price) : Rate :=
  ⟨p.on ⟨f.move.l, f.show.l, f.sec.l, f.ora.l⟩, p.move * f.move.z + p.show * f.show.z + p.sec * f.sec.z + p.ora * f.ora.z⟩
def Rates.all (f : Rates) (p : Prices4) (a : ℕ) : Rates :=
  ⟨(f.one p.move).add a 0 0 0 0, (f.one p.show).add a 0 0 0 0, (f.one p.sec).add a 0 0 0 0, (f.one p.ora).add a 0 0 0 0⟩
def gameL : Rates := ⟨nought.add (2 ^ 15) 0 0 0 1, nought, nought.add (2 ^ 35) 0 0 (2 ^ 20) 0, nought.add (2 ^ 30) 32 1 0 0⟩
def safeL' : Rates := let f := gameL.all ringPrices lift; ⟨f.move.add (2 ^ 29) 8 0 0 0, nought, f.sec.add (2 ^ 15) 0 0 0 0, gameL.ora⟩
def coreL' : Rates := let f := safeL'.all safePrices lift
  ⟨nought.add (2 ^ 29 + 2 ^ 14) 16 1 0 0, f.show.add (2 ^ 39) 0 0 0 0, f.sec.add (2 ^ 32) 0 0 0 0, f.ora.add (2 ^ 30) 32 0 0 0⟩
def wireL' : Rates := (coreL'.all corePrices lift).all vaultPrices 0
section
variable (π t g ζ : ℕ)
def Rate.at (f : Rate) : ℕ := f.l.at π t g + f.z * ζ
def Rates.at (f : Rates) : Fees := ⟨f.move.at π t g ζ, f.show.at π t g ζ, f.sec.at π t g ζ, f.ora.at π t g ζ⟩
theorem add_at (f : Rate) (a b u v z : ℕ) : (f.add a b u v z).at π t g ζ = f.at π t g ζ + a + b * π + u * t + v * g + z * ζ := by
  simp only [Rate.add, Rate.at, Lin.at]; ring
theorem one_at (f : Rates) (p : Price) : (f.one p).at π t g ζ = p.at π (f.at π t g ζ) := by
  simp only [Rates.one, Rates.at, Rate.at, Lin.at, Price.on, Price.at]; ring
theorem fees : gameL.at π t g ζ = gameFees π g t ζ ∧ wireL'.at π t g ζ = wireFees π g t ζ := by
  have z : nought.at π t g ζ = 0 := by simp [nought, Rate.at, Lin.at]
  have all (f : Rates) (p : Prices4) : (f.all p lift).at π t g ζ = (p.at π (f.at π t g ζ)).up ∧ (f.all p 0).at π t g ζ = p.at π (f.at π t g ζ) := by
    constructor <;> simp only [Rates.all, Rates.at, add_at, one_at, Nat.zero_mul, Nat.add_zero] <;> rfl
  have a : gameL.at π t g ζ = gameFees π g t ζ := by simp only [gameL, Rates.at, add_at, z, gameFees]; congr 1 <;> omega
  have b : safeL'.at π t g ζ = underSafe π g t ζ := by
    rw [underSafe, ringFees, ← a, ← (all ..).1]; simp only [safeL', gameL, Rates.at, add_at, z]; congr 1 <;> omega
  have d : coreL'.at π t g ζ = underCore π g t ζ := by
    rw [underCore, safeFees, ← b, ← (all ..).1]; simp only [coreL', Rates.at, add_at, z]; congr 1 <;> omega
  exact ⟨a, by rw [wireL', (all ..).2, (all ..).1, d]; rfl⟩
end
def seatL : Rate := let f := wireL'.one seatPrice; let f' := gameL.one ringSeat; f.add f'.l.a f'.l.b f'.l.t f'.l.z f'.z
def moveL : Rate := (wireL'.one wirePrice).add (2 ^ 21) 1 0 0 0
/-- The table pays the length s, the replies, the start, the parties, the moves, the places and the queries. -/
def Covers (c' c : ℕ → ℕ) : Prop := 49 * 2 ^ 29 ≤ c 0 ∧ (5 * 2 ^ 76 ≤ c 1 ∧ 5 * 2 ^ 37 ≤ c 2 ∧ 2 ^ 18 ≤ c 3 ∧ 2 ^ 38 ≤ c 7) ∧
  Under c 8 (seatL.add (2 ^ 18) 1 0 0 0).l ∧ Under c 16 seatL.l ∧ Under c 24 moveL.l ∧ Under c 40 (wireL'.one placePrice).l ∧
  (moveL.z ≤ c 34 ∧ seatL.z ≤ c 34 ∧ seatL.z ≤ c 35 ∧ (wireL'.one placePrice).z = 0) ∧
  (∀ j < 5, c' (48 + 16 * j) + 14 ≤ c (48 + 16 * j) ∧ c' (49 + 16 * j) = c (49 + 16 * j) ∧ c' (50 + 16 * j) = c (50 + 16 * j)) ∧
  logSteps 0 0 + 400 ≤ c 128 ∧ logSteps 0 1 - logSteps 0 0 ≤ c 129 ∧ logSteps 1 0 - logSteps 0 0 ≤ c 130
theorem Covers.steps (h : Covers c' c) {j : ℕ} (hj : j < 5) (ℓ : ℕ) : Forgery.steps y c' j ℓ + 14 ≤ Forgery.steps y c j ℓ := by
  have := h.2.2.2.2.2.2.2.1 j hj; simp only [Forgery.steps, this.2]; omega
theorem Covers.logs (h : Covers c' c) (ℓ : ℕ) : logSteps y.g ℓ + 400 ≤ Forgery.steps y c 5 ℓ := by
  obtain ⟨a, b, d⟩ := h.2.2.2.2.2.2.2.2
  have := Nat.mul_le_mul_right ℓ b; have := Nat.mul_le_mul_left y.g d
  simp only [Forgery.steps, logSteps, Nat.mul_add y.g, Nat.reduceMul, Nat.reduceAdd] at *; omega
theorem Covers.total (h : Covers c' c) (n ℓ : ℕ) : let π := price x y η; let t := far (bits x) y.g
    startBill π y.g t y.ζ G + 2 ^ 17 + 1 + 2 ^ 16 + (x.M * (moveBill k π y.g t y.ζ + 40 + x.B) + n * (logSteps y.g ℓ + 400)) + (2 ^ 11 + x.B + 2) ≤
      Counted.Kem.spent k x y η c n ℓ := by
  intro π t
  have l := Nat.mul_le_mul_left n (h.logs (y := y) ℓ)
  obtain ⟨-, -, h₁, h₂, h₃, h₄, ⟨z₁, z₂, z₃, z₄⟩, -⟩ := h
  have b₁ : Lin.at _ π t _ ≤ Counted.bill x y η c 8 := h₁.le; have b₂ : Lin.at _ π t _ ≤ Counted.bill x y η c 16 := h₂.le
  have b₃ : Lin.at _ π t _ ≤ Counted.bill x y η c 24 := h₃.le; have b₄ : Lin.at _ π t _ ≤ Counted.bill x y η c 40 := h₄.le
  have e : x.B ≤ π := by simp only [π, price, Adaptive.Code.price, MoulinMajority.Counted.bits]; omega
  obtain ⟨f₁, f₂⟩ := fees π t y.g y.ζ
  have s : seatL.at π t y.g y.ζ = seatPrice.at π (wireFees π y.g t y.ζ) + ringSeat.at π (gameFees π y.g t y.ζ) := by
    rw [seatL, add_at, one_at, f₂, ← f₁, ← one_at _ _ _ _ gameL]; simp only [Rate.at, Lin.at]; omega
  have s' := add_at π t y.g y.ζ seatL (2 ^ 18) 1 0 0 0
  have m := add_at π t y.g y.ζ (wireL'.one wirePrice) (2 ^ 21) 1 0 0 0
  have q := one_at π t y.g y.ζ wireL' placePrice
  rw [one_at, f₂, ← moveL] at m
  rw [f₂, Rate.at, z₄, Nat.zero_mul, Nat.add_zero] at q
  rw [startBill, moveBill, ← s, ← q, Nat.mul_succ, Nat.mul_comm _ G.n]
  simp only [Rate.at, show (seatL.add (2 ^ 18) 1 0 0 0).z = seatL.z from rfl] at s' m ⊢
  have := Nat.mul_le_mul_right y.ζ z₁; have := Nat.mul_le_mul_right y.ζ z₂
  have := Nat.mul_le_mul_left (Counted.width k) b₄
  have := Nat.mul_le_mul_left x.M (show wirePrice.at π (wireFees π y.g t y.ζ) + Counted.width k * Lin.at (wireL'.one placePrice).l π t y.g + lift + 84 + 40 + x.B ≤
    Counted.bill x y η c 24 + Counted.width k * Counted.bill x y η c 40 + c 34 * y.ζ by rw [lift]; omega)
  have := Nat.mul_le_mul_left G.n (add_le_add b₂ (Nat.mul_le_mul_right y.ζ z₃))
  simp only [Counted.Kem.spent, Counted.spent, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc] at *
  omega
end MoulinMajority.Adaptive.OnBytes.Code.Solver
