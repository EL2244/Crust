import Graupel.Proof.GPlanHead
import Graupel.Statement.RejectionFit
/-! # Flat Graupel: the noise and the mask bits of one position -/
noncomputable section
namespace Graupel.Flat.Peeking
open Common Graupel.Rejection

/-- The noise modulo `P ^ 4` and the twelve mask bits. -/
abbrev Coins := Fin P4 × ℕ
def coinsOf (b : PlainBlock) (k : Fin 7) : Coins := (modP4 (exponentialNoise b k), maskBits b k)
/-- The mask bits are uniform within `1 ± 2.4 · 10⁻¹⁶`. -/
def NearEven (m : PMF ℕ) : Prop := (∀ r, 2 ^ 12 ≤ r → m r = 0) ∧ ∀ r < 2 ^ 12, |2 ^ 12 * (m r).toReal - 1| ≤ 2.4e-16
/-- The noise, and independent mask bits. -/
def paired (m : PMF ℕ) : PMF Coins := Proof.Plan.heads.bind fun e => m.map (e, ·)
/-- The sum of the noise, the mask and a shift. -/
def opened (x : ℤ) (a : Coins) : Fin P4 := modP4 (a.1.val + mask a.2 + x)

/-- A hidden state fixes the nonces, and the seven positions are independent given it. -/
def Splits : Prop := ∃ (γ : Type) (μ : PMF γ) (n : γ → Fin 7 → Pair) (m : γ → Fin 7 → PMF ℕ), (∀ c k, NearEven (m c k)) ∧
  idealBlock.map (fun b => (nonce b, coinsOf b)) = μ.bind fun c => (each 7 fun k => paired (m c k)).map (n c, ·)
/-- One opened value against a uniform one, at order 4,096. -/
def OneUse : Prop := ∀ m, NearEven m → ∀ x : ℤ,
  renyi 4096 ((paired m).map (opened x)) (unif (Fin P4)) ≤ .ofReal (1 + 4095 * 0.0384 / 2 ^ 60)
end Graupel.Flat.Peeking
