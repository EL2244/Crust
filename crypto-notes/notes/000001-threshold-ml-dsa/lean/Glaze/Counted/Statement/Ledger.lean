import Glaze.Centred.Statement.List
/-! # Glaze, joined and counted: the charge of a challenge

Rule (N2) and Lemma 3 (b) of proofs/glaze-set-counts.md, which rule (C2) and Lemma B1 (b) of proofs/glaze-counted.md read. The claims hold for both formats. No
party or adversary is in this file. -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open JointTest Finset

/-- The weight `τ` of a challenge, `100 θ` for the test on admissible challenges, and the peak `P`, on ML-DSA-65 and on ML-DSA-87. -/
def formats : List (ℕ × ℕ × ℕ) := [(49, 4476, 556), (60, 5490, 682)]
/-- An admissible challenge. On ML-DSA-65 this is `Fit`. -/
def Admissible (τ θ : ℕ) (c : Chal) : Prop :=
  ∑ k, c k ^ 2 = τ ∧ 10 ^ 4 * (∑ t, polyMul c (conjugate c) t ^ 2 - τ ^ 2) ≤ θ ^ 2 ∧ ∀ k, |c k| ≤ 1
/-- `|c(ζ)|²` at the root `ζ = e^(i π (2 j + 1)/256)`. -/
def power (c : Chal) (j : Fin 256) : ℝ := ‖∑ k, (c k : ℂ) * Complex.exp (Real.pi * (2 * j.val + 1) / 256 * Complex.I) ^ k.val‖ ^ 2
/-- **The charge** at place `z`, from the integer values of `c c*` at the roots that KeyCheck forms. -/
def charge (c : Chal) (z : Fin 128) : ℤ := (Row.atRoot (fun t => polyMul c (conjugate c) (t.castLE (by norm_num))) z + 2 ^ 15 + 2 ^ 32 - 1) / 2 ^ 32

/-- **A charge covers its root**, and passes it by under `1 + 2⁻¹⁶`. Each root has the value of one place, and no value passes the peak. -/
def Charges : Prop := ∀ f ∈ formats, ∀ c, Admissible f.1 f.2.1 c →
  (∀ z : Fin 128, let x : ℝ := 2 ^ 16 * power c (z.castLE (by norm_num)); x ≤ charge c z ∧ charge c z < x + 1 + 2⁻¹ ^ 16) ∧
  (∀ j : Fin 256, power c j.rev = power c j ∧ power c j ≤ f.2.2) ∧ ∑ j, power c j = 256 * f.1
/-- **A ledger that passes bounds its challenges**: their values sum to at most `U` at each root, and they number at most `U/τ`. -/
def Bounds : Prop := ∀ f ∈ formats, ∀ (U : ℕ) (l : List Chal), (∀ c ∈ l, Admissible f.1 f.2.1 c) → (∀ z, (l.map (charge · z)).sum ≤ 2 ^ 16 * U) →
  (∀ j, (l.map (power · j)).sum ≤ U) ∧ l.length ≤ U / f.1
/-- **Control.** Admissible challenges exist, and `⌊U/τ⌋ + 1` of them pass `U` at some root, so the ledger refuses the last one. -/
def Overflows : Prop := ∀ f ∈ formats, (∃ c, Admissible f.1 f.2.1 c) ∧ ∀ (U : ℕ) (l : List Chal), (∀ c ∈ l, Admissible f.1 f.2.1 c) → U / f.1 < l.length →
  (∃ j, U < (l.map (power · j)).sum) ∧ ∃ z, 2 ^ 16 * U < (l.map (charge · z)).sum

end Glaze.Game.Joined.Counted
