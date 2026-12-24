import LatticeFold.Rounds
/-! The constants for any number of rounds, and the round-by-round property of batching and two sumcheck rounds. -/
open Finset
noncomputable section
namespace LatticeFold
open Classical

/-- For r = R − 1 ≥ 1 earlier rounds and k ≥ 1 columns, with s = max(1, r/3), η = 1/(2560ks), aτ₀ = b/256 and
β₀ = b/(768s), the bound of the general form is at most 0.88b. Each minimum of the page is a pair of inequalities. -/
theorem any_rounds {r k : ℕ} (r0 : 1 ≤ r) (k0 : 1 ≤ k) {b s Ah Az CR α φ : ℝ} (b0 : 0 < b) (hs : s = max 1 (r / 3 : ℝ))
    (h0 : 0 ≤ Ah) (h1 : Ah ≤ b / 2 ^ 12) (h2 : r.choose 2 * Ah ≤ 3 * (b / 2 ^ 12)) (hz : Az ≤ b / 2 ^ 10 / s)
    (c0 : 0 ≤ CR) (c1 : CR ≤ b / 2 ^ 15 / s) (c2 : (k - 1 : ℕ) * CR ≤ 10 * (b / 2 ^ 15 / s)) (a0 : 0 ≤ α)
    (a1 : α ≤ b / 2 ^ 9 / s) (f0 : 0 ≤ φ) (f1 : φ ^ 2 ≤ b / 64 / s) :
    bound r k (b / (2560 * k * s)) (b / 256 + r * (b / (768 * s))) Ah Az CR α φ ≤ 0.88 * b :=
  rounds_core r0 k0 b0 hs h0 h1 h2 hz c0 c1 c2 a0 a1 f0 f1

/-- The sets S.Bad have the three properties that Proto asks of its bad sets, with ε_j = D_j/(|F||G|). -/
theorem sumcheck_rounds {F St Msg Wt Val G R1 R2 R3 : Type} [Field F] [Fintype F] [Fintype Val] [Fintype G] [Fintype R1]
    [Fintype R2] [Fintype R3] {l D1 D2 D3 : ℕ} (S : Sumcheck F St Msg Wt Val G R1 R2 R3 l D1 D2 D3) :
    (∀ j x M M' ρ ρ' W, (∀ i ≤ j.castSucc, M i = M' i) → (∀ i < j, ρ i = ρ' i) → S.Bad j x M ρ W = S.Bad j x M' ρ' W) ∧
    (∀ j x M ρ W, ¬ S.Wit x (M 0) W →
      ((S.Bad j x M ρ W).card : ℝ) ≤ (![D1, D2, D3] j : ℕ) / Fintype.card F / Fintype.card G * Fintype.card Val) ∧
    ∀ x M ρ W, S.Vis x M ρ → S.Eqs x M ρ W → ∃ j, ρ j ∈ S.Bad j x M ρ W :=
  ⟨S.past, S.sparse, S.lucky⟩

/-- An instance. The honest messages pass, and for a non-witness the first bad set is one point, which attains the
density and lets the false claim pass. -/
theorem sumcheck_instance {F G : Type} [Field F] [Fintype F] [Fintype G] (g : G) :
    (∀ ρ : Fin 3 → G × F × Unit, (∀ j, (ρ j).1 = g) → (zeroCheck F G g).Vis () 0 ρ ∧ (zeroCheck F G g).Eqs () 0 ρ 0) ∧
    ∀ W : F, W ≠ 0 → (∀ M ρ, (zeroCheck F G g).Bad 0 () M ρ W = {(g, 0, ())}) ∧
      (zeroCheck F G g).Vis () ![0, 0, 0, W] (fun _ => (g, 0, ())) ∧
      (zeroCheck F G g).Eqs () ![0, 0, 0, W] (fun _ => (g, 0, ())) W := by
  refine ⟨fun ρ h => ⟨⟨⟨h 0, h 1, h 2⟩, ?_⟩, rfl⟩, fun W h => ⟨fun M ρ => ?_, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, rfl⟩⟩
  · simp [zeroCheck]
  · ext ⟨a, b, c⟩; simp [Sumcheck.Bad, zeroCheck, h]
  · simp [zeroCheck]
end LatticeFold
