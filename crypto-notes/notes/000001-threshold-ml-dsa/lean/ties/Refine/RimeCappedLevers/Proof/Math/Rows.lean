import Refine.RimeCappedLevers.Proof.Math.Names
/-! # Facts on the rows and the stages -/
namespace Refine.RimeCappedLevers
variable {ρ : Row}
/-- Sizes that all rows keep. A further fact P on rows follows by: theorem : ∀ ρ ∈ rows, P ρ := by decide +kernel. -/
structure Row.Sizes (ρ : Row) : Prop where
  (T : 3 ≤ ρ.T ∧ ρ.T ≤ 13)
  (L : 16 ≤ ρ.L ∧ ρ.L ≤ 31)
  (L' : 3 ≤ ρ.L' ∧ ρ.L' ≤ 4)
  (L'' : 27 ≤ ρ.L'' ∧ ρ.L'' ≤ 80)
  (m : 30 ≤ ρ.m ∧ ρ.m ≤ 40)
  (K : 1 ≤ ρ.K ∧ ρ.K ≤ 16)
  (ns : 1 ≤ ρ.ns ∧ ρ.ns ≤ 4)
  (h : ρ.hA ≤ 9 ∧ ρ.hB ≤ 14)
  (b : ρ.b1 < 2 ^ 11 ∧ ρ.bA < ρ.bB ∧ ρ.bB < 2 ^ 16)
  (f : ρ.f1 ≤ 2 ^ 10 ∧ ρ.f2 ≤ 2 ^ 10)
  (nb : 10 ≤ ρ.nb2 ∧ ρ.nb2 ≤ 15 ∧ ρ.nb1 ≤ 18)
  (caps : (¬ (ρ.f1 = 1024 ∧ ρ.f2 = 1024) → 50 * ρ.Q < 2 ^ 31) ∧ ρ.Qa ≤ 2 ^ 44 ∧ ρ.B1 < 2 ^ 39 ∧ ρ.B2 < 2 ^ 45)
  (Q : ρ.Q < 2 ^ 43 ∧ ρ.ns ≤ ρ.K)
  (nc : ρ.nc ≤ 10 ^ 8)
  (steps : ρ.L * ρ.dA = G ∧ ρ.L' * ρ.dB = ρ.dA ∧ ρ.hA * ρ.L' + ρ.hB + 3 ≤ 2 * ρ.L'')
  (len : ρ.lenA ≤ 1824 ∧ ρ.lenB ≤ 192)
  (N : ρ.T ≤ ρ.N ∧ ρ.N ≤ 13)
  (L0 : 8 ≤ ρ.L0 ∧ ρ.L0 ≤ 22 ∧ ρ.L0 * ρ.wide.dA = G)
  (W : 512 ≤ ρ.bW ∧ ρ.bW ≤ ρ.bA ∧ ρ.hW ≤ 9)
  (pick : 1 ≤ ρ.nk ∧ ρ.nk ≤ ρ.ng ∧ ρ.ng ≤ 16)
  (score : ρ.d0 ≤ 8 ∧ ρ.cap ≤ 500 ∧ ρ.S0 < 2 ^ 17)
theorem rows_sizes : ∀ ρ ∈ rows, ρ.Sizes := by
  have : ∀ ρ ∈ rows, (3 ≤ ρ.T ∧ ρ.T ≤ 13) ∧
    (16 ≤ ρ.L ∧ ρ.L ≤ 31) ∧
    (3 ≤ ρ.L' ∧ ρ.L' ≤ 4) ∧
    (27 ≤ ρ.L'' ∧ ρ.L'' ≤ 80) ∧
    (30 ≤ ρ.m ∧ ρ.m ≤ 40) ∧
    (1 ≤ ρ.K ∧ ρ.K ≤ 16) ∧
    (1 ≤ ρ.ns ∧ ρ.ns ≤ 4) ∧
    (ρ.hA ≤ 9 ∧ ρ.hB ≤ 14) ∧
    (ρ.b1 < 2 ^ 11 ∧ ρ.bA < ρ.bB ∧ ρ.bB < 2 ^ 16) ∧
    (ρ.f1 ≤ 2 ^ 10 ∧ ρ.f2 ≤ 2 ^ 10) ∧
    (10 ≤ ρ.nb2 ∧ ρ.nb2 ≤ 15 ∧ ρ.nb1 ≤ 18) ∧
    ((¬ (ρ.f1 = 1024 ∧ ρ.f2 = 1024) → 50 * ρ.Q < 2 ^ 31) ∧ ρ.Qa ≤ 2 ^ 44 ∧ ρ.B1 < 2 ^ 39 ∧ ρ.B2 < 2 ^ 45) ∧
    (ρ.Q < 2 ^ 43 ∧ ρ.ns ≤ ρ.K) ∧
    (ρ.nc ≤ 10 ^ 8) ∧
    (ρ.L * ρ.dA = G ∧ ρ.L' * ρ.dB = ρ.dA ∧ ρ.hA * ρ.L' + ρ.hB + 3 ≤ 2 * ρ.L'') ∧
    (ρ.lenA ≤ 1824 ∧ ρ.lenB ≤ 192) ∧
    (ρ.T ≤ ρ.N ∧ ρ.N ≤ 13) ∧
    (8 ≤ ρ.L0 ∧ ρ.L0 ≤ 22 ∧ ρ.L0 * ρ.wide.dA = G) ∧
    (512 ≤ ρ.bW ∧ ρ.bW ≤ ρ.bA ∧ ρ.hW ≤ 9) ∧
    (1 ≤ ρ.nk ∧ ρ.nk ≤ ρ.ng ∧ ρ.ng ≤ 16) ∧
    (ρ.d0 ≤ 8 ∧ ρ.cap ≤ 500 ∧ ρ.S0 < 2 ^ 17) := by decide +kernel
  intro ρ h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := this ρ h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩
theorem Row.grid_zero (ρ : Row) {p : ℕ} (h : p < 256) : ρ.grid p = ρ.wide := if_pos h
theorem Row.grid_scored (ρ : Row) {p : ℕ} (h : 256 ≤ p) : ρ.grid p = ρ.toRow := if_neg (by omega)
theorem Row.steps_eq (ρ : Row) (p : ℕ) : ρ.steps p = if p < 256 then ρ.L0 else ρ.L := by unfold Row.steps Row.grid; split <;> rfl
theorem Row.Sizes.grid (h : ρ.Sizes) (p : ℕ) : 8 ≤ ρ.steps p ∧ ρ.steps p ≤ 31 ∧ ρ.steps p * (ρ.grid p).dA = G ∧ (ρ.grid p).hA ≤ 9 := by
  have := h.L; have := h.L0; have := h.W; have := h.h; have := h.steps
  unfold Row.steps Row.grid; split
  · exact ⟨by dsimp only [Row.wide]; omega, by dsimp only [Row.wide]; omega, h.L0.2.2, h.W.2.2⟩
  · exact ⟨by omega, by omega, h.steps.1, h.h.1⟩

/-- The number of a stage in the order of a session. Ask and Respond take turns. -/
def Stage.rank : Stage → ℕ
  | .commit => 0 | .open => 1 | .refine => 2 | .ready => 3 | .reveal => 4 | .sign => 5 | .ask => 6 | .respond => 6
end Refine.RimeCappedLevers
