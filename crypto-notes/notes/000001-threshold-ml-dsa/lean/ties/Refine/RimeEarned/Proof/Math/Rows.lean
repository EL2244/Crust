import Refine.RimeEarned.Proof.Math.Names
/-! # Facts on the rows and the stages -/
namespace Refine.RimeEarned
open Fips204
deriving instance DecidableEq for Fips204.Params
variable {ρ : Row}
/-- Sizes that all rows keep. A further fact P on rows follows by: theorem : ∀ ρ ∈ rows, P ρ := by decide +kernel. -/
structure Row.Sizes (ρ : Row) : Prop where
  (T : 7 ≤ ρ.T ∧ ρ.T ≤ 17)
  (L : 22 ≤ ρ.L ∧ ρ.L ≤ 32)
  (L' : 3 ≤ ρ.L' ∧ ρ.L' ≤ 4)
  (L'' : 44 ≤ ρ.L'' ∧ ρ.L'' ≤ 85)
  (m : 34 ≤ ρ.m ∧ ρ.m ≤ 41)
  (K : 5 ≤ ρ.K ∧ ρ.K ≤ 129)
  (h : ρ.hA ≤ 9 ∧ ρ.hB ≤ 14)
  (b : ρ.b1 < 2 ^ 11 ∧ ρ.bA < ρ.bB ∧ ρ.bB < 2 ^ 16)
  (nb : (ρ.kind = .fixed → 10 ≤ ρ.nb2) ∧ ρ.nb2 ≤ 14 ∧ ρ.nb1 ≤ 16)
  (nc : ρ.nc ≤ 10 ^ 9)
  (steps : ρ.L * ρ.dA = G ∧ ρ.L' * ρ.dB = ρ.dA ∧ ρ.hA * ρ.L' + ρ.hB + 3 ≤ 2 * ρ.L'')
  (len : ρ.lenA ≤ 2432 ∧ ρ.lenB ≤ 256)
  (N : ρ.T ≤ ρ.N ∧ ρ.N ≤ 25 ∧ (ρ.kind = .fixed → ρ.N = ρ.T))
  (L0 : 16 ≤ ρ.L0 ∧ ρ.L0 ≤ 22 ∧ ρ.L0 * ρ.wide.dA = G)
  (W : 512 ≤ ρ.bW ∧ ρ.bW ≤ ρ.bA ∧ ρ.hW ≤ 9)
  (pick : 1 ≤ ρ.nk ∧ ρ.nk ≤ ρ.ng ∧ ρ.ng ≤ 16 ∧ ρ.nl ≤ 4096 ∧ ρ.peak < 2 ^ 17 ∧ ρ.sq < 2 ^ 11)
  (score : ρ.d0 ≤ 8 ∧ ρ.cap ≤ 550 ∧ ρ.S0 < 2 ^ 18)
  (credit : 1 ≤ ρ.D ∧ ρ.D ≤ 196 ∧ ρ.C ≤ 3136)
  (den : 1 ≤ ρ.den ∧ ρ.den < 2 ^ 19 ∧ ρ.lm < 2 ^ 15)
  (format : ρ.P = ml65 ∨ ρ.P = ml87)
  (groups : ρ.kind = .groups → ρ.P = ml87)
theorem rows_sizes : ∀ ρ ∈ rows, ρ.Sizes := by
  have : ∀ ρ ∈ rows, (7 ≤ ρ.T ∧ ρ.T ≤ 17) ∧
    (22 ≤ ρ.L ∧ ρ.L ≤ 32) ∧
    (3 ≤ ρ.L' ∧ ρ.L' ≤ 4) ∧
    (44 ≤ ρ.L'' ∧ ρ.L'' ≤ 85) ∧
    (34 ≤ ρ.m ∧ ρ.m ≤ 41) ∧
    (5 ≤ ρ.K ∧ ρ.K ≤ 129) ∧
    (ρ.hA ≤ 9 ∧ ρ.hB ≤ 14) ∧
    (ρ.b1 < 2 ^ 11 ∧ ρ.bA < ρ.bB ∧ ρ.bB < 2 ^ 16) ∧
    ((ρ.kind = .fixed → 10 ≤ ρ.nb2) ∧ ρ.nb2 ≤ 14 ∧ ρ.nb1 ≤ 16) ∧
    (ρ.nc ≤ 10 ^ 9) ∧
    (ρ.L * ρ.dA = G ∧ ρ.L' * ρ.dB = ρ.dA ∧ ρ.hA * ρ.L' + ρ.hB + 3 ≤ 2 * ρ.L'') ∧
    (ρ.lenA ≤ 2432 ∧ ρ.lenB ≤ 256) ∧
    (ρ.T ≤ ρ.N ∧ ρ.N ≤ 25 ∧ (ρ.kind = .fixed → ρ.N = ρ.T)) ∧
    (16 ≤ ρ.L0 ∧ ρ.L0 ≤ 22 ∧ ρ.L0 * ρ.wide.dA = G) ∧
    (512 ≤ ρ.bW ∧ ρ.bW ≤ ρ.bA ∧ ρ.hW ≤ 9) ∧
    (1 ≤ ρ.nk ∧ ρ.nk ≤ ρ.ng ∧ ρ.ng ≤ 16 ∧ ρ.nl ≤ 4096 ∧ ρ.peak < 2 ^ 17 ∧ ρ.sq < 2 ^ 11) ∧
    (ρ.d0 ≤ 8 ∧ ρ.cap ≤ 550 ∧ ρ.S0 < 2 ^ 18) ∧
    (1 ≤ ρ.D ∧ ρ.D ≤ 196 ∧ ρ.C ≤ 3136) ∧
    (1 ≤ ρ.den ∧ ρ.den < 2 ^ 19 ∧ ρ.lm < 2 ^ 15) ∧
    (ρ.P = ml65 ∨ ρ.P = ml87) ∧
    (ρ.kind = .groups → ρ.P = ml87) := by decide +kernel
  intro ρ h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := this ρ h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩
/-- The two formats. -/
theorem Row.Sizes.shape (h : ρ.Sizes) : ρ.l = 5 ∧ ρ.k = 6 ∧ ρ.nP = 1536 ∧ ρ.nR = 5 * ρ.m ∧ ρ.P.tau = 49 ∧ ρ.P.lambda / 4 = 48 ∨
    ρ.l = 7 ∧ ρ.k = 8 ∧ ρ.nP = 2048 ∧ ρ.nR = 7 * ρ.m ∧ ρ.P.tau = 60 ∧ ρ.P.lambda / 4 = 64 := by
  rcases h.format with e | e <;> simp [Row.nP, Row.nR, Row.l, Row.k, e]
theorem Row.Sizes.k (h : ρ.Sizes) : 6 ≤ ρ.k ∧ ρ.k ≤ 8 ∧ ρ.l + 1 = ρ.k := by have := h.shape; omega
theorem Row.Sizes.nP (h : ρ.Sizes) : 1536 ≤ ρ.nP ∧ ρ.nP ≤ 2048 ∧ ρ.nP = 256 * ρ.k := by have := h.shape; omega
theorem Row.Sizes.nR (h : ρ.Sizes) : 170 ≤ ρ.nR ∧ ρ.nR ≤ 287 := by have := h.shape; have := h.m; omega
theorem Row.grid_zero (ρ : Row) {p : ℕ} (h : p < 256) : ρ.grid p = ρ.wide := if_pos h
theorem Row.grid_scored (ρ : Row) {p : ℕ} (h : 256 ≤ p) : ρ.grid p = ρ.toRow := if_neg (by omega)
theorem Row.steps_eq (ρ : Row) (p : ℕ) : ρ.steps p = if p < 256 then ρ.L0 else ρ.L := by
  unfold RimeCappedLevers.Row.steps RimeCappedLevers.Row.grid; split <;> rfl
theorem Row.Sizes.grid (h : ρ.Sizes) (p : ℕ) : 16 ≤ ρ.steps p ∧ ρ.steps p ≤ 32 ∧ ρ.steps p * (ρ.grid p).dA = G ∧ (ρ.grid p).hA ≤ 9 := by
  have := h.L; have := h.L0; have := h.W; have := h.h; have := h.steps
  unfold RimeCappedLevers.Row.steps RimeCappedLevers.Row.grid; split
  · exact ⟨by dsimp only [RimeCappedLevers.Row.wide]; omega, by dsimp only [RimeCappedLevers.Row.wide]; omega, h.L0.2.2, h.W.2.2⟩
  · exact ⟨by omega, by omega, h.steps.1, h.h.1⟩

/-- The number of a stage in the order of a session. The stages from Ask on take turns. -/
def Stage.rank : Stage → ℕ
  | .commit => 0 | .open => 1 | .refine => 2 | .ready => 3 | .reveal => 4 | .sign => 5 | _ => 6
end Refine.RimeEarned
