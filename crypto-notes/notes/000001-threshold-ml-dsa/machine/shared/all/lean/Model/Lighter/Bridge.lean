import Model.Lighter.BrMain
/-! From the grid to the laws. -/
namespace Lighter.Row
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel
theorem block_of_grid {R : Row} (h : R.Ok) (hw : R.Wide (1 + 3 / 2 ^ 83)) {p0 : Rat} {δ : ℝ} {ρ : Nat → ℝ}
    (hp : ∀ v, v < 𝐩ₙ → 0 < R.pq p0 v ∧ 2 * R.pq p0 v < 1)
    (hg : ∀ s c, R.Input s c → Ev (R.OnGrid (R.nu s c) (R.pv p0) (R.acc s c) δ ρ)) (e : Nat) (he : e ≤ 4096) {δ' ρ' : Rat} (hδ0 : 0 ≤ δ)
    (hδ : (1 + 1 / 2 ^ 76) * δ + 1 / 2 ^ 380 ≤ ofRat δ') (hρ : (1 + ((e : ℝ) + 2) / 2 ^ 76) * ρ e ≤ ofRat ρ') :
    R.Block (e + 1) δ' ρ' (R.sim p0) :=
  Br.block_of_grid h hw hp hg e he hδ0 hδ hρ
end Lighter.Row
