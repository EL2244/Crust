import RecursiveVerifier.RowCheckerRows
import RecursiveVerifier.TaggedStep
/-! One step for any tagged layout whose formats are certified shapes: BlakeCipher.ρ (Q 2^-132 + Q^2 / 2^257). -/
namespace RecursiveVerifier
open TowerProofs TowerField
theorem step_rows (N : Tag.Lay) (sh : N.X → Shp) (ok : ∀ x, (sh x).ok) {kl : ℕ → ℕ → List ℕ} (G : N.X → List K → ℕ → ℕ → Lc) (hk : ∀ q r, ∀ c ∈ kl q r, c < 16384)
    (hG : ∀ y x q r, ∀ e ∈ G y x q r, e.1 + 256 * (sh y).zb < 2 ^ ((sh y).nb + 8)) {Q : ℕ} (q : Q ≤ 2 ^ 131) :
    (Tag.bun N.xo).ideal.Rare (¬ N.Know (fun y => (sh y).VL kl (G y)) (fun y => (sh y).Dec kl (G y)) ·) ∅ Q (BlakeCipher.ρ * (Q * (1 / 2 ^ 132) + 1 / 2 * Q ^ 2 / 2 ^ 256)) :=
  Tag.Lay.rare (fun y => Shp.sound_rows (ok y) hk (hG y)) (by norm_num) q
#print axioms step_rows
end RecursiveVerifier
