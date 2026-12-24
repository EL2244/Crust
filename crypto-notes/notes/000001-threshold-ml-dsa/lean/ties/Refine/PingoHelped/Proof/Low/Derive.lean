import Refine.Pingo.Proof.Rows.Derive
import Refine.PingoHelped.Proof.Low.Rows
import Pingo.Coin.Proof.Rows
import Pingo.Coin.Main
import Pingo.Relation.Main
/-! # derive on the twenty rows -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo

/-- The clauses of Gives' that read the row alone. -/
def Follows (r : Coin.Row) : Prop :=
  (r.B4 ≤ 2000 ∧ r.level2 ≤ 400 ∧ r.f < r.T ∧ r.T ≤ 17 ∧ r.Bt < 2 ^ 20 ∧ r.v0 < 2 ^ 12 ∧ r.v1 < 2 ^ 12) ∧
  (2 ^ 212 / ln2w * (r.B4 : ℤ) / 10000 / 2 ^ 64 = r.Bt ∧ stepsOf r.level2 = r.v0 ∧ stepsOf (r.level2 + 600) = r.v1 ∧
    (r.v0 + r.v1 + 8192) / 512 * 256 = r.far ∧ Glaze.rounded (r.Bt * r.Bt * ln2w) 100 = r.half ∧ r.half < 2 ^ 70 ∧
    (2 ^ 83 + 226 * r.Bt * 2 ^ 69 / 10000 + 2 ^ 200 / (100000 * (ln2w / 2 ^ 17))) / 2 ^ 20 = r.theta) ∧
  44 ≤ r.extra ∧ r.extra ≤ 60 ∧ (∀ e < r.extra - 44, 10000 * 4 ^ e ≤ 2574 * 2574 * (r.T - 1).choose r.f) ∧
    2574 * 2574 * (r.T - 1).choose r.f < 10000 * 4 ^ (r.extra - 44)
theorem follows : ∀ r ∈ rows, Follows r := by unfold Follows; decide +kernel
theorem derive_spec {r} (h : r ∈ rows) {x} (hx : Nine x r) : params.derive x ⦃ d => d.row = x ∧ OnRow d r ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hx
  obtain ⟨⟨b1, b2, b⟩, c, e⟩ := follows r h
  refine spec_mono (derive_at x r ⟨⟨a1, a2, a3, a4, a5, a6, a9⟩, ⟨by omega, by omega, by omega, by omega, b⟩, ?_, e⟩) fun _ g => ⟨g.1, g.2, h⟩
  rw [a7, a8]; exact c
theorem values : ∀ r ∈ rows, r.Values := fun r h =>
  Coin.Proof.values_of_check ((by decide +kernel : ∀ r ∈ rows, Coin.Proof.Check r) r h)
theorem derives : Derives := fun r h => ⟨values r h, fun _ hx => derive_spec h hx⟩
/-- Through a row with more parties, which meets Sizes. -/
theorem tuned : Tuned := fun r h => by
  let s : Coin.Row := { r with N := r.N + r.T }
  have w := values r h
  have v : s.Values := ⟨w.Bt, w.v0, w.v1, w.far, w.nearest, w.half, w.theta, w.extra, w.length⟩
  have z : ∀ r ∈ rows, let s : Coin.Row := { r with N := r.N + r.T }
    (1 ≤ s.f ∧ 2 * s.f + 1 ≤ s.T ∧ s.T ≤ s.N ∧ s.T ≤ 17) ∧ (s.f + 1 ≤ s.active ∧ s.active ≤ s.T ∧ s.T - s.f ≤ s.N - s.active + 1) ∧
    (400 < s.B4 ∧ s.B4 ≤ 1700) ∧ (1 ≤ s.nE ∧ s.nE ≤ 21) ∧ (s.v0 < s.v1 ∧ s.v1 < 2 ^ 12) ∧ (256 * s.nE ≤ s.far ∧ s.far + 256 ≤ 2 ^ 13) ∧
    (s.key = .stock ∨ s.key = .family → s.active = s.f + 1) ∧ (2 * (32 * 1183 ^ 2) ≤ s.V1 ∧ 2 * 1183 ^ 2 ≤ s.V2) ∧
    (1200 ^ 2 < s.V2 ∧ 645 ^ 2 * s.V1 < 4010 ^ 2 * s.V2) := by decide +kernel
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := z r h
  have y : s.Sizes := ⟨a, b, c, d, e, f, g, i, j⟩
  have u : ∀ r ∈ rows, Squares.Wide r := by unfold Squares.Wide; decide +kernel
  have t := Relation.rowsTuned s v y
  exact ⟨⟨t.signers, t.deviation, t.half, t.theta, t.extra⟩, Coin.windowOfRow s v y, u r h⟩

end Refine.PingoHelped
