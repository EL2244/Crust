import Glaze.SetCounts.Statement.Joined
import Glaze.SetCounts.Statement.Rows
/-! # Glaze with a count for each signer set: witnesses and controls on the key, the embedding and the join

The rows of Table 2 of proofs/glaze-set-counts.md meet the premises, one written player signs in the first half, the term `Adv_cont` is needed, and two claims
fail where (1′) or (2′) is dropped.
**Limits.** All runs use a test of the loop that always passes. The control on (2′) is on `Copies` alone, at `10⁴` times the budget. `Shares`, `Hides`, `Steps`, `Stops`, `Joined` and the cap on attempts have no control, and none shows a gain for a player past a count. -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Finset Classical Real MeasureTheory Function
open JointTest (Chal)
open Glaze.Game.Joined.Counted (Admissible)
open scoped ENNReal

namespace Entry
variable (x : Entry) (h : 1 ≤ x.key.top)
/-- The key of a row on `n` polynomials, its counts at `n_o = 2` and `p₀ = 2⁻¹¹` (under the chance of Glaze's loop, so the caps on rounds in Lemma 9 (d) of
proofs/glaze.md do not follow from it), and `Π₀` as the table of rows forms it. -/
abbrev keyOn (n first : ℕ) : Key n := ⟨x.key, first, x.width, h⟩
def caps : Caps := ⟨(x.var.1, x.var.2), x.key.pools, 2, x.key.bound, 2⁻¹ ^ 11⟩
def load (n first : ℕ) : Vec n ℝ := fun k => x.releases (if k.divNat.val < first then x.var.1 else x.var.2) 1
/-- The diagonal of `Σ₀` on ML-DSA-65, with the variance of the centred polynomial on a centred row. -/
def narrow : Vec 11 ℝ := fun k => if k.divNat.val < 5 then x.var.1 else if k.divNat.val = 5 ∧ x.dev.2.2 ≠ 0 then x.second x.dev.2.2 else x.var.2
end Entry
/-- **All twelve rows meet the premises on the key** and (2′). Equation (1′) can be met, and so can (1) at each large size. On ML-DSA-65 the frame has the `Π₀` of the table. -/
def RowsMeet : Prop := ∀ x ∈ table, ∃ h, ∀ n first, let κ := x.keyOn h n first
  κ.InRange ∧ κ.N < q ∧ κ.m ≤ 9 ∧ κ.inner ≤ 297 ∧ ((∃ W, κ.Balanced W) ∧ ∀ T' ∈ Icc (κ.N - κ.top + 1) κ.N, ∃ γ, κ.Whole γ T') ∧ (∀ U : Finset κ.Party, #U = κ.T - 1 → Budget U (x.load n first)) ∧
  (x.format = 65 → 0 < x.caps.least.1 ∧ 0 < x.caps.least.2 ∧ 0 < x.caps.chance ∧ ∀ U : Finset (x.keyOn h 11 5).Party, SetCounts.first U x.caps = x.load 11 5)

/-- A player that starts a block with one honest signer, arms one attempt and releases it. It wins if the image of `z̄` is the last image plus `ct`. -/
def signer {n W} [AddCommGroup W] {F : Frame n W} (l : F.Lane) (narrow : Vec n ℝ) (ch : Chal) (ct : W) : Player F Unit Prop :=
  .ask (.start l 1 narrow) fun _ => .ask (.arm l ⟨ch, 0, 0, pure (), fun _ _ => True⟩) fun w => .ask (.release l 0) fun z => .ret (∃ w' ∈ w, ∃ z' ∈ z, F.image z' = w'.1 + ct)
/-- **One release.** On each row of ML-DSA-65, in a set of `T` with one honest member and on each admissible challenge `c`, this player at `ct = c t*` keeps the caps at `Q = 1` and wins with chance `1 - 2⁻²¹⁹` or more over the matrix.
Its test reads no secret, so it shows that the game can be played, and no more. -/
def Signs : Prop := ∀ x ∈ table, x.format = 65 → ∀ h (U : Finset (x.keyOn h 11 5).Party), #U = x.key.T - 1 → let Place := ({S : Finset (Fin x.key.N) // #S = x.key.T} × Fin x.key.pools) × Fin 2
  (∃ k : Place, #(k.1.1.1 \ U) = 1) ∧ (∃ ch, Admissible 49 4476 ch) ∧
  ∀ (k : Place) ch [Fact q.Prime], #(k.1.1.1 \ U) = 1 → Admissible 49 4476 ch → let D : Caller U x.caps q Unit := fun _ _ t => signer (.inl k) x.narrow ch (scale ch t)
    Capped D 1 ∧ 1 - 2⁻¹ ^ 219 ≤ inFirstHalf D
/-- **Control on the term `Adv_cont`.** If `1/Π₀ ≤ 400`, as on the rows of ML-DSA-65, a test with no limit on work that looks for a preimage of the vector near `V/Π₀` wins on `t*` with chance 0.7 or more, and on a uniform
vector with chance at most `2⁻¹⁰⁰⁰`. -/
def Searches : Prop := (∀ x ∈ table, x.format = 65 → ∀ k, 1 / 400 ≤ x.load 11 5 k) ∧ ∀ (κ : Key 11) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party) (P : Vec 11 ℝ), (∀ k, 1 / 400 ≤ P k) →
  let G : Game κ r := fun _ A t V => if ∃ s : Vec 11 ℤ, (∀ k, |s k - V k / P k| < 2000) ∧ imageOf A s = t then 1 else 0
  (∀ o A t, Measurable (G o A t)) ∧ 0.7 ≤ onImage U P G ∧ onUniform U P G ≤ 2⁻¹ ^ 1000
/-- **Control on (1′).** If the weight on the own copy is raised by `1/D`, the claim on rests fails on each deal with `s* ≠ 0`, and such deals occur. -/
def Unbalanced : Prop := EachKey fun {n} κ r _ U => (∀ (S : Finset κ.Party) (d : Deal κ r) W, κ.Balanced W → #S = κ.T → d.hidden U ≠ 0 → let γ := κ.weight (update W 1 (W 1 + 1 / κ.D))
    ∀ i ∈ S \ U, (d.heldBy i).rest γ S i ≠ κ.scaled #(S \ U) • d.hidden U + ((known U d).heldBy i).rest γ S i) ∧
  (0 < n → ∃ d ∈ (deal κ r).support, d.hidden U ≠ 0)
/-- **Control on (2′).** At `Π₀ = 10⁴/ρ²`, a test on `V` and `s*` breaks the first bound of `Copies`. -/
def OverBudget : Prop := ∀ (κ : Key 11) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party), κ.InRange → (∀ k, 0 < κ.ρ k) → let P : Vec 11 ℝ := fun k => 10 ^ 4 / κ.ρ k ^ 2
  ∃ Φ : Reader κ r, (∀ o s, Measurable (Φ o s)) ∧ (∀ o s V, Φ o s V ≤ 1) ∧ .ofReal (exp (loss κ)) * ∫⁻ e, onSample U P Φ e ∂errors κ < onDeal U P Φ

end SetCounts
