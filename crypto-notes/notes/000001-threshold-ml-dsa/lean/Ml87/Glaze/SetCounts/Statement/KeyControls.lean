import Ml87.Glaze.SetCounts.Statement.Joined
import Ml87.Glaze.SetCounts.Statement.Rows
import Ml87.Glaze.SetCounts.Statement.Counts
-- A copy of `Glaze.SetCounts.Statement.KeyControls` at the constants of ML-DSA-87.
/-! # Glaze with a count for each signer set: witnesses and controls on the key, the embedding and the join

The rows of Table 2 of proofs/glaze-set-counts.md meet the premises, one written player signs in the first half, the term `Adv_cont` is needed, the step on
errors fails where (2′) is dropped, and the form on slots aborts where a rule is dropped.
**Limits.** The controls on (1′), on smoothing and on the count for sets are in the source alone. All runs use a test of the loop that always passes. The control on (2′) is on `Copies` alone, at `10⁴` times the budget. `Shares`, `Hides`, `Steps`, `Stops`, `Joined` and the cap on attempts have no control, and none shows a gain for a player past a count. -/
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
/-- The diagonal of `Σ₀` on ML-DSA-87, with the variance of the centred polynomial on a centred row. -/
def narrow : Vec 15 ℝ := fun k => if k.divNat.val < 7 then x.var.1 else if k.divNat.val = 7 ∧ x.dev.2.2 ≠ 0 then x.second x.dev.2.2 else x.var.2
end Entry
/-- **All twelve rows meet the premises on the key** and (2′). Equation (1′) can be met, and so can (1) at each large size. On ML-DSA-87 the frame has the `Π₀` of the table. -/
def RowsMeet : Prop := ∀ x ∈ table, ∃ h, ∀ n first, let κ := x.keyOn h n first
  κ.InRange ∧ κ.N < q ∧ κ.m ≤ 9 ∧ κ.inner ≤ 297 ∧ ((∃ W, κ.Balanced W) ∧ ∀ T' ∈ Icc (κ.N - κ.top + 1) κ.N, ∃ γ, κ.Whole γ T') ∧ (∀ U : Finset κ.Party, #U = κ.T - 1 → Budget U (x.load n first)) ∧
  (x.format = 87 → 0 < x.caps.least.1 ∧ 0 < x.caps.least.2 ∧ 0 < x.caps.chance ∧ ∀ U : Finset (x.keyOn h 15 7).Party, SetCounts.first U x.caps = x.load 15 7)

/-- A player that starts a block with one honest signer, arms one attempt and releases it. It wins if the image of `z̄` is the last image plus `ct`. -/
def signer {n W} [AddCommGroup W] {F : Frame n W} (l : F.Lane) (narrow : Vec n ℝ) (ch : Chal) (ct : W) : Player F Unit Prop :=
  .ask (.start l 1 narrow) fun _ => .ask (.arm l ⟨ch, 0, 0, pure (), fun _ _ => True⟩) fun w => .ask (.release l 0) fun z => .ret (∃ w' ∈ w, ∃ z' ∈ z, F.image z' = w'.1 + ct)
/-- **One release.** On each row of ML-DSA-87, in a set of `T` with one honest member and on each admissible challenge `c`, this player at `ct = c t*` keeps the caps at `Q = 1` and wins with chance `1 - 2⁻²⁹⁰` or more over the matrix.
Its test reads no secret, so it shows that the game can be played, and no more. -/
def Signs : Prop := ∀ x ∈ table, x.format = 87 → ∀ h (U : Finset (x.keyOn h 15 7).Party), #U = x.key.T - 1 → let Place := ({S : Finset (Fin x.key.N) // #S = x.key.T} × Fin x.key.pools) × Fin 2
  (∃ k : Place, #(k.1.1.1 \ U) = 1) ∧ (∃ ch, Admissible 60 5490 ch) ∧
  ∀ (k : Place) ch [Fact q.Prime], #(k.1.1.1 \ U) = 1 → Admissible 60 5490 ch → let D : Caller U x.caps q Unit := fun _ _ t => signer (.inl k) x.narrow ch (scale ch t)
    Capped D 1 ∧ 1 - 2⁻¹ ^ 290 ≤ inFirstHalf D
/-- **Control on the term `Adv_cont`.** If `1/Π₀ ≤ 400`, as on the rows of ML-DSA-87, a test with no limit on work that looks for a preimage of the vector near `V/Π₀` wins on `t*` with chance 0.6 or more, and on a uniform
vector with chance at most `2⁻¹⁰⁰⁰`. -/
def Searches : Prop := (∀ x ∈ table, x.format = 87 → ∀ k, 1 / 400 ≤ x.load 15 7 k) ∧ ∀ (κ : Key 15) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party) (P : Vec 15 ℝ), (∀ k, 1 / 400 ≤ P k) →
  let G : Game κ r := fun _ A t V => if ∃ s : Vec 15 ℤ, (∀ k, |s k - V k / P k| < 2000) ∧ imageOf A s = t then 1 else 0
  (∀ o A t, Measurable (G o A t)) ∧ 0.6 ≤ onImage U P G ∧ onUniform U P G ≤ 2⁻¹ ^ 1000
/-- **Control on (2′).** At `Π₀ = 10⁴/ρ²`, a test on `V` and `s*` breaks the first bound of `Copies`. -/
def OverBudget : Prop := ∀ (κ : Key 15) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party), κ.InRange → (∀ k, 0 < κ.ρ k) → let P : Vec 15 ℝ := fun k => 10 ^ 4 / κ.ρ k ^ 2
  ∃ Φ : Reader κ r, (∀ o s, Measurable (Φ o s)) ∧ (∀ o s V, Φ o s V ≤ 1) ∧ .ofReal (exp (loss κ)) * ∫⁻ e, onSample U P Φ e ∂errors κ < onDeal U P Φ

namespace Witness
open Glaze.Game.Joined
section
variable {n : ℕ} {W : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}
/-- An attempt on `c` whose first round stops. -/
def free (c : Chal) : Attempt n W Unit := ⟨c, 0, 0, .pure (), fun _ _ => True⟩
/-- Starts a block, arms one attempt, asks for its release, and goes on with both replies. -/
def once {α : Type} (l : F.Lane) (t : ℕ) (v : Vec n ℝ) (c : Chal) (f : Option (W × Unit) → Option (Vec n ℤ) → Player F Unit α) : Player F Unit α :=
  .ask (.start l t v) fun _ => .ask (.arm l (free c)) fun r => .ask (.release l 0) (f r)
/-- The chance of a true value in the first half. -/
def early (s : Vec n ℤ) (p : Player F Unit Prop) : ℝ≥0∞ := mean (lawWith (firstHalf s) p .empty) fun r => ind r.1
end
/-- **At the rows.** On each row of ML-DSA-87, for each matrix and each set of `T - 1` corrupt parties, the form on slots aborts for certain against some player if the test of the ledger is dropped, and also if more
blocks of a pool may wait than `Π₀` counts. The sum of `N_t w_t` is positive, and a test that names one image is refused. For each `t` from 1 to `m`, a set with `t` honest members starts a block at the nonce of the row, and both hosts
arm an attempt on an admissible challenge and release it. -/
def AtRows : Prop := ∀ x ∈ table, x.format = 87 → ∀ h (U : Finset (x.keyOn h 15 7).Party) (A : Mat), #U = x.key.T - 1 → let F := frame U x.caps A
    (∃ p : Player { F with tests := false } Unit Unit, ∀ ct g V, fromCopy ct g p V = 0) ∧
    (∃ (L : ℕ) (p : Player { F with lanes := L } Unit Unit), ∀ ct g V u, slots ct g p .empty (Matrix.diagonal F.first) V u = 0) ∧ (F.Sized ∧ 0 < ∑ t ∈ Icc 1 F.m, F.sets t * F.weight t ∧ ∀ (b : Book F Unit) l c w₀, b.arms l ⟨c, 0, 0, .pure (), fun w _ => w = w₀⟩ = none) ∧
    ∀ t ∈ Icc 1 F.m, ∃ (k : F.Pool × Fin 2) (c : JointTest.Chal), F.honest k.1.1 = t ∧ Counted.Admissible 60 5490 c ∧ ∀ s ct V,
      let p : Player F Unit Prop := once (.inl k) t x.narrow c fun r z => .ret (r ≠ none ∧ z ≠ none); early s p = 1 ∧ fromCopy ct (fun a _ => ind a) p V = 1
end Witness

end SetCounts
