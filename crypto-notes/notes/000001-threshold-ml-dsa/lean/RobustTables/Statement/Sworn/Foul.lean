import RobustTables.Statement.Sworn.Blame

/-! # Robust Frazil with accounts, signatures and pair keys: few attempts that are not clean

The network, the cheaters, all departures and all limits are those of `Sworn/Blame`. Batches and the run for `u` are ideal. The claim bounds the sum over `i < L` of the chance that more than `i` given
attempts are not clean, for each `L`. The books never give more than `min Q (β n)` attempts in `n` steps under the cap `Q`, so with this number for `L` the sum is the mean number. This is the case `f' = f`,
with no stock at the start. Theorem 4 (e) of proofs/frazil-robust.md counts releases, and its factor `p_t` is not claimed here. For one audited attempt of 36
and `f = 8` the first term is about 280.

**Reach.** Each of the `L` tests pays the terms of `SwornProgress`. So the bound is near `f ρ` only while `L (h' + (35 + 17 most) m)` is far under `2^127`, and `L m δ` and the `N L` terms for forgeries are small.
These terms have no figure, and the calls of their forgers to the oracles are not counted. `SwornSigns` counts their signatures apart from the other moves. The count `m` grows with the attempts. At 53 moves for each attempt among 25
holders the added term passes 1 near `2^58` attempts (by hand), so the bound leaves `f ρ`, and the proved counts are larger. This is under the cap of `2^64` in
proofs/frazil-robust.md. At `L = 2^64` the added term passes 1
from `h' + 52 m = 2^63` on, at one dispute a summary. The bound is empty from `h' + (35 + 17 most) m = 2^127` on. The cap itself costs
`levy` for each attempt that it allows beyond `L`, under `2^-89` in all for up to three disputes a summary at `ε = 2^-256`, `Q ≤ 2^64` and counts up to `2^100`.
The claim says nothing for `L ≤ f ρ`. The rule may leave an honest holder out of all batches and lists, and no test
reads this. The witnesses run `2^25` steps, which give under `2^31` attempts, and none gives an attempt that is not clean. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (bits)
open Adaptive.Records (Scheme)
namespace Firm
variable {p : Profile} {X : Firm p}
/-- More than `i` of the attempts that batches have given are not clean. Here `net` reads the record of `Progress` from the record of the network. -/
def exceeds (C C' : Finset p.Party) (key : Key) (i : ℕ) {τ σ : Type} (net : τ → X.Net σ) : X.Look (Books p × τ) := fun r F _ V => do
  let m ← honestly C' key F V (r.1.given.map (·.attempt))
  pure (i < r.1.given.countP fun y => decide (¬ Clean C (net r.2) y.attempt (m y.attempt)))
/-- Each batch of the rule has at most `β` attempts and audits `a ≥ 1` of its `b`, with `b - a ≤ ρ a`, as in `FewFoul`. -/
def Audits (X : Firm p) (next : Books p → Turn p) (β : ℕ) (ρ : ℝ) : Prop :=
  ∀ B b a, next B = .batch b a → let n := (X.attempts b).length; n ≤ β ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ ρ * a
end Firm
open Firm Firm.Ledger

/-- **Few attempts that are not clean are given for lists, with accounts, signatures and (D3) as messages** (the first part of Theorem 4 (e)). The mean number is at most about `f ρ`,
beside `L` times the terms of `SwornProgress`, for `L = min Q (β n)`. Each forger asks for at most `m` signatures. -/
def SwornFoul : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Z : Y.Cheats C) (Q L : ℕ) (ε δ ρ : ℝ) (β : ℕ) (H : Bytes → Out)
  (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε → Y.Ok C → Signs Y.Γ δ → (together Z Q next n).Calls h h' m →
  X.luck ε < 1 → 0 ≤ ρ → X.Audits next β ρ →
  let G (i : ℕ) := tested C' Q key (together Z Q next n) (exceeds C C' key i (·.toNet)); let E := Y.oraclesBy C (fun z => pure (H z)) ν
  ∑ i ∈ range L, (Y.Γ.beside p.N False E).Pr (G i) ≤ p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) +
    ∑ i ∈ range L, ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger (G i) j) + L * (h' * ε + 2 * (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg +
      2 * (h' + m) ^ 2 / Fintype.card Y.Sm + (h' + (Y.deep + 3) * m) * Y.fooled + m * δ + X.slip ε (h' + m) ((Y.most + 2) * m)) +
    (Q - L : ℕ) * levy ε (h' + m) ((Y.most + 2) * m) ∧
  Leaves (·.1.given.length ≤ min Q (β * n)) (together Z Q next n) ∧ ∀ i j k, Law.Calls Sum.isRight (Scheme.forger (G i) j k) m

end RobustTables
