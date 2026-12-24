import Ml87.Glaze.Game.Statement.Seeded
import Ml87.Glaze.Game.Statement.Figures
-- A copy of `Glaze.Game.Statement.Whole` at the constants of ML-DSA-87.
/-! # Glaze: the three layers and the figures, joined

The parties run the session, the pool and the argument of the specification (`scheme₃`), the argument at 192 bits and with no seeds of blocks.
The bound has the figures of `Statement/Figures`. It ends in lattice problems for reductions that run the adversary once and are written out, but for
the sampler of heavy draws. The claims hold for all rules of steering and all rotations that are near Haar, those of the specification
among them. One honest approval of a message excuses a signature on it.

The problems. SelfTargetMSIS is that of ML-DSA-87 with two calls of the hash. `JointTest/Statement/Published` takes it to the published form with one oracle, at a price that these bounds do not include.
The secret of MLWE is the part of the key that `T - 1` parties lack, given all estimates. It is Gaussian with the deviations 1 and 0.663, or 1 and 1 on two rows, where
the standard has 1.41 on both parts. So it is not the standard's instance, and the keys are no keys of category 5. At `T < N` it is grid MLWE,
and the step to the grid raises both advantages by a factor and a power (`gridStep`), at a cost of at most 0.04 bit (`GridCost`). `Statement/ContinuousEnds`
ends the bound at MLWE with continuous errors on both sides, within the same cost. The link serves tests that rarely accept a uniform vector, as a forger's test does.
At these widths that problem is an assumption of its own too. Its hardness implies that of grid MLWE, so this end adds no security (`Statement/Continuous`).

Among the terms that are no advantages, `Qr/2^130.7` for the check of links has no cap and passes the term of the argument at 192 bits up to
`2^61.1 Qr` calls. At `Qr = 2⁶⁴` the argument leads from `2^125.1` calls on. No bound in print falls under `2^-168.8`.

What stays ideal.
* The engine: its functionality deals the coins of a pool (`Statement/Pool`). `Statement/Engine` adds the engine and its terms.
* The dealer draws the key exactly and hands it out. `Statement/Seeded` adds its seeds. It checks the rests of the listed sets, each at the row of its size, and
  honest parties refuse other sets. All blocks under a key have one length, where the specification gives each size its own. `R`, the
  inverse of the chance that a deal passes, is a premise. By the estimates of proofs/glaze.md (Tables 3d and 3e), over 99% pass. `Statement/KeyRate` bounds `R` for a named
  dealer that falls back on further rules. `KeyRateJoined` puts these numbers into the bound.
* Hashes are random oracles on typed inputs with classical calls, and the matrix is uniform and apart from its seed.
* Honest parties draw exactly, in real arithmetic, and a step runs whole on the latest state. Corruption is static.
* The reductions draw exactly, and time is not counted. The sampler for heavy draws is any one that covers the weights up to a remainder.
  A run at the caps calls it with a chance of about 0.23. Plain draws are such a sampler, at the remainder `Z - 1`, which costs `0.23 Qa/2⁷²`.
  `Statement/Heavy` writes out one with the remainder `2⁻²⁷²`, and `Statement/Closed` fixes dealer and sampler.

That honest runs sign is the matter of `Statement/Honest`, `HonestPool` and `HonestWhole`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- The advantages at the end, for the key-only forger `B`: SelfTargetMSIS of ML-DSA-87, with MLWE at `T = N`, and with grid MLWE
under the price of the step to the grid at `T < N`. -/
def hardness {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : ℝ :=
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ Γ.ρ.width.1 Γ.ρ.width.2) (fun a t => do let o ← sample known; accepting B o a (t + image a.2 o.secret)) +
      World.rom.stmsis87 (solving known B)
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    gridStep Γ.ρ (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B))
/-- Rows of the table, a rotation that is near Haar, a sound dealer, a sampler that covers, and the figures and caps of `Statement/Figures`. -/
structure Setting.Specified (Γ : Setting) (n : Numbers) : Prop where
  row : Γ.ρ ∈ rows
  sized : Γ.Δ.OnRows
  rotation : Γ.R.NearHaar
  dealer : Γ.Δ.Sound n.R
  covers : Γ.Covered n.Z n.spill
  caps : n.extracted.realized.AtCaps
/-- **Unforgeability.** `Q` bounds the calls of the hash and of the oracles of sessions in the whole run. -/
def Unforgeable : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 285 + 3 * Q ^ 2 / 2 ^ 513 + 46 * Q / 2 ^ 256 +
    2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- A bound on the calls of all oracles in the run. The solvers make up to `(64 (L + 1) + 2) Qa` hash calls more (`Unforgeable`). -/
def Numbers.total (n : Numbers) : ℕ := n.q + 2 ^ 23 * (n.qM + 1) + 2 ^ 18 * n.Qa
/-- **The bound in print.** The first term is that of the argument, the second that of the check of links, and the third that of failed
honest proofs. At `Qr = 2⁶⁴` and `Qa = 2⁷²` the second and third are `2^-66.7` and `2⁻⁹³`. -/
def Printed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
    2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- The same bound, where `x` stands for the advantages at the end. -/
def Numbers.inPrint (n : Numbers) (Qr : ℕ) (x : ℝ) : ℝ := n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
  2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **With the dealer's seeds**, at the rotation and the rules of the specification. -/
def PrintedSeeded : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) heavy, let Γ : Setting := ⟨ρ, .spec, Δ, Δ.steering, heavy⟩
  ∀ oneKey D (C : Finset (Party ρ)) (n : Numbers) Qr (U : PieceSet ρ) j (A : Adversary (scheme₄ Γ oneKey D) _),
  Δ.OnRows → Δ.Sound n.R → Γ.Covered n.Z n.spill → n.extracted.realized.AtCaps → C ⊆ U.1 → Counted₄ n A → n.total ≤ 2 ^ 180 →
  advantage₄ C n Qr A ≤ seedLoss n D ρ.N + n.inPrint Qr (hardness (Γ := Γ) U
    (forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (unseeded C A)))))
/-- **A rotation that is near Haar is tame.** -/
def NearHaarTame : Prop := ∀ R : Rotation, R.NearHaar → R.Tame

end Glaze.Game
