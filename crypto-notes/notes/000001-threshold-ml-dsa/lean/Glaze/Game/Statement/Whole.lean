import Glaze.Game.Statement.Seeded
import Glaze.Game.Statement.Figures

/-! # Glaze: the three layers and the figures, joined

The parties run the session, the pool and the argument of the specification (`scheme₃`), the argument at 192 bits and with no seeds of blocks.
The bound has the figures of the proof. It ends in lattice problems for reductions that run the adversary once and are written out, but for
the sampler of heavy draws. The claims hold for all rules of steering and all rotations that are near Haar, those of the specification
among them. One honest approval of a message excuses a signature on it.

The problems. SelfTargetMSIS is ML-DSA-65's own instance. MLWE has a Gaussian secret with the deviations 7.2 and 1.475, where the standard
has 2.58 on both parts. At `T < N` it is grid MLWE. For tests that rarely accept a uniform vector, as a forger's test does, `Statement/Continuous`
links it to MLWE with continuous errors and `Statement/Integer` to MLWE at the deviations 7.15 and 1.22. None of these is ML-DSA-65's instance.

What stays ideal.
* The engine: its functionality deals the coins of a pool (`Statement/Pool`). `Statement/Engine` adds the engine and its terms.
* The dealer draws the key exactly and hands it out. `Statement/Seeded` adds its seeds. It checks the rests of the listed sets of `T` signers, and
  honest parties refuse other sets. `R`, the inverse of the chance that a deal passes, is a premise. By the estimate in proofs/glaze.md over 98% pass.
  `Statement/KeyRate` bounds `R` for a named dealer that falls back on further rules, and at `T = N` for the specification's rule alone (1.68 to 2.61), and `KeyRateJoined` puts that number into the bound.
* Hashes are random oracles on typed inputs with classical calls, and the matrix is uniform and apart from its seed.
* Honest parties draw exactly, in real arithmetic, and a step runs whole on the latest state. Corruption is static.
* The reductions draw exactly, and time is not counted. The sampler for heavy draws is any one that covers the weights up to a remainder.
  A run at the caps calls it with a chance of about 0.24. Plain draws are such a sampler, at the remainder `Z - 1`, which costs `0.274 Qa/2⁷²`.
  `Statement/Heavy` writes out one with the remainder `2⁻²⁷²`, and `Statement/Closed` fixes dealer and sampler.

That honest runs sign is the matter of `Statement/Honest`, `HonestPool` and `HonestWhole`. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest

/-- The advantages at the end, for the key-only forger `B`: SelfTargetMSIS of ML-DSA-65, with MLWE at `T = N` and grid MLWE at `T < N`. -/
def hardness {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : ℝ :=
  if Γ.ρ.T = Γ.ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ 7.2 1.475) (fun a t => do let o ← sample known; accepting B o a (t + image a.2 o.secret)) +
      World.rom.stmsis65 (solving known B)
  else
    let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
    (1 + 2⁻¹ ^ 16) * (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B))
/-- A row of the table, a rotation that is near Haar, a sound dealer, a sampler that covers, and the figures and caps of the proof. -/
structure Setting.Specified (Γ : Setting) (n : Numbers) : Prop where
  row : Γ.ρ ∈ rows
  rotation : Γ.R.NearHaar
  dealer : Γ.Δ.Sound n.R
  covers : CoversUpTo n.Z n.spill Γ.heavy
  caps : n.extracted.realized.AtCaps
/-- **Unforgeability.** `Q` bounds the calls of the hash and of the oracles of sessions in the whole run. -/
def Unforgeable : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 7.2 * n.Qa / 2 ^ 165 + 2⁻¹ ^ 215 + 3 * Q ^ 2 / 2 ^ 513 + 29 * Q / 2 ^ 256 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- A bound on the calls of all oracles in the run. The solvers make up to `(64 (L + 1) + 2) Qa` hash calls more (`Unforgeable`). -/
def Numbers.total (n : Numbers) : ℕ := n.q + 2 ^ 23 * (n.qM + 1) + 2 ^ 17 * n.Qa
/-- **The bound in print.** The first term is that of the argument, the second that of the check of links, and the third that of failed
honest proofs. At `Qr = 2⁶⁴` and `Qa = 2⁷²` the second and third are `2^-66.7` and `2⁻⁹⁰`. -/
def Printed : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 →
  let B := forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  advantage₃ C n Qr A ≤ n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 +
    2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- The same bound, where `x` stands for the advantages at the end. -/
def Numbers.inPrint (n : Numbers) (Qr : ℕ) (x : ℝ) : ℝ := n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 +
  2 ^ (0.47 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **At `T < N` the bound also ends at MLWE with continuous errors.** -/
def PrintedContinuous : Prop := ∀ (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) Qr (U : PieceSet Γ.ρ) j A,
  Γ.Specified n → C ⊆ U.1 → Counted₃ n A → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  advantage₃ C n Qr A ≤ n.inPrint Qr (hardnessContinuous U
    (forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))))
/-- **The two ends at `T < N`.** For each forger, the advantages on the grid are at most `1 + 2⁻¹⁴` times those at continuous errors. So each bound that
rises with `hardness` holds with `hardnessContinuous` in its place. -/
def EndsLinked : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) B, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → hardness U B ≤ hardnessContinuous U B
/-- **With the dealer's seeds**, at the rotation and the rules of the specification. -/
def PrintedSeeded : Prop := ∀ ρ ∈ rows, ∀ (Δ : Dealer ρ) heavy, let Γ : Setting := ⟨ρ, .spec, Δ, .spec ρ.T ρ.dev₂, heavy⟩
  ∀ oneKey D (C : Finset (Party ρ)) (n : Numbers) Qr (U : PieceSet ρ) j (A : Adversary (scheme₄ Γ oneKey D) _),
  Δ.Sound n.R → CoversUpTo n.Z n.spill heavy → n.extracted.realized.AtCaps → C ⊆ U.1 → Counted₄ n A → n.total ≤ 2 ^ 180 →
  advantage₄ C n Qr A ≤ seedLoss n D ρ.N + n.inPrint Qr (hardness (Γ := Γ) U
    (forger n.extracted.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr (unseeded C A)))))
/-- **A rotation that is near Haar is tame.** -/
def NearHaarTame : Prop := ∀ R : Rotation, R.NearHaar → R.Tame

end Glaze.Game
