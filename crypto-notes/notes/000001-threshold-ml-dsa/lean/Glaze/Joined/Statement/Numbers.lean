import Glaze.Centred.Game.Statement.Whole
import Glaze.Joined.Statement.Terms
import Glaze.Joined.Statement.Pool
/-! # The joined form: counts, figures and the ends

What the claims of all layers share. Letters: `q` oracle calls of the adversary and `qM` other moves, `Qa` attempts in pools, `Qs` answered blocks, `m = N - T + 1`, and `L` rounds of the simulator's loop. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image

/-- The figures of one claim: `R` for the key check, the figures of `Chances` and `Releases`, the order `α`, the counts, and the mass that the sampler for heavy draws may leave out. -/
structure Numbers where (R Z tail fail rare α : ℝ) (Qa Qs L q qM : ℕ) (spill : ℝ := 0)
/-- The sampler of each row serves at this row. -/
def Setting.Covered (Γ : Setting) (Z s : ℝ) : Prop := ∀ r, Covers (Γ.line r) Z s (Γ.heavy r)
/-- The rows are lines of the table, and the figures bound what they name at each of them. -/
structure Setting.Fits (Γ : Setting) (n : Numbers) : Prop where
  lines : Γ.OnLines
  dealer : Γ.Sound n.R
  chances : ∀ r, Chances (Γ.line r) Γ.R n.Z n.tail n.fail ∧ (Γ.line r).Releases n.rare
  covers : Γ.Covered n.Z n.spill
  order : 2 ≤ n.α ∧ n.α ≤ 2 ^ 14 ∧ 0 ≤ n.rare ∧ 2 ^ 9 ≤ n.L
variable {Γ : Setting} {τ : Testing} {S : Session Γ} (n : Numbers) (C : Finset (Party Γ.ρ))
/-- The chance of a forgery over the check. The adversary makes at most `q` oracle calls and starts at most `qM` steps of honest parties on each path. Its calls of the check are not counted. -/
def advantage (A : Adversary (scheme Γ) (Forgery (types Γ))) : ℝ := let M := model Γ n.Qa n.Qs; M.adv (world Γ).env C (M.unapproved 0) A
def Counted {α : Type} (A : Adversary (scheme Γ) α) : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (· matches .step ..) (A x) n.qM
/-- The chance of a forgery over session and board, with at most `q` oracle calls and `qM` other moves. -/
def advantage₂ (A : Adversary (scheme₂ Γ τ S) (Forgery (types Γ))) : ℝ := let M := model₂ Γ τ S n.Qa n.Qs; M.adv (world₂ Γ).env C (M.unapproved 0) A
def Counted₂ {α : Type} (A : Adversary (scheme₂ Γ τ S) α) : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM

variable {ρ : Row} (U : PieceSet ρ)
/-- What the forger sees of a deal: all pieces but that of `U`, and all estimates. -/
def seen (d : Deal ρ) : Deal ρ := ⟨update d.piece U 0, d.estimate⟩
/-- One deal with no check, as the forger sees it, beside the key. -/
def shownDeal : PMF (Deal ρ × Pair) := (keyed ρ).map fun d => (seen U d.1, d.2)
/-- The advantages at the end, for the key-only forger `B`: grid MLWE and SelfTargetMSIS of ML-DSA-65, under the price of the step to the grid. All four rows have `T < N`. The map and the problems are those of
`Centred/Game/Statement/Grid`. -/
def hardness (B : Deal ρ → Public → P (Bytes × Sig)) : ℝ := let σ : ℝ × ℝ := (ρ.grid.1, ρ.grid.2)
  gridStep ρ (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B))
/-- **The end.** Key-only forgery is at most these advantages. -/
def Ends : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ (U : PieceSet ρ) B, keyOnly (shownDeal U) B ≤ hardness U B

end Glaze.Game.Joined
