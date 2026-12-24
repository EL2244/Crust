import Ml87.Glaze.Centred.Game.Statement.Whole
import Ml87.Glaze.Joined.Statement.Terms
import Ml87.Glaze.Joined.Statement.Pool
-- A copy of `Glaze.Joined.Statement.Numbers` at the constants of ML-DSA-87.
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
/-- The key is the narrower one of Corollary A3. -/
def Narrow (ρ : Row) : Prop := ρ.width.1 < 1
/-- The deviations of the instance on the grid. -/
def onGridAt (ρ : Row) : ℚ × ℚ := if Narrow ρ then (0.6995, 0.4498) else (0.9995, 0.6622)
/-- **The price of the step to the grid**, in Rényi form: the order 1,024 with a divergence of at most 0.213 on the narrower key, and else the order `2¹⁴` with at most `2^-7.5`. -/
def gridStep (ρ : Row) (x : ℝ) : ℝ := if Narrow ρ then (exp 0.213 * x) ^ (1 - 2⁻¹ ^ 10 : ℝ) else (exp (2 ^ (-7.5 : ℝ)) * x) ^ (1 - 2⁻¹ ^ 14 : ℝ)
/-- **The map** of `Centred/Game/Statement/Grid`, at these deviations. -/
def toOpen (r : Pair) : PMF (Deal ρ × Pair) := do
  let a ← each _ fun i => kept U ρ.width.1 (onGridAt ρ).1 (r.1 i); let b ← each _ fun i => kept U ρ.width.2 (onGridAt ρ).2 (r.2 i)
  let d ← deal ρ; let s := update d.piece U 0
  let o : Deal ρ := ⟨s, fun G => if h : Holds U G then ∑ V with Disjoint V.1 G, s V + (fun i => (a i).1 ⟨G, h⟩, fun i => (b i).1 ⟨G, h⟩) else d.estimate G⟩
  pure (o, (fun i => (a i).2, fun i => (b i).2) + o.secret)
/-- The advantages at the end, for the key-only forger `B`: SelfTargetMSIS of ML-DSA-87, with MLWE at the widths of the key if `T = N`, and with grid MLWE under the price of the step to the grid if
`T < N`. These forms of MLWE are assumptions of their own, and none is the instance of ML-DSA-87. -/
def hardness (B : Deal ρ → Public → P (Bytes × Sig)) : ℝ :=
  if ρ.T = ρ.N then
    let known := (shownDeal U).map (·.1)
    World.rom.mlwe (gauss₂ ρ.width.1 ρ.width.2) (fun a t => do let o ← sample known; accepting B o a (t + image a.2 o.secret)) + World.rom.stmsis87 (solving known B)
  else let σ : ℝ × ℝ := ((onGridAt ρ).1, (onGridAt ρ).2)
    gridStep ρ (gridMlwe σ (fun r a b => do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) +
      World.rom.stmsis87 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) B))
/-- **The end.** Key-only forgery is at most these advantages. -/
def Ends : Prop := ∀ ρ ∈ keys, ∀ (U : PieceSet ρ) B, keyOnly (shownDeal U) B ≤ hardness U B
/-- **The budget** is at most 1 on each key. It is the sum of the precisions of the piece of `U` and of the noises on it, for each `U`. -/
def Budget : Prop := ∀ ρ ∈ keys, ∀ x ∈ [ρ.width.1, ρ.width.2], ρ.budget x ≤ 1 ∧ ∀ U : PieceSet ρ, x ^ 2 * (1 / ρ.piece x + ∑ G : Holder U, 1 / ρ.var G.1 x) = ρ.budget x
/-- **The cost of the map.** Each trial is kept with a chance of at least `1/32`. -/
def Keeps : Prop := ∀ ρ ∈ keys, ρ.T < ρ.N → ∀ (U : PieceSet ρ) r,
  1 / 32 ≤ (trial U ρ.width.1 (onGridAt ρ).1 r).map (·.2) true ∧ 1 / 32 ≤ (trial U ρ.width.2 (onGridAt ρ).2 r).map (·.2) true
/-- **The price of the step in bits.** At an advantage of `2⁻¹⁹²` or more the step costs at most half a bit on the narrower key, and 0.02 bit on the others. -/
def GridCost : Prop := ∀ (ρ : Row) (x : ℝ), 0 ≤ x → gridStep ρ x ≤ 2 ^ (if Narrow ρ then 0.5 else 0.02 : ℝ) * max (2⁻¹ ^ 192) x

end Glaze.Game.Joined
