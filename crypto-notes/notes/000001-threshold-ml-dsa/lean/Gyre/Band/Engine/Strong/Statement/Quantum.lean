import Gyre.Band.Engine.Strong.Statement
import Gyre.Band.Engine.QuantumStock
/-! # The strong form with wide masks, against quantum queries to the engine's hash

These are the claims of `Gyre/Engine/Statement/StrongQuantum` for the circuit with wide masks. Messages to the parties stay classical.
The reduction keeps `G` and the pads as private random oracles, so an efficient form of it takes a quantum-secure pseudorandom
function in their place. That step is in `Gyre/Prf`. Links are ideal (`Gyre.Engine.Statement.Quantum`). `Gyre.Engine.Tables`
says that the game answers queries to `G` from tables. The bounds end in the game with `t` given, and
`QuantumToStock` also in the game with `t₁` alone. -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset Quantum
open Gyre.Band.Engine (band)
open Gyre.Engine.Strong (Memory)
open scoped BigOperators
variable {p : Setup}

/-- The bound of `Realizes`, with `e` for luck. -/
def BelowReleased (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.Released.game W (toReleased H E g N 𝒜)) + e
/-- The bound of `Unforgeable`, with `e` for luck. -/
def BelowStock (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N L : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤
    ∑ g ∈ range NG, W.suf65 true L (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + e
/-- Both bounds for each adversary that drives at most `a` steps and gains at most `e` in a search for bad values. -/
def ByRule : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N a : ℕ) (e : ℝ), p.Ok → 0 ≤ e → Law.Calls driving 𝒜 a →
  Search.Resists hashes 𝒜 1 (p.N * a) (luck p) e → BelowReleased H E 𝒜 NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E 𝒜 NG N L e
/-- A quantum adversary with `q` queries to `G` in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a →
  let e := (8 * d * q + 2 * (h + p.N * a)) * luck p
  BelowReleased H E (A.shadow ()) NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E (A.shadow ()) NG N L e

/-- The reduction `toReleased` as a layer around the adversary, with `G` and the pads as its private oracles. -/
def releasedLayer (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) : Layer Unit (fun _ : Move p => List Fq) (Name p × Bytes × Sig)
    Online.Key (Two (World.plain H E).R Band.Released.Call.Reply) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × Memory p
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, ([], 0), [])) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer band H E (late H E g N s.1.1 s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- What runs a forger of the game on released signatures once, from start to end. -/
abbrev Outer (H : Bytes → Out) (E : Rho → Mat) (J : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer Online.Key (Two (World.plain H E).R Band.Released.Call.Reply) (Bytes × Sig) J RG β
/-- The reduction makes a quantum algorithm `B`, the adversary's own circuit inside the layers' code, with its queries and
layers. The forger of the stock signer is such a layer. -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk) ∧
  Stays hashes (releasedLayer (p := p) H E g N) (perMove p) ∧
  ∀ L, let W := World.plain H E
    ∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = Band.toStock W L (Band.Released.toBand W B)
/-- The code of `Band.Released.toBand`. -/
def keepLayer (H : Bytes → Out) (E : Rho → Mat) :
    Outer H E Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Band.Shown) (Bytes × Sig) :=
  codeLayer pure id ([] : List Band.Shown) (fun _ x xs => match x with
    | .inl y => (·, xs) <$> call (R := Two _ fun _ : Online.Ask => Band.Shown) (Sum.inl y)
    | .inr (.inl x) => (fun r => (Band.Released.early r, xs ++ [r])) <$> call (R := Two _ fun _ : Online.Ask => Band.Shown) (Sum.inr x)
    | .inr (.inr i) => pure ((xs[i]?).bind (·.2.2), xs)) fun _ r => pure r.1
/-- The bound with each term the advantage of a named circuit (`Gyre.Engine.Statement.QuantumStock`). -/
def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByForgers H E L A (releasedLayer H E · N) (fun k => (keepLayer H E).comp (Band.Engine.stockLayer H E L k)) true
    ((World.plain H E).Pr (game H E NG N (A.shadow ())))
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (8 * d * q + 2 * (h + p.N * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Engine.BandStrong
