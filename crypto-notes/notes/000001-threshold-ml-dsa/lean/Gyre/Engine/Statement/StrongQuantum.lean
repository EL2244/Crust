import Gyre.Engine.Statement.Strong
import Gyre.Engine.Statement.Quantum
/-! # The strong form against quantum queries to the engine's hash

These are the claims of `Statement/Quantum` for the strong game of `Statement/Strong`. The mean over `rho` in the bound is an
assumption on a fixed ExpandA: `2^-394` holds for a uniform matrix alone.
To remove the reductions' private oracles for `G` and the pads costs a PRF that is secure against quantum queries, or tables of
limited independence once lengths are capped (`Gyre.Engine.Statement.Quantum`). -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset Quantum
open scoped BigOperators
variable {p : Setup}

/-- The bound of `Realizes`, with `e` for luck. -/
def BelowReleased (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.Released.game W (toReleased H E g N 𝒜)) + e
/-- The bound of `Unforgeable`, with `e` for luck. -/
def BelowStock (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N L : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (let B := toReleased H E g N 𝒜
      W.suf65 true L (Online.toStock W L (Online.Released.toOnline W B)) +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W B) τ) + W.mlwe65 (Online.Released.toSearch W B τ))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) + e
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
    Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × Memory p
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, ([], 0), [])) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer gyre H E (late H E g N s.1.1 s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- What runs a forger of the game on released signatures once, from start to end. -/
abbrev Outer (H : Bytes → Out) (E : Rho → Mat) (J : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig) J RG β
/-- The three reductions of the strong form make a quantum algorithm `B`, the adversary's own circuit inside their code, with its
queries and layers. -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (releasedLayer (p := p) H E g N) (perMove p) ∧
  ∀ L, let W := World.plain H E
    (∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = Online.toStock W L (Online.Released.toOnline W B)) ∧
    ∀ τ, (∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧
        ∀ B, L'.run B = Function.uncurry (Online.toMlwe W true L (Online.Released.toOnline W B) τ)) ∧
      ∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = Function.uncurry (Online.Released.toSearch W B τ)
end Gyre.Engine.Strong
