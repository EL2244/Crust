import Gyre.Reshare.Statement
import Gyre.Engine.Statement.Quantum
/-! # The engine with resharing against quantum queries to its hash

These are the claims of `Gyre.Engine.Statement.Quantum` for the game with many committees and resharing. A quantum adversary
queries `G` in superposition and drives the parties by classical moves. Pads, channels, tags and digests stay ideal.
To remove the reductions' private oracles for `G` and the pads costs a PRF that is secure against quantum queries, or tables of
limited independence once lengths are capped (`Gyre.Engine.Statement.Quantum`). -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup View Coins Suite gyre Outer perMove)
open scoped BigOperators
variable {p : Setup}

/-- The calls of `G`, and the moves that start or drive a process. -/
abbrev hashes : Move p → Bool := (· matches .hash _)
abbrev driving : Move p → Bool := fun x => !(x matches .hash _ || x matches .pad _)
/-- The bound of `Realizes`, with `e` for luck. -/
def BelowOnline (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline H E g N 𝒜)) + e
/-- The bound of `Unforgeable`, with `e` for luck. -/
def BelowStock (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N L : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + e
/-- Both bounds for each adversary that drives at most `a` steps and gains at most `e` in a search for bad values. -/
def ByRule : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N a : ℕ) (e : ℝ), 0 ≤ e → Law.Calls driving 𝒜 a →
  Search.Resists hashes 𝒜 1 (p.T * a) (luck p) e → BelowOnline H E 𝒜 NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E 𝒜 NG N L e
/-- A quantum adversary with `q` queries to `G` in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a →
  let e := (8 * d * q + 2 * (h + p.T * a)) * luck p
  BelowOnline H E (A.shadow ()) NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E (A.shadow ()) NG N L e
/-- The game answers a query to `G` by one value of a table, with no draw and no change of state, for every circuit and hook. So
the moves of the real game are a mixture over whole tables, in which superposition queries have a meaning (`Quantum.Born`). -/
def Tables : Prop := ∀ (p : Setup) (Γ : Suite) H E (ω : Coins p),
  (∀ (Q σ : Type) (R : Q → Type) (hook : Hook p Q R σ), Law.Pointwise hashes Sum.isRight 1 (answer Γ H E hook ω)) ∧
  ∀ s, Tabled (hosted (Env.random (R := Two (fun _ : Empty => Unit) Ask.Reply) fun | .inl e => e.elim | .inr z => Ask.law z)
    (answer Γ H E (σ := Unit) (fun _ _ _ _ _ v z => pure (v, z)) ω) s) hashes

/-- The reduction `toOnline` as a layer around the adversary, with `G` and the pads as its private oracles. -/
def onlineLayer (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) : Layer Unit (fun _ : Move p => List Fq) (Name p × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × List (Sid p × View p × List Fq) × ℕ
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, [], 0)) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer gyre H E (planted gyre H E g N s.1.1.1.1 s.1.1.2 (fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Online.Shown) (Sum.inr (d, x.2))) s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- The reduction answers a query to `G` by one value of a private oracle. So under any layer `L'` with no oracle of its own, it
makes a quantum algorithm `B`, the adversary's own circuit inside the layers' code, of an adversary with `M` classical moves.
The queries and layers stay, and the parties' classical calls are added. The forger of the stock signer and the distinguishers for MLWE are such layers
(`Gyre.Engine.StaysQuantum`). -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (onlineLayer H E g N).run (fun _ => 𝒜) pk = toOnline H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (onlineLayer (p := p) H E g N) (perMove p)
end Gyre.Reshare
