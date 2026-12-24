import Gyre.Engine.Statement.Game
import Quantum.Lift.Statement.Lift
import Common.Hops.Statement.Layers
/-! # The engine against quantum queries to its hash

The hash `G` enters the engine's bound in one way: no honest process may read a bad value of it. This is the game
`Search`, so the bound holds for every adversary at its own gain in that game. A quantum adversary queries `G` in
superposition and drives the parties by classical moves. It enters the game as its shadow (`Quantum.Born`). The hash `H` of
FIPS 204 and ExpandA are fixed functions, which it may hold as circuits. Pads, channels, tags and digests stay ideal.

These claims, and their twins for the strong game, resharing and wide masks, stop at the ideal engine. The step to real links and
digests (`Gyre/Links`) is proved for classical queries alone, since its simulators read the list of queries. Its quantum form is Theorem 5 of
proofs/gyre-links.md. `Gyre/Keyed/Quantum` and `Gyre/Records/Quantum` prove it for ordinary forgery against the typed party, where a
search for 32-byte keys leads the terms of the oracle at 17 of 25.

The reductions keep `G` and the pads as private random oracles. So the assumptions on the stock signer and on MLWE are read for
quantum algorithms that hold a random oracle independent of the instance. `Gyre/Prf` prices their removal. Their
domain is infinite, since transcripts have no bound on their length here, so `Quantum.Unaided` does not apply. With capped lengths,
tables of limited independence cost about `(q + n) (2q + n)` products for `n` classical calls, and a PRF that is secure against quantum queries is a further assumption.
`Statement/QuantumStock` joins the bound with the circuits. -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Quantum
open scoped BigOperators
variable {p : Setup}

/-- The calls of `G`, and the moves that start or drive a process. -/
abbrev hashes : Move p → Bool := (· matches .hash _)
abbrev driving : Move p → Bool := fun x => !(x matches .hash _ || x matches .pad _)
/-- The inequality of `Realizes`, with `e` for luck. `QuantumToStock` adds the count of signing queries. -/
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
def ByRule : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N a : ℕ) (e : ℝ), p.Ok → 0 ≤ e → Law.Calls driving 𝒜 a →
  Search.Resists hashes 𝒜 1 (p.N * a) (luck p) e → BelowOnline H E 𝒜 NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E 𝒜 NG N L e
/-- A quantum adversary with `q` queries to `G` in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a →
  let e := (8 * d * q + 2 * (h + p.N * a)) * luck p
  BelowOnline H E (A.shadow ()) NG N e ∧ ∀ L, 6 ≤ L → BelowStock H E (A.shadow ()) NG N L e
/-- The game answers a query to `G` by one value of a table, with no draw and no change of state, for every circuit and hook. So
the moves of the real game are a mixture over whole tables, in which superposition queries have a meaning (`Quantum.Born`). -/
def Tables : Prop := ∀ (p : Setup) (Γ : Suite) H E (ω : Coins p),
  (∀ (Q σ : Type) (R : Q → Type) (hook : Hook p Q R σ), Law.Pointwise hashes Sum.isRight 1 (answer Γ H E hook ω)) ∧
  ∀ s, Tabled (hosted (Env.random (R := Two (fun _ : Empty => Unit) Ask.Reply) fun | .inl e => e.elim | .inr z => Ask.law z)
    (answer Γ H E (σ := Unit) (fun _ _ _ _ _ v z => pure (v, z)) ω) s) hashes
/-- At 17 of 25 with 8 corrupt parties luck is under `2^-328` for at most `2^18` rows, and under `2^-327` for `2^19`. -/
def SmallAt25 : Prop := ∀ p : Setup, p.N = 25 → p.T = 17 → p.f = 8 →
  (p.rows ≤ 2 ^ 18 → luck p ≤ 1 / 2 ^ 328) ∧ (p.rows ≤ 2 ^ 19 → luck p ≤ 1 / 2 ^ 327)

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
/-- What runs a forger of the online game once, from start to end. -/
abbrev Outer (H : Bytes → Out) (E : Rho → Mat) (J : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) J RG β
/-- A bound on the values of `G` and of pads that the parties read in one move. -/
def perMove (p : Setup) : ℕ := (p.rows * p.N + 1) * p.N
section Shared
variable {Q α I Q' α' J G β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type}
/-- Marks the calls of private oracles. -/
abbrev privately (G Z : Type) : G ⊕ Z → Bool := Sum.elim (fun _ => false) fun _ => true
/-- The adversary's own circuit inside the code of `L` and of `L'`, cut after `n` classical calls of private oracles. -/
def circuit [Nonempty β] (A : Attacker Unit Q R α) (L : Layer Unit R α I R' α') (L' : Layer I R' α' J RG β) (n : ℕ) :=
  (A.through (L.comp L')).trimmed (privately _ _) (Classical.arbitrary β) n
/-- That circuit with its private oracles drawn at random. -/
def played [Nonempty β] (A : Attacker Unit Q R α) (L : Layer Unit R α I R' α') (L' : Layer I R' α' J RG β) (n : ℕ) (j : J) :
    Prog G RG β := aside (L.comp L').ν ((circuit A L L' n).shadow j)
/-- Under each layer `L'` with no oracle of its own, the layer `L` around an adversary with `M` classical moves is that circuit. It keeps
the queries and layers, and adds `c` classical calls for each move. -/
def Stays (o : Q → Bool) (L : Layer Unit R α I R' α') (c : ℕ) : Prop :=
  ∀ (J G β : Type) (RG : G → Type) [Nonempty β] (L' : Layer I R' α' J RG β), IsEmpty L'.Z → ∀ (A : Attacker Unit Q R α) q d h M,
    A.Caps o 1 q d h → Sends o A.shadow M → (circuit A L L' (c * (M + 2) + h)).Caps (privately _ _) 1 q d (c * (M + 2) + h) ∧
      ∀ j, Same (L'.run (L.run A.shadow) j) (played A L L' (c * (M + 2) + h) j)
end Shared
/-- The reduction answers a query to `G` by one value of a private oracle. So under any layer `L'` with no oracle of its own, it
makes a quantum algorithm `B`, the adversary's own circuit inside the layers' code, of an adversary with `M` classical moves. The queries and layers stay, and the parties'
classical calls are added. The forger of the stock signer and the distinguishers for MLWE are such layers, which
`Statement/QuantumStock` names. -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (onlineLayer H E g N).run (fun _ => 𝒜) pk = toOnline H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (onlineLayer (p := p) H E g N) (perMove p) ∧
  ∀ L, (∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = Online.toStock (.plain H E) L B) ∧
    ∀ τ, ∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = Function.uncurry (Online.toMlwe (.plain H E) false L B τ)
end Gyre.Engine
