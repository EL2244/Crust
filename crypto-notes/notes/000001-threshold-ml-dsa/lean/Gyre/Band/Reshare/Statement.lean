import Gyre.Reshare.Quantum
import Gyre.Band.Engine.Statement
/-! # The engine with resharing and wide masks

The ordinary game of `Gyre.Reshare` (a forgery is on a message with no excuse), with its model and its limits (static corruption,
ideal channels, protection over the whole tree of names, no erasure), runs the circuit with wide masks of `Gyre.Band.Engine`. The bound ends in the
game of a single ML-DSA-65 signer that shows all of `t` (`Corollary.lean` ends in the game with `t₁` alone), and in the statistical term of `Gyre.Band`, which is a premise for a fixed ExpandA.
`Gyre/Band/Reshare/Strong` has the strong game. `Gyre.Reshare.Tables` covers this circuit too. To remove the reductions' private oracles for `G` and the pads costs a PRF that is
secure against quantum queries, or tables of limited independence once lengths are capped (`Gyre.Engine.Statement.Quantum`). -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Finset Gyre.Reshare Quantum
open Gyre.Engine (Setup Poly View Coins perMove)
open Gyre.Band.Engine (band openings Outer)
open scoped BigOperators

/-- The forger of the game of `Gyre.Band`. -/
def toBand {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒜 : Adversary p) : Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play band H E (planted band H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜
/-- A forger against the engine with resharing gives a forger in the game of `Gyre.Band`, for one of its key generations. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.game W false (toBand H E g N 𝒜)) +
    (qG + p.T * a) * luck p ∧
  ∀ g, Starts W (toBand H E g N 𝒜) N
/-- Down to the stock signer, with statistical terms alone. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N 𝒜)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
/-- In key generation and signing, but for luck, the shares that honest members of a fit batch open at one transcript lie on polynomials of the committee's degree. -/
def Fits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play band H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ sid : Sid p, ∃ V, sid.1.Fit ∧ ¬ ∃ P : List (Poly p), (∀ c ∈ P, sid.1.com.cut c = c) ∧
      ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (sid.1.com.at · j))) ≤ (qG + p.T * a) * luck p
/-- A resharing keeps the key. But for luck, the shares stored under all fit names with one root lie on polynomials whose secret is
the short `s₁` of the root's public key. -/
def Keeps : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play band H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ x ∈ s.disk, x.2.1.Fit ∧ ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧
      ∀ name : Name p, name.Fit → name.root = x.2.1.root → ∃ P : Fin (5 * 256) → Poly p, ∀ k,
      name.com.cut (P k) = P k ∧ ((∃ j, (s.stored j name).isSome) → P k 0 = modq key.1 k) ∧ ∀ j v, (j, name, v) ∈ s.disk → v k = name.com.at (P k) j)) ≤ (qG + p.T * a) * luck p
/-- Unforgeability for a quantum adversary with `q` queries to the engine's hash in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.game band H E NG N (A.shadow ())) ≤
    ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N (A.shadow ()))) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) +
    (8 * d * q + 2 * (h + p.T * a)) * luck p

variable {p : Setup}
/-- The reduction `toBand` as a layer around the adversary, with `G` and the pads as its private oracles. -/
def bandLayer (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) : Layer Unit (fun _ : Move p => List Fq) (Name p × Bytes × Sig)
    Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × List (Sid p × View p × List Fq) × ℕ
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, [], 0)) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer band H E (planted band H E g N s.1.1.1.1 s.1.1.2 (fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- The reduction answers a query to `G` by one value of a private oracle. So under any layer `L'` with no oracle of its own, it
makes a quantum algorithm `B`, the adversary's own circuit inside the layers' code, of an adversary with `M` classical moves.
The queries and layers stay, and the parties' classical calls are added. The forger of the stock signer is such a layer
(`Gyre.Band.Engine.StaysQuantum`). -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (bandLayer H E g N).run (fun _ => 𝒜) pk = toBand H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (bandLayer (p := p) H E g N) (perMove p)
end Gyre.Band.Reshare
