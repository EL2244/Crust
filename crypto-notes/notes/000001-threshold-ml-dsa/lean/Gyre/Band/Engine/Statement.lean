import Gyre.Engine.Statement.Quantum
import Gyre.Band.Circuit.Statement
/-! # The engine with wide masks: from parties on a coordinator to the stock signer alone

The engine of `Gyre.Engine` runs the circuit of `Gyre.Band.Circuit`. The model, its ideal parts and the rule for winning are those of
`Gyre.Engine`. All attempts of a set take three joint openings after the message. An attempt whose band is too large opens
nothing in the third.

The bounds end in the stock game that shows all of `t`, and in the statistical term of `Gyre.Band`. That term is 1 for some
matrices, small in the mean over a uniform matrix (`Gyre.Band.Small`), and a premise for a fixed ExpandA. It is paid once for each
of the `NG` key generations, since the reduction guesses the one under attack. This file states the ordinary game, and
`Gyre/Band/Engine/Strong` the strong game. `Gyre/Band/Reshare` adds resharing. `Gyre.Engine.Tables` covers this circuit too.
To remove the reductions' private oracles for `G` and the pads costs a PRF that is secure against quantum queries, or tables of
limited independence once lengths are capped (`Gyre.Engine.Statement.Quantum`). -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Finset Gyre.Engine Quantum
open Gyre.Circuit (Circ)
open scoped BigOperators

/-- The circuit with empty rounds added, so that it has at least `n` rounds. -/
def atLeast {S α : Type} : ℕ → Circ S α → Circ S α
  | 0, c => c
  | n + 1, .ret a => .ask ⟨[], []⟩ fun _ => atLeast n (.ret a)
  | n + 1, .ask r k => .ask r fun o => atLeast n (k o)
/-- The circuit with wide masks. -/
def band : Suite := ⟨155759, 10, 3, Circuit.Ready, fun r => List.ofFn r.d, Circuit.prepare,
  fun H A t s1 r mu => atLeast 3 (Circuit.finish H A t s1 r mu)⟩
/-- The openings of an attempt, with an empty third one if it stops. -/
def openings (d : Vec 6 Fq) (x : Shown) : List (List Fq) :=
  let o := Circuit.openings d x
  o ++ List.replicate (3 - o.length) []
/-- The forger of the game of `Gyre.Band`. It runs all steps before a lock as they are, on coins of its own, which it draws for all `p.procs` processes at the start. -/
def toBand {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒜 : Adversary p) : Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play band H E (planted band H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) ([], 0) 𝒜

/-- A forger against the engine gives a forger in the game of `Gyre.Band`, for one of its key generations. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (Gyre.Engine.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.game W false (toBand H E g N 𝒜)) +
    (qG + p.N * a) * luck p ∧
  ∀ g, Starts W (toBand H E g N 𝒜) N
/-- From the engine to the stock signer. No other hard problem appears, and the loss is statistical. Against quantum queries the stock
assumption is read for algorithms that hold an independent random oracle (`Gyre.Engine.Statement.Quantum`). -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Engine.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N 𝒜)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (qG + p.N * a) * luck p
/-- False shares cannot stop an opening. But for luck, the shares that honest members release at one transcript lie on polynomials
of degree `f`. So once `2f + 1` honest members have released, the rule for `take` accepts these polynomials at each of them. -/
def Fits : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), p.Ok → Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play band H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ sid V, ¬ ∃ P : List (Poly p), ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (·.at j))) ≤ (qG + p.N * a) * luck p
/-- Unforgeability for a quantum adversary with `q` queries to the engine's hash in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h L : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Engine.game band H E NG N (A.shadow ())) ≤
    ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N (A.shadow ()))) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) +
    (8 * d * q + 2 * (h + p.N * a)) * luck p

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
/-- What runs a forger of the game of `Gyre.Band` once, from start to end. -/
abbrev Outer (H : Bytes → Out) (E : Rho → Mat) (J : Type) {G : Type} (RG : G → Type) (β : Type) :=
  Layer Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Shown) (Bytes × Sig) J RG β
/-- The reduction answers a query to `G` by one value of a private oracle. So under any layer `L'` with no oracle of its own, it
makes a quantum algorithm `B`, the adversary's own circuit inside the layers' code, of an adversary with `M` classical moves. The queries and layers stay, and the parties'
classical calls are added. The forger of the stock signer is such a layer, which `QuantumStock` names. -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (bandLayer H E g N).run (fun _ => 𝒜) pk = toBand H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (bandLayer (p := p) H E g N) (perMove p) ∧
  ∀ L, ∃ L' : Outer H E _ _ _, IsEmpty L'.Z ∧ ∀ B, L'.run B = toStock (.plain H E) L B
end Gyre.Band.Engine
