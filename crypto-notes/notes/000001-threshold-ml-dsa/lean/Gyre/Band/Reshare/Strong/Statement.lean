import Gyre.Reshare.Strong
import Gyre.Band.Engine.Strong.Statement.Quantum
/-! # Strong unforgeability of the engine with resharing and wide masks

A signature counts as given once an honest member of a fit committee on the key's tree has released its share of the mask `m` of
that attempt. Any other valid pair of message and signature is a forgery, also on a message that was approved. The model and its
limits are those of `Gyre.Reshare.Statement`: a fixed corrupt set, protection over the whole tree of names, no erasure, no copy of a
running process's memory, a random oracle `G`, and ideal channels, signatures, tags, digests and pads. No claim replaces the ideal parts by
real ones for the strong game. For the ordinary game `Gyre.Band.Records` does so for channels, signatures, tags and pads, and with typed inputs for digests. The file repeats `Gyre.Reshare.Strong` but for the suite. The public parts of an attempt are those of `Gyre.Band.Engine.Strong`: three joint
openings, and the 1,280 values of `m` last.

The bound ends in the stock game that shows all of `t` (`Corollary.lean` goes on to `t₁` alone), with the statistical terms of
`Gyre.Band.Released`, paid once for each of the `NG` key generations. The statistical term is a premise for a fixed ExpandA. To
remove the reductions' private oracles for `G` and the pads costs a PRF that is secure against quantum queries, or tables of
limited independence once lengths are capped. -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical Finset Quantum
open Gyre.Engine (Setup Party View Coins perMove)
open Gyre.Band.Engine (band openings)
open Gyre.Engine.Strong (fed pieces)
open Gyre.Engine.BandStrong (publicPart parts accepted Outer)
open Gyre.Reshare.Strong (keyOnly Memory)
open scoped BigOperators
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- The values that the honest members' shares hold after the transcript `V`. -/
def value (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (List.range 1280).map fun i => ∑ a ∈ G, sid.1.com.weight G a * (sharesAt band H E ω s sid V a).getD i 0
/-- The pair counts as given. Under a fit name with this root a set began at `V`, its joint openings were `o₁`, `o₂` and `o₃`, a
share of the mask of its first accepted attempt has left, and that attempt on the message `m`, completed with the true mask,
gives `σ`. The party `j` may be any, since a note is built from opened values alone. -/
def Given (ω : Coins p) (s : State p) (root : Name p) (m : Bytes) (σ : Sig) : Prop :=
  ∃ name w B r M j V v note k o₁ o₂ o₃ i, let sid : Sid p := (⟨.sign name w B, r⟩, M); let V' := V ++ [.shown o₁, .shown o₂, .shown o₃]
    name.root = root ∧ name.Fit ∧ (node band H E ω s sid j V).1 = .show v note k ∧
    accepted H E (keyOnly name) note o₁ o₂ o₃ = some i ∧ (∃ n, (sid, V', n) ∈ s.first) ∧ (note.getD i ([], [])).2 = m ∧
    fed (publicPart H E (keyOnly name) (note.getD i ([], []))) (parts H E (keyOnly name) note o₁ o₂ o₃ i ++ [value H E ω s sid V']) =
      .ret (some σ)
/-- The adversary wins with a valid pair that was not given, under a protected key that an honest party holds under a fit name, in a
run with at most `NG` key generations that opened `ρ` and at most `N` attempts that were opened. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, σ), s, _) ← aside Ask.law
    (𝒜.serve (answer band H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure ((← accepts (World.plain H E).hash 55 (.of (name.key.1, E name.key.1) name.key.2) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    name.Fit ∧ s.Protects name.root ∧ ¬ Given H E ω s name.root m σ ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

/-- `planted` on all but the last opening. At the last opening of a set it asks for the mask of the accepted attempt. -/
def late (g N : ℕ) (pk : Online.Key) (ω : Coins p) :
    Hook p (Empty ⊕ Band.Released.Call) (Two (fun _ => Unit) Band.Released.Call.Reply) (Memory p) := fun s sid j V note v z =>
  match z.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => do
    let m ← call (R := Two (fun _ => Unit) Band.Released.Call.Reply) (.inr (.inr y.2.2))
    pure (moved band H E ω s sid V j (List.ofFn fun i => ((m.getD 0 i).val : Fq)), z)
  | none => do
    let (out, z') ← planted band H E g N pk.1.1 pk.2 (fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      (fun u => openings d (u.1, u.2, none)) <$> call (R := Two (fun _ => Unit) Band.Released.Call.Reply) (.inr (.inl (d, x.2))))
      ω s sid j V note v z.1
    let find (W : View p) := (z'.1.find? fun y => y.1 = sid ∧ y.2.1 = W).elim [] (·.2.2)
    let o₁ := find V; let o₂ := find (V ++ [.shown o₁]); let o₃ := find (V ++ [.shown o₁, .shown o₂])
    pure (out, z', match sid.1.kind with
      | .sign name .. => if z'.2 = z.1.2 then z.2 else (accepted H E (keyOnly name) note o₁ o₂ o₃).elim z.2 fun i =>
          (sid, V ++ [.shown o₁, .shown o₂, .shown o₃], z.1.2 + i) :: z.2
      | _ => z.2)
/-- The forger of the game on released signatures. It runs all steps before a lock as they are, on coins of its own. -/
def toReleased (g N : ℕ) (𝒜 : Adversary p) : Band.Released.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play band H E (late H E g N pk) (([], 0), []) 𝒜

/-- A strong forger against the engine gives one in the game on released signatures with wide masks. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.Released.game W (toReleased H E g N 𝒜)) + (qG + p.T * a) * luck p ∧
  ∀ g, Band.Released.Starts W (toReleased H E g N 𝒜) N
/-- The terms of the stock game and the statistical ones, with `e` for luck. -/
def BelowStock (H : Bytes → Out) (E : Rho → Mat) (𝒜 : Adversary p) (NG N L : ℕ) (e : ℝ) : Prop :=
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤
    ∑ g ∈ range NG, W.suf65 true L (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + e
/-- Down to the stock signer's strong unforgeability with `t` given, with luck and statistical terms alone. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  BelowStock H E 𝒜 NG N L ((qG + p.T * a) * luck p)
/-- Each stock forger of `Unforgeable` asks for at most `N` signatures, for every adversary. -/
def Asks : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (g N L : ℕ) pk, let W := World.plain H E
  (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜)) pk).Calls Sum.isRight N
/-- Both bounds for a quantum adversary with `q` queries to `G` in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a →
  let W := World.plain H E; let 𝒜 := A.shadow (); let e := (8 * d * q + 2 * (h + p.T * a)) * luck p
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.Released.game W (toReleased H E g N 𝒜)) + e ∧
  ∀ L, 6 ≤ L → BelowStock H E 𝒜 NG N L e
/-- The reduction `toReleased` as a layer around the adversary, with `G` and the pads as its private oracles. -/
def releasedLayer (g N : ℕ) : Layer Unit (fun _ : Move p => List Fq) (Name p × Bytes × Sig)
    Online.Key (Two (World.plain H E).R Band.Released.Call.Reply) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × Memory p
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, ([], 0), [])) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer band H E (late H E g N s.1.1 s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- Under any layer `L'` with no oracle of its own, the reduction makes a quantum algorithm `B`, the adversary's own circuit inside
the layers' code, with its queries and layers. The forger of the stock signer is such a layer (`Gyre.Engine.BandStrong.StaysQuantum`). -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (releasedLayer (p := p) H E g N) (perMove p)
/-- The bound with each term the advantage of a named circuit, with its signing queries counted, in the game with `t` shown and with
`t₁` alone (`Gyre.Engine.Statement.QuantumStock`). -/
def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  Gyre.Engine.ByForgers H E L A (releasedLayer H E · N)
    (fun k => (Gyre.Engine.BandStrong.keepLayer H E).comp (Band.Engine.stockLayer H E L k)) true
    ((World.plain H E).Pr (game H E NG N (A.shadow ())))
    (NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (8 * d * q + 2 * (h + p.T * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Reshare.BandStrong
