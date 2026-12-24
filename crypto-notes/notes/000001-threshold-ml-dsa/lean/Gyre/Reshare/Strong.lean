import Gyre.Reshare.Quantum
import Gyre.Engine.Statement.StrongQuantum
/-! # Strong unforgeability of the engine with resharing

A signature counts as given once an honest member of a fit committee on the key's tree has released its share of the mask `m` of
that attempt. Any other valid pair of message and signature is a forgery. The model and its limits are those of
`Gyre.Reshare.Statement`, and the public parts of an attempt are those of `Gyre.Engine.Statement.Strong`.
To remove the reductions' private oracles for `G` and the pads costs a PRF that is secure against quantum queries, or tables of
limited independence once lengths are capped (`Gyre.Engine.Statement.Quantum`). -/
noncomputable section
namespace Gyre.Reshare.Strong
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Party View Coins gyre perMove)
open Gyre.Engine.Strong (fed publicPart pieces accepted Outer)
open scoped BigOperators
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- The key of a name, in the form that the public parts read. -/
def keyOnly (name : Name p) : Engine.Name p := ⟨fun _ => none, [], name.key.1, name.key.2⟩
/-- The values that the honest members' shares hold after the transcript `V`. -/
def value (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (List.range 640).map fun i => ∑ a ∈ G, sid.1.com.weight G a * (sharesAt gyre H E ω s sid V a).getD i 0
/-- Under a fit name with this root a set began at `V`, its two joint openings were `o₁` and `o₂`, and a share of the accepted
attempt's mask has left. -/
def Given (ω : Coins p) (s : State p) (root : Name p) (m : Bytes) (σ : Sig) : Prop :=
  ∃ name w B r M j V v note k o₁ o₂ i, let sid : Sid p := (⟨.sign name w B, r⟩, M); let V' := V ++ [.shown o₁, .shown o₂]
    name.root = root ∧ name.Fit ∧ (node gyre H E ω s sid j V).1 = .show v note k ∧
    accepted H E (keyOnly name) note o₁ o₂ = some i ∧ (∃ n, (sid, V', n) ∈ s.first) ∧ (note.getD i ([], [])).2 = m ∧
    fed (publicPart H E (keyOnly name) (note.getD i ([], []))) (pieces o₁ o₂ i ++ [value H E ω s sid V']) = .ret (some σ)
/-- The adversary wins with a valid pair that was not given, under a protected key that an honest party holds under a fit name. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, σ), s, _) ← aside Ask.law
    (𝒜.serve (answer gyre H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure ((← accepts (World.plain H E).hash 55 (.of (name.key.1, E name.key.1) name.key.2) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    name.Fit ∧ s.Protects name.root ∧ ¬ Given H E ω s name.root m σ ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

/-- The state of the reduction: that of `planted`, and for each set the place of its last opening with the number of its accepted
attempt. -/
abbrev Memory (p : Setup) := (List (Sid p × View p × List Fq) × ℕ) × List (Sid p × View p × ℕ)
/-- `planted` on views alone. At the last opening of a set it asks for the mask of the accepted attempt. -/
def late (g N : ℕ) (pk : Online.Key) (ω : Coins p) :
    Hook p (Empty ⊕ Online.Released.Call) (Two (fun _ => Unit) Online.Released.Call.Reply) (Memory p) := fun s sid j V note v z =>
  match z.2.find? fun y => y.1 = sid ∧ y.2.1 = V with
  | some y => do
    let m ← call (R := Two (fun _ => Unit) Online.Released.Call.Reply) (.inr (.inr y.2.2))
    pure (moved gyre H E ω s sid V j ((List.range 640).map (pack 2 1024 (modq (m.getD 0) + const 288))), z)
  | none => do
    let (out, z') ← planted gyre H E g N pk.1.1 pk.2 (fun x =>
      let d : Vec 6 Fq := fun k => x.1.getD k 0
      (fun u => openings d (u, none)) <$> call (R := Two (fun _ => Unit) Online.Released.Call.Reply) (.inr (.inl (d, x.2))))
      ω s sid j V note v z.1
    let find (W : View p) := (z'.1.find? fun y => y.1 = sid ∧ y.2.1 = W).elim [] (·.2.2)
    let o₁ := find V; let o₂ := find (V ++ [.shown o₁])
    pure (out, z', match sid.1.kind with
      | .sign name .. => if z'.2 = z.1.2 then z.2 else (accepted H E (keyOnly name) note o₁ o₂).elim z.2 fun i =>
          (sid, V ++ [.shown o₁, .shown o₂], z.1.2 + i) :: z.2
      | _ => z.2)
def toReleased (g N : ℕ) (𝒜 : Adversary p) : Online.Released.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play gyre H E (late H E g N pk) (([], 0), []) 𝒜

/-- A strong forger against the engine gives one in the online game that counts opened signatures alone. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.Released.game W (toReleased H E g N 𝒜)) + (qG + p.T * a) * luck p ∧
  ∀ g, Online.Released.Starts W (toReleased H E g N 𝒜) N
/-- Down to the stock signer's strong unforgeability, with two terms of ML-DSA-65's own MLWE instance for each attempt. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (let B := toReleased H E g N 𝒜
      W.suf65 true L (Online.toStock W L (Online.Released.toOnline W B)) +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W B) τ) + W.mlwe65 (Online.Released.toSearch W B τ))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) +
    (qG + p.T * a) * luck p
/-- Both bounds for a quantum adversary with `q` queries to `G` in `d` layers and `h` classical ones. -/
def AgainstQuantum : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a →
  let W := World.plain H E; let 𝒜 := A.shadow (); let e := (8 * d * q + 2 * (h + p.T * a)) * luck p
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.Released.game W (toReleased H E g N 𝒜)) + e ∧
  ∀ L, 6 ≤ L → W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (let B := toReleased H E g N 𝒜
      W.suf65 true L (Online.toStock W L (Online.Released.toOnline W B)) +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W B) τ) + W.mlwe65 (Online.Released.toSearch W B τ))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) + e
/-- The reduction `toReleased` as a layer around the adversary, with `G` and the pads as its private oracles. -/
def releasedLayer (g N : ℕ) : Layer Unit (fun _ : Move p => List Fq) (Name p × Bytes × Sig)
    Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig) where
  σ := (Online.Key × Coins p) × State p × Memory p
  Z := Ask p
  V := Ask.Reply
  ν := Ask.law
  first pk := (fun ω => ((), (pk, ω), ⟨[], [], [], [], []⟩, ([], 0), [])) <$> sample (unif (Coins p))
  host x s := (fun r => (r.1, s.1, r.2)) <$> answer gyre H E (late H E g N s.1.1 s.1.2) s.1.2 x s.2
  last a _ := pure a.2
/-- Under any layer `L'` with no oracle of its own, the reduction makes a quantum algorithm `B`, the adversary's own circuit inside
the layers' code, with its queries and layers. The three reductions of the strong form are such layers
(`Gyre.Engine.Strong.StaysQuantum`). -/
def StaysQuantum : Prop := ∀ (p : Setup) H E (g N : ℕ),
  (∀ (𝒜 : Adversary p) pk, (releasedLayer H E g N).run (fun _ => 𝒜) pk = toReleased H E g N 𝒜 pk) ∧
  Gyre.Engine.Stays hashes (releasedLayer (p := p) H E g N) (perMove p)
end Gyre.Reshare.Strong
