import Gyre.Engine.Statement.Game
import Gyre.Online.Released.Statement
/-! # Strong unforgeability of the engine

A signature counts as given once an honest member has released its share of the mask `m` of that attempt. Any other valid pair
of message and signature is a forgery, also on a message that was approved. The model is that of `Statement/Game`. -/
noncomputable section
namespace Gyre.Engine.Strong
open Common Gyre.Circuit Classical Finset
open scoped BigOperators
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- What is left of a circuit after the given openings. -/
def fed {α : Type} : Circ PUnit α → List (List Fq) → Circ PUnit α
  | .ask _ k, o :: os => fed (k o) os
  | c, _ => c
/-- The completion of an attempt with the opened value `D` on the message `m`, with no held values: what anyone computes. -/
def publicPart (name : Name p) (x : List Fq × Bytes) : Circ PUnit (Option Sig) :=
  let pk := PK.of (name.rho, E name.rho) name.t
  finish H pk.A name.t 0 ⟨0, 0, 0, 0, fun k => x.1.getD k 0⟩ (take 64 (H (take 64 (H pk.encode) ++ x.2)))
/-- The first two openings of attempt `i` of a set. -/
def pieces (o₁ o₂ : List Fq) (i : ℕ) : List (List Fq) := [(o₁.drop (308 * i)).take 308, (o₂.drop (2816 * i)).take 2816]
/-- The place in its set of the first attempt that passes the test. -/
def accepted (name : Name p) (note : Note) (o₁ o₂ : List Fq) : Option ℕ :=
  (List.range note.length).find? fun i => fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i) matches .ask ..
/-- The values that the honest members' shares hold after the transcript `V`. -/
def value (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (List.range 640).map fun i => ∑ a ∈ G, weight G a * (sharesAt gyre H E ω s sid V a).getD i 0
/-- A set began at `V`, its two joint openings were `o₁` and `o₂`, and a share of the accepted attempt's mask has left. -/
def Given (ω : Coins p) (s : State p) (name : Name p) (m : Bytes) (σ : Sig) : Prop :=
  ∃ w B M j V v note k o₁ o₂ i, let sid : Sid p := (.sign name w B, M); let V' := V ++ [.shown o₁, .shown o₂]
    (node gyre H E ω s sid j V).1 = .show v note k ∧ accepted H E name note o₁ o₂ = some i ∧ (∃ n, (sid, V', n) ∈ s.first) ∧
    (note.getD i ([], [])).2 = m ∧
    fed (publicPart H E name (note.getD i ([], []))) (pieces o₁ o₂ i ++ [value H E ω s sid V']) = .ret (some σ)
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, σ), s, _) ← aside Ask.law
    (𝒜.serve (answer gyre H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure ((← accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ Given H E ω s name m σ ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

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
    pure (out, z', match sid.1 with
      | .sign name .. => if z'.2 = z.1.2 then z.2 else (accepted H E name note o₁ o₂).elim z.2 fun i =>
          (sid, V ++ [.shown o₁, .shown o₂], z.1.2 + i) :: z.2
      | _ => z.2)
def toReleased (g N : ℕ) (𝒜 : Adversary p) : Online.Released.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play gyre H E (late H E g N pk) (([], 0), []) 𝒜

/-- A strong forger against the engine gives one in the online game that counts opened signatures alone. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.Released.game W (toReleased H E g N 𝒜)) + (qG + p.N * a) * luck p ∧
  ∀ g, Online.Released.Starts W (toReleased H E g N 𝒜) N
/-- Down to the stock signer's strong unforgeability, with two terms of ML-DSA-65's own MLWE instance for each attempt. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, (let B := toReleased H E g N 𝒜
      W.suf65 true L (Online.toStock W L (Online.Released.toOnline W B)) +
      ∑ τ ∈ range N, (W.mlwe65 (Online.toMlwe W true L (Online.Released.toOnline W B) τ) + W.mlwe65 (Online.Released.toSearch W B τ))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) +
    (qG + p.N * a) * luck p
end Gyre.Engine.Strong
