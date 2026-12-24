import Gyre.Engine.Statement.Strong
import Gyre.Band.Engine.Statement
import Gyre.Band.Released.Statement
/-! # Strong unforgeability of the engine with wide masks

A signature counts as given once an honest member has released its share of the mask `m` of that attempt. Any other valid pair
of message and signature is a forgery, also on a message that was approved. The model is that of `Gyre.Engine`: one committee,
a fixed set of at most `f` corrupt parties, key generation and signing, and ideal channels, signatures, tags, digests and pads.
This file follows `Gyre/Engine/Statement/Strong`. A set has three joint openings. The first two have 308 and 2,816 values for each
attempt, as with short masks. The third holds the bands of its attempts one after another, and the first two fix their lengths
in public. The last opening has the 1,280 values of `m`.

The bound ends in the stock game on ideal draws and decoded signatures that shows all of `t`, the low bits `t₀` among them.
`Strong/Corollary` holds four further claims, for the game with `t₁` alone and for a uniform ExpandA, and `Fips204.Main.canonical`
goes from decoded signatures to bytes. `N` bounds the attempts of all sets that were opened, under all keys together, and `NG`
the key generations that opened a seed. The reduction guesses one of them, so each term but luck is paid `NG` times. The
statistical term is 1 for some matrices, under `N/2^199` in the mean over a uniform ExpandA, and a premise for a fixed one. Each
stock forger draws the coins of all processes, asks for at most `N` signatures, and spends about `L` simulated passes on an attempt,
`208 L^2` at most. A signature takes about 5 attempts in sets of one and 16.5 in sets of 16, so `2^64` signatures need an `N` of
`2^66.4` to `2^68`. Here the adversary calls `G` classically, and `Statement/Quantum` lifts that. -/
noncomputable section
namespace Gyre.Engine.BandStrong
open Common Classical Finset
open Gyre.Circuit (Circ)
open Gyre.Band.Engine (band openings)
open Gyre.Engine.Strong (fed pieces Memory)
open scoped BigOperators
variable {p : Setup} (H : Bytes → Out) (E : Rho → Mat)

/-- The completion of an attempt with the opened value `D` on the message `m`, with no held values: what anyone computes. -/
def publicPart (name : Name p) (x : List Fq × Bytes) : Circ PUnit (Option Sig) :=
  let pk := PK.of (name.rho, E name.rho) name.t
  band.finish H pk.A name.t 0 ⟨0, 0, 0, 0, 0, fun k => x.1.getD k 0⟩ (take 64 (H (take 64 (H pk.encode) ++ x.2)))
/-- The number of values that the next round opens. -/
def width {α : Type} : Circ PUnit α → ℕ | .ask r _ => (gatesOf r).length | _ => 0
/-- The first three openings of attempt `i` of a set. -/
def parts (name : Name p) (note : Note) (o₁ o₂ o₃ : List Fq) (i : ℕ) : List (List Fq) :=
  let size j := width (fed (publicPart H E name (note.getD j ([], []))) (pieces o₁ o₂ j))
  pieces o₁ o₂ i ++ [(o₃.drop (∑ j ∈ range i, size j)).take (size i)]
/-- The place in its set of the first attempt that is accepted. -/
def accepted (name : Name p) (note : Note) (o₁ o₂ o₃ : List Fq) : Option ℕ := (List.range note.length).find? fun i =>
  fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i) matches .ask ..
/-- The values that the honest members' shares hold after the transcript `V`. -/
def value (ω : Coins p) (s : State p) (sid : Sid p) (V : View p) : List Fq :=
  let G : Finset (Party p) := {a | a ∉ p.C ∧ ∃ n ∈ sid.2 a, ∃ y ∈ s.procs[n]?, y.members = some sid.2 ∧ y.view.head? = V.head?}
  (List.range 1280).map fun i => ∑ a ∈ G, weight G a * (sharesAt band H E ω s sid V a).getD i 0
/-- The pair counts as given. A set began at `V`, its joint openings were `o₁`, `o₂` and `o₃`, a share of the mask of its first
accepted attempt has left, and that attempt on the message `m`, completed with the true mask, gives `σ`. -/
def Given (ω : Coins p) (s : State p) (name : Name p) (m : Bytes) (σ : Sig) : Prop :=
  ∃ w B M j V v note k o₁ o₂ o₃ i, let sid : Sid p := (.sign name w B, M); let V' := V ++ [.shown o₁, .shown o₂, .shown o₃]
    (node band H E ω s sid j V).1 = .show v note k ∧ accepted H E name note o₁ o₂ o₃ = some i ∧ (∃ n, (sid, V', n) ∈ s.first) ∧
    (note.getD i ([], [])).2 = m ∧
    fed (publicPart H E name (note.getD i ([], []))) (parts H E name note o₁ o₂ o₃ i ++ [value H E ω s sid V']) = .ret (some σ)
/-- The adversary wins with a valid pair that does not count as given, under a key that an honest party stored, in a run with at
most `NG` key generations that opened `ρ` and at most `N` attempts that were opened. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, σ), s, _) ← aside Ask.law
    (𝒜.serve (answer band H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure ((← accepts (World.plain H E).hash 55 (.of (name.rho, E name.rho) name.t) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    ¬ Given H E ω s name m σ ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)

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
    pure (out, z', match sid.1 with
      | .sign name .. => if z'.2 = z.1.2 then z.2 else (accepted H E name note o₁ o₂ o₃).elim z.2 fun i =>
          (sid, V ++ [.shown o₁, .shown o₂, .shown o₃], z.1.2 + i) :: z.2
      | _ => z.2)
/-- The forger of the game on released signatures. It runs all steps before a lock as they are, on coins of its own. -/
def toReleased (g N : ℕ) (𝒜 : Adversary p) : Band.Released.Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play band H E (late H E g N pk) (([], 0), []) 𝒜

/-- A strong forger against the engine gives one in the game that counts opened signatures alone. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.Released.game W (toReleased H E g N 𝒜)) + (qG + p.N * a) * luck p ∧
  ∀ g, Band.Released.Starts W (toReleased H E g N 𝒜) N
/-- Down to the stock signer's strong unforgeability with `t` given, with statistical terms and luck alone. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game H E NG N 𝒜) ≤
    ∑ g ∈ range NG, W.suf65 true L (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜))) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299 + N * L / 2 ^ 25600 +
      N / 2 ^ 2000) + (qG + p.N * a) * luck p
/-- Each stock forger of `Unforgeable` asks for at most `N` signatures, for every adversary. -/
def Asks : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (g N L : ℕ) pk, let W := World.plain H E
  (Band.toStock W L (Band.Released.toBand W (toReleased H E g N 𝒜)) pk).Calls Sum.isRight N
end Gyre.Engine.BandStrong
