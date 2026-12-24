import Gyre.Engine.Statement.Game
/-! # The engine's theorem for any signing circuit

A circuit is *good* if it applies only linear maps to held values, opens only plain values after the message, in a fixed number of joint rounds (one or more)
and at most one further round, and lets its hidden
values be redrawn by a bijection that keeps all openings of the preparation. For a good circuit the engine gives the *middle game*,
in which a key and the hidden values of each attempt are drawn afresh, and only the openings after the message read them.

The middle game is no hardness assumption. For the Gyre circuit, which is good (`gyreGood`), it equals the online game of the reduction,
and `Realizes` and `Unforgeable` of `Statement/Game` go on from there. `Gyre.Band.Engine` does the same for band opening. -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
open scoped BigOperators
variable {p : Setup} {S α : Type}

/-- Every round on every branch has no gate, there are at least `lo` rounds, and at most `hi`. -/
def PlainRounds : Circ S α → ℕ → ℕ → Prop
  | .ret _, lo, _ => lo = 0
  | .ask r k, lo, hi => r.gates = [] ∧ 0 < hi ∧ ∀ o, PlainRounds (k o) (lo - 1) (hi - 1)
/-- What the engine needs of a signing circuit. -/
structure Suite.Good (Γ : Suite) where
  map : {S S' : Type} → (S → S') → Γ.Ready S → Γ.Ready S'
  pub_map : ∀ {S S' : Type} (φ : S → S') r, Γ.pub (map φ r) = Γ.pub r
  prepare_map : ∀ (S S' : Type) [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
    (φ : S →ₗ[Fq] S'), φ 1 = 1 → ∀ A τ, Γ.prepare A (φ ∘ τ) = (Γ.prepare A τ).image φ (Option.map (map φ))
  finish_map : ∀ (S S' : Type) [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
    (φ : S →ₗ[Fq] S'), φ 1 = 1 → ∀ H A t s1 r mu, Γ.finish H A t (φ ∘ s1) (map φ r) mu = (Γ.finish H A t s1 r mu).image φ id
  joint_pos : 0 < Γ.joint
  plain : ∀ (S : Type) [AddCommGroup S] [Module Fq S] [One S] H A t (s1 : Vec 5 S) r mu,
    PlainRounds (Γ.finish H A t s1 r mu) Γ.joint (Γ.joint + 1)
  (Draw : Type) [fin : Fintype Draw] [inh : Nonempty Draw]
  ready : Mat → List Fq → Draw → Γ.Ready Fq
  redraw : Mat → (Fin Γ.len → Fq) × Draw ≃ (Fin Γ.len → Fq) × Draw
  redraw_run : ∀ A τ δ, (Γ.prepare A (redraw A (τ, δ)).1).run =
    ((Γ.prepare A τ).run.1, (Γ.prepare A τ).run.2.map fun r => ready A (Γ.pub r) δ)
  pub_ready : ∀ A τ δ, ∀ r ∈ (Γ.prepare A τ).run.2, Γ.pub (ready A (Γ.pub r) δ) = Γ.pub r

/-- What a fresh attempt opens. -/
def opensOf {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (k : KeyDraw) (x : List Fq × Bytes) (δ : G.Draw) :
    List (List Fq) :=
  let A := E k.2.2; let t := image A k.key
  (Γ.finish H A t (modq k.key.1) (G.ready A x.1 δ) (take 64 (H (take 64 (H (PK.of (k.2.2, A) t).encode) ++ x.2)))).run.1
/-- The hook of the middle game: `planted` on the key `k`, where call number `j` reads the draw `δ j`, with a log of messages. -/
def eager {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (k : KeyDraw) (δ : ℕ → G.Draw) (ω : Coins p) :
    Hook p Empty (fun _ => Unit) ((List (Sid p × View p × List Fq) × ℕ) × ℕ × List Bytes) := fun s sid j V note v z =>
  (fun y => (y.1.1, y.1.2, y.2)) <$>
    (planted (Q := List Fq × Bytes) (R := fun _ => List (List Fq)) Γ H E g N k.2.2 (image (E k.2.2) k.key) call ω s sid j V note v
      z.1).serve (fun x (l : ℕ × List Bytes) => pure (opensOf G H E k x (δ l.1), l.1 + 1, x.2 :: l.2)) z.2
/-- The middle game on given coins, key and draws. -/
def middle {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒜 : Adversary p) (ω : Coins p) (k : KeyDraw)
    (δ : Fin N → G.Draw) : Prog Empty (fun _ => Unit) ((Name p × Bytes × Sig) × State p × (List (Sid p × View p × List Fq) × ℕ) × ℕ × List Bytes) :=
  aside Ask.law (𝒜.serve (answer Γ H E (eager G H E g N k (fun j => if h : j < N then δ ⟨j, h⟩ else G.inh.some) ω) ω)
    (⟨[], [], [], [], []⟩, ([], 0), 0, []))
/-- The stock verifier under a fixed hash, as a proposition. -/
def Valid (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) (s : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s) = 1
/-- The chance of a win in the middle game, over uniform coins, key and draws. -/
def middleWins {Γ : Suite} (G : Γ.Good) (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒜 : Adversary p) : ℝ :=
  letI := G.fin; letI := G.inh
  Env.closed.Pr do
    let x ← sample (unif (Coins p × KeyDraw × (Fin N → G.Draw)))
    let y ← middle G H E g N 𝒜 x.1 x.2.1 x.2.2
    pure (Valid H (x.2.1.2.2, E x.2.1.2.2) (image (E x.2.1.2.2) x.2.1.key) y.1.2.1 y.1.2.2 ∧ y.1.2.1 ∉ y.2.2.2.2)
/-- A forger against the engine wins the middle game of one of its key generations, up to luck. -/
def ToMiddle : Prop := ∀ (p : Setup) (Γ : Suite) (G : Γ.Good) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → Bounded 𝒜 qG a →
  (World.plain H E).Pr (game Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, middleWins G H E g N 𝒜 + (qG + p.N * a) * luck p
end Gyre.Engine
