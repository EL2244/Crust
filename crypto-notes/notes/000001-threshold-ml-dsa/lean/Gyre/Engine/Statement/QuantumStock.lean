import Gyre.Engine.Statement.StrongQuantum
import Common.LowBits.Statement
/-! # The bound against a quantum adversary, with each reduction a named circuit

`AgainstQuantum` bounds a quantum adversary by games on programs made from its shadow, and `StaysQuantum` says that such programs
are circuits. Here each term of the bound is the advantage of a named circuit, which keeps the adversary's queries and layers,
and the forger's signing queries are counted. A second bound ends in the game of FIPS 204, which shows `t₁` alone. There the
forger first asks for `n` signatures (`2^38` serve) and runs a solver whose time no claim counts.

The circuits keep `G` and the pads as private random oracles, and the engine's links are ideal (`Statement/Quantum`). -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Quantum
open scoped BigOperators

/-- A layer with no oracle of its own. Its first step gives `k`, which the adversary's input, the host and the last step read. -/
def codeLayer {I Q α J G β κ σ : Type} {R : Q → Type} {RG : G → Type} (pre : J → Prog G RG κ) (key : κ → I) (s₀ : σ)
    (host : κ → (x : Q) → σ → Prog G RG (R x × σ)) (last : κ → α × σ → Prog G RG β) : Layer I R α J RG β :=
  let up {γ : Type} (c : Prog G RG γ) := c.via fun a => call (R := Two RG fun _ : Empty => Unit) (.inl a)
  ⟨κ × σ, Empty, fun _ => Unit, fun _ => .pure (), fun j => up ((fun k => (key k, k, s₀)) <$> pre j),
    fun x s => up ((fun r => (r.1, s.1, r.2)) <$> host s.1 x s.2), fun a s => up (last s.1 (a, s.2))⟩
/-- In every run, under every host, the program makes at most `n` calls that `c` marks. -/
def AtMost {Q α : Type} {R : Q → Type} (c : Q → Bool) (P : Prog Q R α) (n : ℕ) : Prop :=
  ∀ (σ : Type) (h : (x : Q) → σ → PMF (R x × σ)) s, ∀ y ∈ (lawWith (fun x (u : σ × ℕ) =>
    (h x u.1).map fun r => (r.1, r.2, u.2 + (c x).toNat)) P (s, 0)).support, y.2.2 ≤ n

instance : Nonempty Sig := ⟨⟨[], 0, fun _ => true⟩⟩
variable (H : Bytes → Out) (E : Rho → Mat) (L : ℕ)
/-- What answers the signer's calls. -/
abbrev Signer := Two (World.plain H E).R fun _ : Bytes => Option Sig
/-- The first step of `LowBits.reduce`: `n` probes, and the key with the `t₀` that the solver gives. -/
def probes (pre : Bytes) (S : LowBits.Solver) (n : ℕ) (k : Online.Key) : Prog _ (Signer H E) Online.Key :=
  (fun rows => (k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption))) <$> each n fun _ => LowBits.probe (.plain H E) pre k
/-- The code of `Online.toStock`, after a first step that gives the key. -/
def stockLayer (first : Online.Key → Prog _ (Signer H E) Online.Key) : Outer H E Online.Key (Signer H E) (Bytes × Sig) :=
  let hash (x : Bytes) := LowerBounds.Exact.up (.plain H E) ((World.plain H E).hash x)
  codeLayer first id () (fun pk x u => (·, u) <$> match x with
    | .inl y => call (R := Signer H E) (Sum.inl y)
    | .inr (_, m) => do
      Prod.fst <$> Online.simulated hash L pk.1.2 pk.2 (call (R := Signer H E) (Sum.inr m)) (← digest hash (.of pk.1 pk.2) m))
    fun _ r => pure r.1
/-- The code of `Online.toMlwe` for attempt `τ`. -/
def mlweLayer (strong : Bool) (τ : ℕ) : Outer H E ((Rho × Mat) × Vec 6 Fq) (World.plain H E).R Prop :=
  let W := World.plain H E
  codeLayer (fun j => sample Stock.key >>= fun s => (j, s, ·) <$> sample Online.widening)
    (fun k => (k.1.1, image k.1.1.2 k.2.1)) ([] : Online.Log)
    (fun k x log =>
      let a := k.1.1; let s := k.2.1; let t := image a.2 s
      let answer (j : ℕ) (d : Vec 6 Fq) (m mu : Bytes) : W.Prog (Online.Shown × Option Sig) :=
        if j < τ then Online.simulated W.hash L a.2 t (Stock.sign W.hash 55 L a s m) mu
        else if j = τ then do
          let (v, _, c) ← Online.view W.hash a.2 s (k.1.2 + image a.2 k.2.2) d mu
          pure ((← if Online.Passes t c v then Online.failing W.hash t mu 127 else pure v, none), none)
        else Online.attempt W.hash a.2 s d mu
      match x with
      | .inl y => (·, log) <$> call y
      | .inr (d, m) => do
        let r ← answer log.length d m (← digest W.hash (.of a t) m)
        pure (r.1, (m, r.2) :: log))
    fun k r => do pure ((← accepts W.hash 55 (.of k.1.1 (image k.1.1.2 k.2.1)) r.1.1 r.1.2) ∧
      if strong then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ r.2.map Prod.fst)
/-- The code of `Online.Released.toOnline`. -/
def keepLayer : Strong.Outer H E Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) :=
  codeLayer pure id ([] : List Online.Shown) (fun _ x xs => match x with
    | .inl y => (·, xs) <$> call (R := Two _ fun _ : Online.Ask => Online.Shown) (Sum.inl y)
    | .inr (.inl x) => (fun r => (r.1, xs ++ [r])) <$> call (R := Two _ fun _ : Online.Ask => Online.Shown) (Sum.inr x)
    | .inr (.inr i) => pure ((xs[i]?).bind (·.2), xs)) fun _ r => pure r.1
/-- The code of `Online.Released.toSearch` for attempt `τ`. -/
def searchLayer (τ : ℕ) : Strong.Outer H E ((Rho × Mat) × Vec 6 Fq) (World.plain H E).R Prop :=
  let W := World.plain H E
  codeLayer (fun j => sample Stock.key >>= fun s => (j, s, ·) <$> sample Online.widening)
    (fun k => (k.1.1, image k.1.1.2 k.2.1)) ([] : List Online.Released.Entry)
    (fun k x es =>
      let a := k.1.1; let s := k.2.1
      let answer (j : ℕ) (d : Vec 6 Fq) (mu : Bytes) : W.Prog (Online.Shown × Option Sig) :=
        if j = τ then (fun x => ((x.1, none), none)) <$> Online.view W.hash a.2 s (k.1.2 + image a.2 k.2.2) d mu
        else Online.attempt W.hash a.2 s d mu
      match x with
      | .inl y => (·, es) <$> call y
      | .inr (.inl (d, m)) => do
        let r ← answer es.length d (← digest W.hash (.of a (image a.2 s)) m)
        pure (r.1.1, es ++ [⟨m, r.1, r.2, false⟩])
      | .inr (.inr i) => pure (Online.Released.openAt i es))
    fun k r => pure (∃ x ∈ r.2[τ]?, ¬ x.opened ∧
      Online.Released.Near k.1.1.2 (k.1.2 + image k.1.1.2 k.2.2) (Online.Released.implied x.shown.1 r.1.2.z))
/-- The stock game, ordinary or strong, with all of `t` shown or `t₁` alone. -/
def stockGame (strong full : Bool) (B : Online.Key → Prog _ (Signer H E) (Bytes × Sig)) : ℝ :=
  if strong then (World.plain H E).suf65 full L B else (World.plain H E).euf65 full L B
/-- The loss of the step to the game with `t₁` alone. -/
def lowLoss (pre : Bytes) (n : ℕ) : ℝ := LowBits.atypical (.plain H E) pre Stock.key L + LowBits.cone n + n / 2 ^ 512

section Joined
variable {Q α Q' : Type} {R : Q → Type} {R' : Q' → Type} (A : Attacker Unit Q R α)
  (on : ℕ → Layer Unit R α Online.Key R' (Bytes × Sig))
  (stock : (Online.Key → Prog _ (Signer H E) Online.Key) → Layer Online.Key R' (Bytes × Sig) Online.Key (Signer H E) (Bytes × Sig))
/-- The chance `x` is at most the advantages of the forger circuits of the `NG` key generations, and `rest`. Each circuit has `q` queries in
`d` layers and `c` classical private calls, and asks for at most `N` signatures, or `N + n` in the game with `t₁` alone. -/
def ByForgers (strong : Bool) (x rest : ℝ) (NG N q d c : ℕ) : Prop := ∀ (pre : Bytes) (S : LowBits.Solver) (n : ℕ),
  let low := probes H E pre S n
  let F g first : Online.Key → Prog _ (Signer H E) (Bytes × Sig) := played A (on g) (stock first) c
  x ≤ ∑ g ∈ range NG, stockGame H E L strong true (F g pure) + rest ∧
  x ≤ ∑ g ∈ range NG, stockGame H E L strong false (F g low) + NG * lowLoss H E L pre n + rest ∧
  ∀ g, (circuit A (on g) (stock pure) c).Caps (privately _ _) 1 q d c ∧ (circuit A (on g) (stock low) c).Caps (privately _ _) 1 q d c ∧
    ∀ k, AtMost Sum.isRight (F g pure k) N ∧ AtMost Sum.isRight (F g low k) (N + n)
end Joined
/-- The same with short masks, where the distinguisher circuits for MLWE join the bound. -/
def ByCircuits {Q α : Type} {R : Q → Type} (A : Attacker Unit Q R α)
    (on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig))
    (x e : ℝ) (NG N q d c : ℕ) : Prop :=
  ByForgers H E L A on (stockLayer H E L) false x (∑ g ∈ range NG, ∑ τ ∈ range N,
      (World.plain H E).mlwe65 (Function.curry (played A (on g) (mlweLayer H E L false τ) c)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + e) NG N q d c ∧
  ∀ g τ, (circuit A (on g) (mlweLayer H E L false τ) c).Caps (privately _ _) 1 q d c
/-- The same for the strong game, with two distinguisher circuits for each attempt. -/
def ByStrongCircuits {Q α : Type} {R : Q → Type} (A : Attacker Unit Q R α)
    (on : ℕ → Layer Unit R α Online.Key (Two (World.plain H E).R Online.Released.Call.Reply) (Bytes × Sig))
    (x e : ℝ) (NG N q d c : ℕ) : Prop :=
  let W := World.plain H E; let first τ := (keepLayer H E).comp (mlweLayer H E L true τ)
  ByForgers H E L A on (fun k => (keepLayer H E).comp (stockLayer H E L k)) true x (∑ g ∈ range NG, ∑ τ ∈ range N,
      (W.mlwe65 (Function.curry (played A (on g) (first τ) c)) + W.mlwe65 (Function.curry (played A (on g) (searchLayer H E τ) c))) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299 + N * L / 2 ^ 25600 + N / 2 ^ 13000) + e)
    NG N q d c ∧
  ∀ g τ, (circuit A (on g) (first τ) c).Caps (privately _ _) 1 q d c ∧ (circuit A (on g) (searchLayer H E τ) c).Caps (privately _ _) 1 q d c

/-- A quantum adversary with `q` queries to `G` in `d` layers, `h` classical ones, and `M` other moves, of which `a` drive a process. -/
def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByCircuits H E L A (onlineLayer H E · N) ((World.plain H E).Pr (game gyre H E NG N (A.shadow ())))
    ((8 * d * q + 2 * (h + p.N * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
/-- The same for the strong game. -/
def Strong.QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByStrongCircuits H E L A (Strong.releasedLayer H E · N) ((World.plain H E).Pr (Strong.game H E NG N (A.shadow ())))
    ((8 * d * q + 2 * (h + p.N * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Engine
