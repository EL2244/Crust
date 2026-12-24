import Flurry.Statement.GridGame
/-! # The simulator with samplers of finite precision

The simulator of `toKeyGrid` and `Strong.toSis` draws exact Gaussians and exactly uniform values. Here each of its draws comes
from a sampler that may be off by `ε` in distance and gives no value that the exact distribution cannot give. A move that is
no hash call makes at most `N + 3` draws, so over `n` such moves the solvers' advantages move by at most `((N + 3) n + 1) ε`, twice
that for MLWE. The adversary's own draws, the algorithms of the identity signature and the KEM, and the private oracles
stay as they are. Hash calls and the last check draw nothing. The work of the samplers is not counted. The
specification's own sampler is near the Gaussians by a ratio of `1 + 2^-77` in one direction, and is no such sampler. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
variable {G : Setting} {Q Z σ α φ : Type} {R : Q → Type} {V : Z → Type}

/-- A sampler for each distribution. -/
abbrev Sampler := (β : Type) → PMF β → PMF β
/-- Each sampler is within `ε` of its distribution, and inside its support. Only the distributions that the simulator draws from
matter, and the others may stay as they are. -/
def Sampler.Near (f : Sampler) (ε : ℝ) : Prop := ∀ β (χ : PMF β), statDist χ (f β χ) ≤ ε ∧ (f β χ).support ⊆ χ.support
/-- The program with each draw made by the sampler. -/
def redraw (f : Sampler) : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw χ k => .draw (f _ χ) fun b => redraw f (k b)
  | .ask x k => .ask x fun r => redraw f (k r)
/-- `play`, with `ρ` and the draws of the parties' steps made by the samplers. -/
def playBy (f : Sampler) (c : Code G σ R) (A : Mat) (s : σ) (𝒜 : Player G φ) (last : Last G φ σ R α) : Prog Q R α := do
  let rho ← sample (f _ (unif _)); let (o, s) ← (𝒜 rho A).serve (fun x s => redraw f ((step c rho A x).run s)) (.empty, s)
  let (r, s') ← last rho o s.2; pure (r s.1 s')
/-- **To MLWE:** `toKeyGrid` with the samplers `f` in the simulator. -/
def toKeyBy (f : Sampler) (Γ : Grid) (a1 a2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) :
    World.rom.Distinguisher (Vec 6 Fq) := (G.machine a1 a2).onGrid Γ fun A t => let c := sim A (leaking A τ t)
  aside Own.law (playBy f (guard c) A .empty 𝒜 (reading c A (wonAt E τ)))
/-- **To SelfTargetMSIS:** `Strong.toSis` with the samplers `f` in the simulator. -/
def toSisBy (f : Sampler) {G : Setting} {w : ℕ} (𝒜 : Player G (Strong.Many G w)) (τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) :
    World.rom.Prog World.Target := let c := sim a.2 (solo (target a.2 t τ))
  aside Own.law (playBy f (guard c) a.2 .empty 𝒜 (Strong.readingAll c a.2 fun o _ x _ K =>
    (((List.ofFn fun i => ((x i).1, (x i).2.1, (o.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD
      ([], 0, 0) : World.Target)))
/-- **The samplers serve,** against any player with at most `n` moves that are no hash calls, the shadow of a quantum adversary
included. -/
def SamplersServe : Prop := ∀ (G : Setting) (f : Sampler) (ε : ℝ), f.Near ε → ∀ n qD v τ,
  (∀ Γ a1 a2 (E : Event G) 𝒜, Sends 𝒜 n qD v → |World.rom.mlwe65 (toKeyGrid Γ a1 a2 E 𝒜 τ) -
    World.rom.mlwe65 (toKeyBy f Γ a1 a2 E 𝒜 τ)| ≤ 2 * (((G.N + 3) * n + 1) * ε)) ∧
  ∀ w (𝒜 : Player G (Strong.Many G w)), Sends 𝒜 n qD v →
    |World.rom.stmsis65 (Strong.toSis 𝒜 τ) - World.rom.stmsis65 (toSisBy f 𝒜 τ)| ≤ ((G.N + 3) * n + 1) * ε
/-- For a classical adversary with at most `q` hash calls on each path whose draws can occur, on any replies, the solvers on the grid call `H` at most as
often as the counts of `Hosts` and `Setup.Calls` say. The composite with the set-up is counted only around a quantum adversary, in `SamplerSolvers`. -/
def SamplerCalls : Prop := ∀ (G : Setting) (f : Sampler) (ε : ℝ), f.Near ε → ∀ q qS qD v τ a t,
  (∀ Γ a1 a2 (E : Event G) 𝒜, (∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) → Sends 𝒜 qS qD v →
    Law.Calls (fun _ => true) (toKeyGrid Γ a1 a2 E 𝒜 τ a t) (q + 3 * qS + 7) ∧
    Law.Calls (fun _ => true) (toKeyBy f Γ a1 a2 E 𝒜 τ a t) (q + 3 * qS + 7)) ∧
  ∀ w (𝒜 : Player G (Strong.Many G w)), (∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) → Sends 𝒜 qS qD v →
    Law.Calls (fun _ => true) (toSisBy f 𝒜 τ a t) (q + 3 * qS + 7 * w)
namespace Setup
/-- **Both bounds in numbers, with the grid and the samplers at 512 places.** The printed terms are those of `GridFigures` and
`GridQuantumFigures`, since the samplers add under `2^-370`. -/
def SamplerFigures : Prop := ∀ Γ : Grid, Γ.Serves → ∀ f : Sampler, f.Near (1 / 2 ^ 512) →
  FiguresWith (toKeyBy f Γ 25 6) (toSisBy f) (1.01 / 2 ^ 127 + 1 / 2 ^ 260) ∧
  QuantumFiguresWith (toKeyBy f Γ 25 6) (toSisBy f) (1 / 2 ^ 155)
/-- **Both solvers are quantum programs** around a quantum adversary, with the counts and tables of `Solvers`. -/
def SamplerSolvers : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig]
  (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI → ∀ (f : Sampler) ε, f.Near ε → ∀ τ,
  let n := 8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w
  (∀ Γ a1 a2, Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
    toKeyBy f Γ a1 a2 Strong.Past (Strong.wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2) Tables.size Tables.Same 2 n) ∧
  Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSisBy f (toIdeal (I := I) (w := w) S 𝒜) τ i.1 i.2)
    Tables.size Tables.Same 2 n
end Setup
end Flurry
