import Flurry.Statement.OneTarget
import Flurry.Statement.Samplers
/-! # The solvers for one target at finite precision

The reduction `OneTarget.toMlwe` keeps a distribution over real vectors. As for `Machine.toMlwe`, one sample serves in its place
(`OneSample`), and a program that draws integers and keeps one vector has nearly the same advantage (`OnGrid`). The walk is that of
`Flurry.Statement.Grid`, with the same limits, and only the start differs. The cost reads the bound `cap` on the hints of one key.
The run keeps a margin of precision (`Stays`), so a fixed number of stored places is enough. Last, the simulator's draws, the shifts
and the planted keys come from samplers of finite precision, in the sense and with the limits of `Flurry.Statement.Samplers`. The bounds
on the grid are stated for the rows of the specification. -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function MeasureTheory Ladder Strong Setup
variable {G : Setting}

/-- **One sample serves,** in exact arithmetic and for classical players. -/
def OneSample : Prop := ∀ M : Machine, M.Fits → ∀ σ1 σ2 (D : Hinted Prop) a b, World.rom.Pr (toMlwe M σ1 σ2 D a b) =
  (∫⁻ e, mean (rest M σ1 σ2 e) fun ν => M.lift D a.2 (fracPart e) (b + image a.2 ν) ∂(normal 5 M.a1).prod (normal 6 M.a2)).toReal
/-- The start of `toMlwe` at a point `e` of the grid. It gives `ν + j` and the first state. -/
def start (M : Machine) (σ1 σ2 : ℝ) (Γ : Grid) : PMF (Pair × Walk) := do
  let g ← Γ.draw (cells Γ.p M.a1 M.a2); let e := gridPoint Γ.p g
  let ν ← Γ.draw (rest M σ1 σ2 e); let j ← Γ.draw (M.wide e)
  pure (ν + j, ⟨M.first, Γ.keep [j, g] [] M.first (M.copy j e), [j, g], []⟩)
/-- **The reduction on the grid.** It forwards calls of `H` and runs the player once. -/
def onGrid (M : Machine) (σ1 σ2 : ℝ) (Γ : Grid) (D : Hinted Prop) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← sample (start M σ1 σ2 Γ)
  beside (M.walk Γ) (D a.2 (b + image a.2 x.1)) x.2
/-- **The grid serves.** The two advantages differ by at most the cost of `cap` hints. -/
def OnGrid : Prop := ∀ M : Machine, M.Fits → ∀ σ1 σ2, Splits M σ1 σ2 → ∀ n cap, Caps M n cap → ∀ S, M.Under S →
  ∀ Γ : Grid, Γ.Ok → ∀ D : Hinted Prop, (∀ A t, Law.Calls (idle n) (D A t) 0) →
  |mlweG σ1 σ2 (toMlwe M σ1 σ2 D) - mlweG σ1 σ2 (onGrid M σ1 σ2 Γ D)| ≤ cutting Γ.p cap S
/-- **To MLWE-G, for the key with the number `τ`, on the grid `Γ`.** -/
def toKeyGrid (Γ : Grid) (a1 a2 σ1 σ2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  onGrid (G.machine a1 a2) σ1 σ2 Γ (toLeak E 𝒜 τ)
/-- **The solver's run keeps the margin,** in the sense of `Flurry.Stays`, and the rows spare `2^-26` at the widths 25.28 and 6. The flag
watches the leak machine alone, and not the refusal in `leaking` at `N` nonces. The clause on the first precision is left out, since `Flurry.Stays` has it for the same machine. -/
def Stays : Prop := (∀ (G : Setting) a1 a2 μ, #G.C < G.T → 0 < G.P → G.Keeps a1 a2 → G.Spares a1 a2 μ → let M := G.machine a1 a2
    ∀ (Γ : Grid) σ1 σ2 (E : Event G) (𝒜 : Player G (Forgery G)) τ,
    (∀ A t (s : Walk), s.b = M.first → Pr ((·.2.2) <$> (toLeak E 𝒜 τ A t).serve
      (fun | .inl y, s => (·, s) <$> call y | .inr x, s => sample (M.watched Γ μ x s)) (s, False)) = 0) ∧
    mlweG σ1 σ2 (toKeyGrid Γ a1 a2 σ1 σ2 E 𝒜 τ) = mlweG σ1 σ2 (toKeyGrid (Γ.above μ) a1 a2 σ1 σ2 E 𝒜 τ)) ∧
  ∀ N T U (C : Finset (Fin N)), (Rows.setting true N T U C).Spares 25.28 6 (1 / 2 ^ 26)
/-- A solver of SelfTargetMSIS for all keys. -/
abbrev OneSolver := ∀ {G : Setting} {w : ℕ}, Player G (Many G w) → Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target
/-- MLWE-G for each opened offer, and SelfTargetMSIS once. -/
def lattice (key : KeySolver) (sis : OneSolver) {w : ℕ} (ℬ : Player G (Many G w)) : ℝ :=
  ∑ τ ∈ range G.U, |mlweG 25.2 5.6 (key Past (wrap ℬ) τ)| + World.rom.stmsis65 (sis ℬ)
/-- `Figures` with the named solvers. -/
def FiguresWith (key : KeySolver) (sis : OneSolver) : Prop :=
  ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) → q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ 2 ^ 128 →
  qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 →
  chance S 𝒜 ≤ outer S 𝒜 + 1.002 * lattice key sis (toIdeal S 𝒜) + 1.01 / 2 ^ 127
/-- `QuantumFigures` with the named solvers. -/
def QuantumFiguresWith (key : KeySolver) (sis : OneSolver) : Prop :=
  ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q d h qS qD v c : ℕ) (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)),
  𝒜.Caps Move.isHash 1 q d h → Moves 𝒜.shadow qS qD v → q + h + (mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2)) ≤ c →
  d ≤ q → c ≤ 2 ^ 256 → qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 →
  chance S 𝒜.shadow ≤ outer S 𝒜.shadow 1.01 + 1.01 * lattice key sis (toIdeal S 𝒜.shadow) +
    c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 1 / 2 ^ 149
/-- **The bounds in numbers, with the solver on a grid that serves.** The terms are those of `Figures` and `QuantumFigures`. -/
def GridFigures : Prop := ∀ Γ : Grid, Γ.Serves → FiguresWith (toKeyGrid Γ 25.28 6 25.2 5.6) toSis
def GridQuantumFigures : Prop := ∀ Γ : Grid, Γ.Serves → QuantumFiguresWith (toKeyGrid Γ 25.28 6 25.2 5.6) toSis
/-- **The solver on the grid is a quantum program** around a quantum adversary, with the counts and tables of `Solvers`. The walk
runs on its classical side, at Reveals alone. -/
def GridSolver : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI → ∀ (Γ : Grid) a1 a2 σ1 σ2 τ,
  Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
    toKeyGrid Γ a1 a2 σ1 σ2 Past (wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2)
    Tables.size Tables.Same 2 (8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w)

/-! ## Samplers of finite precision -/
/-- **To MLWE-G:** `toKeyGrid` with the samplers `f` in the simulator. -/
def toKeyBy (f : Sampler) (Γ : Grid) (a1 a2 σ1 σ2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) :
    World.rom.Distinguisher (Vec 6 Fq) := onGrid (G.machine a1 a2) σ1 σ2 Γ fun A t => let c := sim A (leaking A τ t)
  aside Own.law (playBy f (guard c) A .empty 𝒜 (reading c A (won E)))
/-- **To SelfTargetMSIS:** `toSis` with the samplers `f` for each shift, each planted key and the simulator. -/
def toSisBy (f : Sampler) {G : Setting} {w : ℕ} (𝒜 : Player G (Many G w)) (a : Rho × Mat) (t : Vec 6 Fq) :
    World.rom.Prog World.Target := do
  let g ← sample (each G.U fun _ => f _ wideShift); let k ← sample (each G.U fun j => f _ (plantedKey a.2 t (g j)))
  let c := sim a.2 (solo (planted a.2 k))
  aside Own.law (playBy f (guard c) a.2 .empty 𝒜 (readingAll c a.2 fun o _ x _ K =>
    let s : Vec 5 ℤ := (K.plant o.r.kid).elim 0 fun p => if h : p.1 < G.U then g ⟨p.1, h⟩ else 0
    (((List.ofFn fun i => ((x i).1, (x i).2.1, (o.sig i).z - scale (x i).2.2 (modq s))).find?
      fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0) : World.Target)))
/-- **The samplers serve,** against any player with at most `n` moves that are no hash calls. The shifts and the planted keys add `2 U` draws. -/
def SamplersServe : Prop := ∀ (G : Setting) (f : Sampler) (ε : ℝ), f.Near ε → ∀ n qD v,
  (∀ Γ a1 a2 σ1 σ2 (E : Event G) 𝒜 τ, Sends 𝒜 n qD v → |mlweG σ1 σ2 (toKeyGrid Γ a1 a2 σ1 σ2 E 𝒜 τ) -
    mlweG σ1 σ2 (toKeyBy f Γ a1 a2 σ1 σ2 E 𝒜 τ)| ≤ 2 * (((G.N + 3) * n + 1) * ε)) ∧
  ∀ w (𝒜 : Player G (Many G w)), Sends 𝒜 n qD v →
    |World.rom.stmsis65 (toSis 𝒜) - World.rom.stmsis65 (toSisBy f 𝒜)| ≤ (2 * G.U + (G.N + 3) * n + 1) * ε
/-- **Both bounds in numbers, with the grid and the samplers at 512 places,** and the same terms. -/
def SamplerFigures : Prop := ∀ Γ : Grid, Γ.Serves → ∀ f : Sampler, f.Near (1 / 2 ^ 512) →
  FiguresWith (toKeyBy f Γ 25.28 6 25.2 5.6) (toSisBy f) ∧ QuantumFiguresWith (toKeyBy f Γ 25.28 6 25.2 5.6) (toSisBy f)
/-- **Both solvers are quantum programs** around a quantum adversary, with the counts and tables of `Solvers`. -/
def SamplerSolvers : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig]
  (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI → ∀ (f : Sampler) ε, f.Near ε →
  let n := 8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w
  (∀ Γ a1 a2 σ1 σ2 τ, Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
    toKeyBy f Γ a1 a2 σ1 σ2 Past (wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2) Tables.size Tables.Same 2 n) ∧
  Solves (fun _ : Bytes => true) (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSisBy f (toIdeal (I := I) (w := w) S 𝒜) i.1 i.2)
    Tables.size Tables.Same 2 n
/-- For a classical player of the ideal game with `q` hash calls, each form of the two solvers calls `H` at most as often as the
counts of `Hosts` and `Setup.Calls` say. -/
def Calls : Prop := ∀ (G : Setting) (f : Sampler) (ε : ℝ), f.Near ε → ∀ q qS qD v a t,
  (∀ Γ a1 a2 σ1 σ2 (E : Event G) 𝒜 τ, (∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) → Sends 𝒜 qS qD v →
    ∀ F ∈ [toKey a1 a2 σ1 σ2 E 𝒜 τ, toKeyGrid Γ a1 a2 σ1 σ2 E 𝒜 τ, toKeyBy f Γ a1 a2 σ1 σ2 E 𝒜 τ],
    Law.Calls (fun _ => true) (F a t) (q + 3 * qS + 7)) ∧
  ∀ w (𝒜 : Player G (Many G w)), (∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) → Sends 𝒜 qS qD v →
    ∀ F ∈ [toSis 𝒜, toSisBy f 𝒜], Law.Calls (fun _ => true) (F a t) (q + 3 * qS + 7 * w)
/-- The same count for the solvers that `Figures` names, around a classical adversary of the full game with `q` hash calls. -/
def FullCalls : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K)
  (qI w q qS qD v : ℕ) (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) → ∀ (f : Sampler) (ε : ℝ), f.Near ε → ∀ a t,
  let n := q + 2 * (qI + 1) * G.N ^ 2 * (qS + 2) + 6 * qS + 7 * w; let ℬ := toIdeal S 𝒜
  (∀ Γ a1 a2 σ1 σ2 τ, ∀ F ∈ [toKey a1 a2 σ1 σ2 Past (wrap ℬ) τ, toKeyGrid Γ a1 a2 σ1 σ2 Past (wrap ℬ) τ,
    toKeyBy f Γ a1 a2 σ1 σ2 Past (wrap ℬ) τ], Law.Calls (fun _ => true) (F a t) (n + 7)) ∧
  ∀ F ∈ [toSis ℬ, toSisBy f ℬ], Law.Calls (fun _ => true) (F a t) n
end Flurry.OneTarget
