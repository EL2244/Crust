import Quantum.Lift.Statement.Recipe
import Quantum.Lift.Statement.Further
import Common.KeyOnly.Statement.Lattices
import Common.Ladder.Statement.Published
/-! # The recipe, ending in lattice problems, against quantum adversaries

Common.KeyOnly.ToLattices ends the recipe in MLWE and SelfTargetMSIS in three ways: at the key's own distribution, at a
stock key plus an independent value, and at a Gaussian key. Here the adversary is quantum: the bound holds at its gains,
and the solvers of each ending are named circuits with its own queries and layers.

Limits. The claims say something only for a simulator that runs fast; a signer that hands out its key meets them. Each
query of a solver is compared with the simulator's written points, which is cheap only with memory that is read in
superposition. The matrix is uniform and apart from its seed, and in the first two claims H is the only oracle. The solver of the second and third ending draws the added value itself. The factor of the Gaussian ending
is under 2 at width 6.2 and above 2^128 at width 4 (GaussianSizes). The problems are MLWE and SelfTargetMSIS with the
standard's two calls of H, beside a random oracle. The step to the published form with one oracle (OneOracleQuantum) loses
at least 2^-55 at 2^100 queries and is void from 2^127 (OneOracleSizes, with D = 2 q + h + 2). Where further oracles stand beside H, the problems
are the standard ones only for oracles that are cheap and can be answered in superposition: one call of an arbitrary
further oracle can decide them. Quantum.Borrow removes further oracles whose values are cheaply read from blocks of H, at more queries, and Quantum.Lift.beside prices a keyed
family in their place. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Common.KeyOnly Function
/-- **Forgery to lattice problems.** The letters are those of ToLattices. The solvers for rung 3 are those of SolversQuantum;
the solver for MLWE at a widened key draws its value ν and adds its image to the challenge, and then runs the same circuit. -/
def LatticesQuantum : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y e : ℝ)
  (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)) enc (q d h N w : ℕ),
  Light F w → Sends Sum.isLeft A.shadow N → A.Usual Sum.isLeft enc q d h → let B := toNma F (A.shadow ())
  SolversQuantum A (fun x => enc (.inl x)) q d (4 * w * N + h) (toNma F) ∧
  (∀ ν, Lifts (fun p => uncurry (widenM ν (toMlwe .rom true 55 (toNma F (p ()))))) A (fun _ => true)
    (Known (fun _ => true) fun x => enc (.inl x)) q d (4 * w * N + h + 4)) ∧
  ((∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε → 0 < y →
    Ending B χ e → κ * (e + (sharp q d h).collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
    let n := ((C.m + 2) * w + 7) * (N + 2)
    Near (Pr (game F C (A.shadow ()))) (chain stages y + spoilt F good) ((sharp q d h).freshX 1 n C.Q C.ε)
      ((sharp q d h).freshE 1 n C.Q C.ε))
/-- The same for the notions that count released signatures. The letters are those of Released and ToLattices. -/
def ReleasedLatticesQuantum : Prop := ∀ (F : Signer) (C : Caps) (X : Sparing F) excused (χ : PMF Pair) good (fine : Key → Prop)
  (stages : List Stage) (κ y e : ℝ)
  (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)) enc (q d h N w : ℕ),
  (∀ k x s, (F.step k x s).Calls (fun _ => true) w) → (∀ k x s, (X.step k x s).Calls (fun _ => true) w) →
  (∀ s o, (X.fix s o).Calls (fun _ => true) w) → Sends Sum.isLeft A.shadow N → A.Usual Sum.isLeft enc q d h →
  let j := w * (C.m + w + 3); let v := sharp q d h
  SolversQuantum A (fun x => enc (.inl x)) q d (j * N + h) (toNmaStrict C X) ∧
  (∀ ν, Lifts (fun p => uncurry (widenM ν (toMlwe .rom true 55 (toNmaStrict C X (p ()))))) A (fun _ => true)
    (Known (fun _ => true) fun x => enc (.inl x)) q d (j * N + h + 4)) ∧
  ((∀ s ∈ stages, s.Ok) → CloseStrict C X excused good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
    0 ≤ C.ε → (∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) → 0 < y → Ending (toNmaStrict C X (A.shadow ())) χ e →
    let n := ((C.m + 2) * w + 7) * (N + 2); let n' := ((C.m + w + 2) * w + 7) * (N + 2)
    κ * (√(e + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal + v.collide 1 (N * j + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
      v.freshE 1 n' C.Q C.ε) + v.freshX 1 n' C.Q C.ε) ^ 2 ≤ y →
    Near (Pr (strict F C excused (A.shadow ()))) (chain stages y + spoilt F good) (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε))
/-- The factor of the Gaussian ending at two widths, equal in both parts of the key. -/
def GaussianSizes : Prop := let factor (a : ℝ) := Real.exp (1280 * slack a + 1536 * slack a); factor 6.2 ≤ 2 ∧ 2 ^ 128 ≤ factor 4
/-- ManyStockQuantum in numbers, for G keys with t₀ shown and 1,000 passes. The forger makes 2^100 queries in sequence and
2^64 classical calls, and sends 2^64 messages over all keys, so each circuit makes n = 2003 · 2^64 classical calls. The
collision term leads. For each key it is under 2^-124 at 2^128 queries in sequence, and void at 2^170. -/
def ManySize : Prop := (∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (G : ℕ),
  let W := World.romWith ν; let Γ := W.mldsa true Stock.key 1000 55; let o := Sum.elim Sum.isLeft fun _ : Fin G => false
  ∀ (A : Attacker (Fin G → Γ.PK) ((W.Q ⊕ Fin G × Bytes) ⊕ Fin G) _ _) enc b, A.Usual o enc (2 ^ 100) (2 ^ 100) (2 ^ 64) →
  Sends o A.shadow (2 ^ 64) → let B g := (A.inside (openCode Γ g)).trimmed Sum.isLeft b ((2 * 1000 + 2) * 2 ^ 64 + 2 ^ 64)
  let p g := W.mlwe65 (toMlwe W true 55 (toKeyOnly ν 1000 (B g).shadow)) + W.stmsis65 (toStmsis W true (toKeyOnly ν 1000 (B g).shadow))
  let loss (x : ℝ) := (1 + 1 / 2 ^ 100) * x + 1 / 2 ^ 208 + 1 / 2 ^ 395
  openMany Γ W.env false A.shadow ≤ ∑ g, loss (p g) ∧
    openMany Γ W.env true A.shadow ≤ ∑ g, loss (p g + W.msis65 (toMsisStrong ν Stock.key 1000 (B g).shadow))) ∧
  let term (q : ℕ) := (sharp q q (2003 * 2 ^ 64)).collide 1 (2003 * 2 ^ 64 + 7) (1 / 2 ^ 512)
  term (2 ^ 128) ≤ 1 / 2 ^ 124 ∧ 1 ≤ term (2 ^ 170)
/-- **A key with t₀ hidden.** A forger that sees 2^d t₁ alone is a forger on a key with t₀ shown, whose circuit B reads the
high part first. B has the forger's counts, and StockQuantum's solvers lift to it. This is ML-DSA-65 on ideal draws;
Fips204.Main.fromLatticesQuantum is the standard on bytes. -/
def StockHiddenQuantum : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (L q d h qs : ℕ)
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)) enc,
  A.Usual Sum.isLeft enc q d h → Sends Sum.isLeft A.shadow qs →
  let B : Attacker _ _ _ _ := ⟨A.S, A.start, fun k => A.tree (k.1, shown false k.2)⟩
  let Lifted {J β : Type} (n : ℕ) (F : Chosen (V := V) → J → (World.romWith ν).Prog β) :=
    Lifts F B (fun _ => true) (Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + n)
  let F := toKeyOnly ν L B.shadow; let W := World.romWith ν; let p := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
  B.Usual Sum.isLeft enc q d h ∧ Sends Sum.isLeft B.shadow qs ∧
  (Lifted 0 (toKeyOnly ν L) ∧ Lifted 4 (fun B => uncurry (toMlwe _ true 55 (toKeyOnly ν L B))) ∧
    Lifted 3 (fun B => uncurry (toStmsis _ true (toKeyOnly ν L B))) ∧ ∀ χ, Lifted 3 (toMsisStrong ν χ L)) ∧
  W.euf65 false L A.shadow ≤ stockBound (sharp q d h) L qs p + 1 / 2 ^ 395 ∧
  W.suf65 false L A.shadow ≤ stockBound (sharp q d h) L qs (p + W.msis65 (toMsisStrong ν Stock.key L B.shadow)) + 1 / 2 ^ 395
end Quantum
