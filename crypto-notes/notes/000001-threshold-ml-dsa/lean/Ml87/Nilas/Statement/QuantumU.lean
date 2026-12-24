import Ml87.Nilas.Statement.BoundU
import Ml87.Nilas.Statement.Quantum
import Ml87.ShortLived.Statement.ManyQuantum
-- A copy of `Nilas.Statement.QuantumU` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B against quantum adversaries

`BoundQuantum` is the claim of `Nilas.U.BoundRules` at a quantum adversary's classical shadow. Each lattice reduction of the claim
runs the adversary once through two layers: Theorem B's layer (`Nilas.U.layer`), which answers a call of an oracle from the
cells of its late box or by private calls, and the reduction of `ShortLived.Statement.Many`, which answers a call of `H` from its
table of set points. `Solvers` says that each is a quantum program around the adversary, in the sense of
`Common.Hop.Reduction`, so the advantages against MLWE-G and SelfTargetMSIS-87, in its two-call form, are those of quantum programs. The game, the
forgers of identity keys and the solver of MSIS are those of `Nilas.Solvers`. Lean counts calls and no gates. The private
oracles are uniform on the types of `Nilas.kinds`, and the tables are read at the called point; their price (a function that is
independent on many points or a quantum-secure pseudorandom function, and quantum-accessible memory of about `2^53` entries at
`U = 2^40`) is stated in `Quantum.Statement.Built` and not counted here. -/
noncomputable section
namespace Nilas.U
open Common ShortLived Nilas.Plan
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- The tables of Theorem B's lattice reductions: the cells written at shown openings, and the points of `H` that were set. -/
abbrev TablesU := ((p : Label × Seed) → Option (Dig × p.1.Pd P.b)) × (Bytes → Option Out)
/-- At most `U (cap + 1)` cells are written, one for each shown opening of a run, and at most `U cap` points are set. -/
def SmallU (U : ℕ) (t : TablesU P) : Prop :=
  {x | t.1 x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ) ∧ {x | t.2 x ≠ none}.encard ≤ (U * P.cap : ℕ)
/-- A bound on a reduction's calls of oracles for one move of the adversary: the layer's own step, and `U + 2` steps of the
reduction of many signers. `Common.Hop.Reduction` takes one bound for all steps, and the first step makes the `U` signers, each
with up to `cap` calls, so for every other move this bound is too high by about `U cap` calls. The certified count of classical
calls is this bound times `qS + 2`, plus twice the adversary's, about `2^105.5` at `U = 2^40` Offers with `3963` sessions each. It is
not the `C` of `Nilas.U.AtRowsQuantum`, which counts the calls of one run. The count of the usual model in `Solvers`, three calls a slot, holds
for an adversary of the usual model whose answers are coded by type; for the adversaries of `BoundQuantum` the general circuit
takes four. -/
def perMoveU (n U w qI : ℕ) : ℕ := n * qI + 2 * (P.T + 5 + qI) + P.T + (7 * w + 3) + (U + 2) * (P.cap + 7 * w + 4)
/-- How the lattice solvers of Theorem B answer a call: from a set point or a written cell, else by `H` or by the private
functions of `Nilas.U.layer`, the digest of an opening and then the pad of the digest. -/
def fromBox (t : TablesU P) (x : Point I.PK P.b) :
    Prog (Bytes ⊕ Local P I ⊕ Empty) (Two (fun _ => Out) (Two (Local.Ans P I) Nothing)) x.Ans :=
  let R := Two (fun _ : Bytes => Out) (Two (Local.Ans P I) Nothing)
  let own (z : Local P I) := call (R := R) (.inr (.inl z))
  match x with
  | .h y => (t.2 y).elim (call (R := R) (.inl y)) pure
  | .list L => own (.inl (.list L))
  | .share h i op => (t.1 (.share h i, op)).elim
      (do let dg ← own (.inr (.inl (.share h i, op))); let pd ← own (.inr (.inr (.share h i, dg))); pure (dg, pd)) pure
  | .key h S ds salt terms => own (.inl (.key h S ds salt terms))
  | .turn kid => own (.inl (.turn kid))
  | .nonce kid i op => (t.1 (.nonce kid i, op)).elim
      (do let dg ← own (.inr (.inl (.nonce kid i, op))); let pd ← own (.inr (.inr (.nonce kid i, dg))); pure (dg, pd)) pure
  | .spin kid mu salt ds => own (.inl (.spin kid mu salt ds))
/-- The cuts change nothing for an adversary that outputs at most `w` signatures, and both lattice reductions of Theorem B, on
the cut adversary, are solvers that keep the cells of the runs and the set points. -/
def Solvers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (n U w qI : ℕ), Bounded I qI →
  (∀ 𝒜 : Adversary P I, (∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) →
    cut w 𝒜 = 𝒜 ∧ ∀ g, Many.cut w (toCoreU P I U n (some g) 0 𝒜).out = (toCoreU P I U n (some g) 0 𝒜).out) ∧
  (∀ u, Nilas.Solves P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toKeyT W σ0 U u (toCoreU P I U n none u (cut w 𝒜)) i.1 i.2)
      (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3) ∧
  ∀ g, Nilas.Solves P I (laws (Local.law P I) fun e => e.elim) (fun _ : Bytes => true)
    (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => Many.toSisMany W U (Many.cut w (toCoreU P I U n (some g) 0 (cut w 𝒜)).out) i.1 i.2)
    (SmallU P U) (fromBox P I) 2 (perMoveU P n U w qI) 3
/-- **Theorem B against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers, `h` classical calls,
`qS` other moves, `U` Offers, and `w` signatures in its output, on a list that holds no key more than `R` times. Figures stand at
`Nilas.U.AtRowsQuantum`. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (σ0 : ℝ × ℝ)
  (eS μ : ℝ) (n R qS U w qI q d h : ℕ) (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)),
  (signer P).Fit W eS μ → Many.Splits (signer P) W σ0 → Bounded I qI → Moves P I 𝒜.shadow qS U w → Ranked R 𝒜.shadow →
  𝒜.Caps Move.isOracle 1 q d h → chance P I n 𝒜.shadow ≤ rulesSide P I U W σ0 eS μ n R qS w qI 𝒜.shadow (Rules.quantum q d h)
end Nilas.U
