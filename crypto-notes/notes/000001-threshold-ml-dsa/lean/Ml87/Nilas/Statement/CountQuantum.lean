import Ml87.Nilas.Statement.CountRows
import Ml87.Nilas.Statement.LeakQuantum
-- A copy of `Nilas.Statement.CountQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Approvals counted at Answer against quantum adversaries

The claims of `Nilas.Statement.LeakQuantum` for the win of `Nilas.Statement.Count`. The game, the forgers of identity keys and the
solver of MSIS are those of `Nilas.Leak.Solvers`. The lattice reductions run `Answered.skip i` between `Leak.toCore u` and the
simulated signer. It passes each call of `H` on, so the routines, tables and counts are those of `Nilas.Leak.Solvers`, whose
certified count of classical calls is loose (above `2^100` at `U = qS = 2^40` with `2^10` identity keys of ML-DSA-87, see `Leak.perMoveL`). The prices
and limits that `Nilas.Statement.Quantum` states hold here too. -/
noncomputable section
namespace Nilas.Count
open Common ShortLived

/-- The cut changes nothing below an adversary that outputs at most `w` signatures, and each lattice reduction of the claim is a
quantum program around a quantum adversary, with two calls for each of its calls. The count of three calls a slot holds for
an adversary of the usual model whose answers are coded by type; for the adversaries of `BoundQuantum` it is four. The arguments of
`Leak.Solves` are those of `Nilas.Leak.Solvers`: the laws of the private functions, the tables with their size, and the routine. -/
def Solvers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (n U w qI : ℕ),
  Bounded I qI →
  (∀ 𝒜 : Leak.Adversary P I, (∀ x, Leaves (fun o => o.sigs.length ≤ w) (𝒜 x)) → ∀ u i,
    ShortLived.cut w (Answered.skip i (Leak.toCore P I n U u 𝒜)) = Answered.skip i (Leak.toCore P I n U u 𝒜)) ∧
  ∀ u i, Leak.Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 (x : (Rho × Mat) × Vec 8 Fq) =>
        Answered.toKey W (ShortLived.cut w (Answered.skip i (Leak.toCore P I n U u 𝒜))) x.1 x.2)
      (fun t : Unit × Tables P => Small P U t.2) (fun t x => right (fromTables P I t.2 x)) 2
      (Leak.perMoveL P n U qI (P.cap + 7 * w + 2)) 3 ∧
    Leak.Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 (x : (Rho × Mat) × Vec 8 Fq) => toSis W (ShortLived.cut w (Answered.skip i (Leak.toCore P I n U u 𝒜))) x.1 x.2)
      (fun t : Unit × Tables P => Small P U t.2) (fun t x => right (fromTables P I t.2 x)) 2
      (Leak.perMoveL P n U qI (P.cap + 3 * w + 2)) 3
/-- **Against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers and `h` classical calls. Its
other moves, Leaks among them, are classical. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI q d h : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Leak.Call P I) (Leak.Reply P I) (Output I)),
  (signer P).Fit W eS μ → Bounded I qI → Leak.Moves P I 𝒜.shadow qS U w → 𝒜.Caps Leak.Call.isOracle 1 q d h →
  chance P I n 𝒜.shadow ≤ rulesSide P I W eS μ n qS U w qI 𝒜.shadow (Rules.quantum q d h)
/-- **At the rows against quantum adversaries**: the figures of `Nilas.Leak.AtRowsQuantum` with the lattice terms summed over the
guesses too, and a last term for the set points of the `cap + 1` guesses, `2^-307` at `U = 2^40`. The term in `N^3` reaches 1 at
`N = 2^169`, the term in `d` at `N = 2^160` for full depth and `2^40` Offers, and the prices that `Nilas.Statement.CountRows` names stay outside. By estimate, a search among challenges puts the terms for SelfTargetMSIS over 1 once `U (cap + 1) d N` nears `2^257`, from `2^141` to `2^144` calls in `2^64` layers at `2^40` Offers. Here `m` is the most signatures in an output. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Leak.Call (rowParams w T) (stock L)) (Leak.Reply _ _)
    (Output (stock L))),
  𝒜.Caps Leak.Call.isOracle 1 q d h → Leak.Moves _ _ 𝒜.shadow qS U m →
  q + h + (own (rowParams w T) n (2 * qS + n) m (2 * L + 4) + Leak.extra (rowParams w T) qS (2 * L + 4)) ≤ N → d ≤ q → U ≤ N →
  N ≤ 2 ^ 256 → chance _ _ n 𝒜.shadow ≤ Leak.outside _ _ n m 𝒜.shadow + 1.006 * lattice w T L n U 𝒜.shadow +
    N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359 + U / 2 ^ 347
end Nilas.Count
