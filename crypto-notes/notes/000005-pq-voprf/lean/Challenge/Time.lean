import Sylvanite.Spec.Claims.Time
import Sylvanite.Spec.Claims.Quantum
import Sylvanite.Spec.Claims.Lists
import Sylvanite.Spec.Sponge.SharpClaims
import Sylvanite.Spec.Code.Final.Perm
import Sylvanite.Spec.Traced.Final.QRedClaims
/-!
The cost of the reductions (Spec/Cost).

Conditions and limits.
- Steps are bounded, memory is not. The bounds hold at a larger count T and within limits on the adversary's calls and
  strings. Over Keccak-f, `d` bounds the blocks of hash inputs.
- The timed reductions, for each key one against the PRF and one against Module-LWE for each column of the public matrices,
  run under a driver written in Lean and are not the programs of Rom.lean.
- The steps of the adversary are counted as it announces them.
- For passwords the adversary comes with a program that draws the password itself. The reductions draw only uniform words if
  that program does, and then the distributions of passwords are dyadic.
- No bound on steps is given with traces or for the simulators of the ideal worlds.
- In the QROM queries, tables and operations are counted, and one operation may scan a list. Classical work, gates and time
  are not counted.
-/
namespace Sylvanite.Claim
open Final Impl Code Cost Aeneas.Std sylvanite_core ENNReal
set_option maxRecDepth 8000

/-- In the ROM and over a random permutation, bounds of the form of `omu` and `prf` hold with reductions built from Rust
programs (code/reduce) under a driver written in Lean, each of which returns within the steps of the adversary plus an
overhead. In the QROM, the counts in `qomu` and `qprf` bound the PRF queries, tables and operations of the programs whose
advantages appear in the bounds, and what computing the traces of `traced` adds to them is bounded.
About: source. Model: ROM, Keccak-f, QROM. -/
theorem time (s : SuiteId) : let S := s.row; let id := S.rust.id
    -- random oracle, at two sets of step costs
    (∀ twice h r, r = S.rates ∨ r = S.rates.long → S.D.Sharp r id s.conf noAttempt (S.game twice h) S.plain) ∧
    -- random permutation
    (∀ twice (d : Usize), 2 ^ 15 ≤ d.val → 136 * d.val < 2 ^ 30 →
      Data.SharpP S.rates.long d S.D id s.conf noAttempt (permPlay S.D id twice) S.plain) ∧
    -- quantum random oracle; operations and hash calls added by computing the traces
    ∀ (M : Quantum.Reg Bytes) pk, (∀ K₁ K₂ [LinearOrder K₁] [LinearOrder K₂], OnLists (s.q.thin pk) s.q.T M K₁ K₂) ∧
      ∀ [Leak.Dict] cx, S.Loads cx →
        QBriskT cx S.lo S.hi (2 ^ 20) M (s.q.thin pk) S.P S.D.forgerL ∧ QAddsT cx S.lo S.hi (2 ^ 20) M S.P :=
  sorry

end Sylvanite.Claim
