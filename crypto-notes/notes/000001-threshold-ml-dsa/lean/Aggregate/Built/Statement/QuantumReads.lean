import Aggregate.Built.Statement.OnRequest
import Aggregate.Statement.QuantumThreshold
import Aggregate.RandomSet.Statement.Readers
import Aggregate.Readers.Statement
/-! # The built scheme against quantum readers: the threshold reading and the random set

The adversary queries the outer hash and reads the table of streams in superposition. Each claim has two forms. With salts
on request, calls for salts are classical. With the salt function shown, it is read in superposition, and the inner game is
the variant that shows all salts, another assumption with no reduction. Model, costs and limits are those of
`Statement.QuantumTables`, `QuantumLattices`, `QuantumThreshold` and `Aggregate.Readers`. The extraction error is at least
`min d q · q / 2^141`: 2^-37 at `q = 2^64` and `d = 2^40`, and 2^-13 at `d = 2^64`. The reductions' work passes 2^132 gates,
the price of a quantum search among the challenges of ML-DSA-65 at any depth, near `(3 d + n) q = 2^106`, `n = 2^53` or `t = 2^52` reads of a shown salt function
(`QuantumFields`). From there the three assumptions are a heuristic reading. `RandomSet.Statement.Readers` has the set's costs.
That honest aggregates pass is not proved here. -/
noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form Aggregate.Quantum.Tables
open Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.End
open Aggregate.Iop.KeyLists (Addr addr)
open Common.Threshold (Model)
open Digest.Family (module)
open Silent.Readers (Game Mover Blind reduction clashes)

/-- The bound at one salting. The keyed functions are `k` for the finder's oracles, `ks` for the testers' set-up salt, `kc` for the forgers' set-up salt and coins of
entries and `km` for the lattice solvers. -/
def ThresholdAt (F₀ : Mod.Scheme.Fixed Nw) (b S) (Y : Layout (form F₀ b S))
    (lists : Sub → Option (Silent.Hashed (form F₀ b S))) : Prop := let F := form F₀ b S
  ∀ U W K [Fintype W] encode whole [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out]
    [AddCommGroup F.proof.Out] (M : Model (Game U Y lists encode whole)) C (A : Mover U Y W K lists encode whole)
    (β : Budget) (a e : ℝ) k ks kc km, 0 < a → 0 < e → Blind M → A.Meets β → let N := 2 * β.t + (β.m + 2 * β.L)
    Keyed.Wise k (2 * (β.q + β.t) + (β.n + β.m)) → Keyed.Wise ks N → Keyed.Wise kc N →
    let Λ := Solvers.streams (Place := Addr) module Digest.plant
    Λ.Serve km N → let R := (reduction M C A).recording β ((Outer.core F₀).keyed cv).extract
    let aim (u : Fin U) (pk : Fin U → Common.Bytes) := addr (pk u)
    M.adv (.random Silent.uniform) C (M.unanswered (if whole then 4 else 1)) A.given ≤ clashes M C A k +
      (Outer.quantumError a e β.q β.d β.n + ∑ u, (Λ.sum km (tester (Lazy.streams Addr) R (aim u) (· = u) F.proof.rel ks) +
        (mldsa65 Fips204.real b).euf .closed (forger (Lazy.streams Addr) R (aim u) (· = u) u kc).shadow +
        Form.inner (player R (aim u) (· = u))))
/-- **The built scheme as a threshold signature,** with unit weights and texts of up to 207 bytes, at level 1, or 4 if
signer sets are signed. A quantum forger gives two requests with one text, or breaks extraction or, for some honest key,
Module-LWE with samples in superposition, EUF-CMA or the inner game. The reductions decide the rules of the model. -/
def ThresholdReads : Prop := ∀ F₀ sol b, SolverOk sol → let F := closedForm F₀ sol
  ThresholdAt F b onRequest (.short _ named) (listed _ b) ∧ ThresholdAt F b shown (saltReads F b) fun _ => none

/-- **The random set.** Digests cover at most 4,032 addresses, with no test on files. The inner game on sets is a stronger
premise. At the rate 1/4,032 the loss is 10,959, so the gain stays under 1.48 at 16,128 keys. -/
def SetReads : Prop := ∀ F₀ sol b coin (a e : ℝ), SolverOk sol → 0 < a → 0 < e → 0 < RandomSet.rate coin →
  RandomSet.rate coin < 1 → let F := closedForm F₀ sol
  let bound {S} (Y : Layout (form F b S)) := ∀ [Fintype (form F b S).proof.In] [AddCommGroup (form F b S).proof.Out],
    Each (Lazy.streams Addr) Y (.streams module Digest.plant) 1692 fun B β ks kc hides _ =>
      RandomSet.Readers.OnSets (Lazy.streams Addr) addr coin B β ((Outer.core F).keyed cv).extract
        (Outer.quantumError a e) ks kc hides 4032
  bound (.short (form F b onRequest) named) ∧ bound (saltReads F b)
end Aggregate.Built
