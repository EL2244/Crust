import Aggregate.Built.Statement
import Aggregate.Statement.Lazy
open Aggregate.Lazy

/-! # The built scheme, with entries of the table on demand -/

noncomputable section
namespace Aggregate.Built
open Classical Finset Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Form Aggregate.Lazy
open Aggregate.Iop.KeyLists (Addr addr)
open Common (Bytes)
open Fips204 (real)

/-- The addresses of the listed keys, and that of the empty key, which stands for an index outside the list. -/
def named (o : Sub) : List Addr := addr [] :: (keys o.list).map addr

/-- **The bound of `Headline` with reductions that make only the entries that are read.** The scheme reads the table at
the named addresses alone. `Lazy.Same` and `Lazy.ModuleBounds` count the reads and the samples. The set-up's value is
drawn whole, which at `shown` is the whole salt function. `OnRequest` states the bound with short salts and its counts. -/
def OnDemand : Prop := (∀ F b S, Local (F := form F b S) named) ∧
  ∀ F₀ sol, SolverOk sol → ∀ b S U n (B : Reader (form (closedForm F₀ sol) b S) U), Hashes B.whole n →
    let aim (u : Fin U) (pk : Fin U → Bytes) := addr (pk u)
    let P := streams Addr
    advantage B.whole.machine ≤ Outer.error n + ∑ u, (∑ r, lwe Digest.Family.module (_root_.Aggregate.Lazy.mix Digest.Family.module r
        (overStreams (_root_.Aggregate.Lazy.tester P named B (aim u) (· = u) (Outer.Relation (closedForm F₀ sol))))) +
      (mldsa65 real b).euf .closed (_root_.Aggregate.Lazy.forger P named B (aim u) (· = u) u) + _root_.Aggregate.Form.inner (_root_.Aggregate.Lazy.player named B (aim u) (· = u)))

end Aggregate.Built
