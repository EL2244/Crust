import Refine.Nunatak.Statement.EngineBodies
import Refine.Nunatak.Statement.Whole
/-!
# The laws of the calls and of the game are met

The crate's own bodies of src/hash.rs meet the laws under which each call of a party returns (Statement.Total) and under which a
signer runs (Statement.Signer). The game on the code (Statement.Whole) has outside calls: some with no premise, for any
expansions, and some in which signing runs on the crate's own bodies, the streams and expansions of a batch are the crate's own,
and the PRF of the model is KMAC, read as Nunatak.Engine.Labels reads it. The premise AmpleEngine is that of
Statement.EngineBodies. The table that serves a plan is chosen after the hashes, so that law holds for any calls that meet Defined.
In the game, the hedge and the oracles of a batch are stand-ins: the crate's own hedge does not meet the law fresh. The calls
that need no premise have constant streams, under which each join is a slip; Witness.Batch has calls whose streams depend on
the key, under which an honest batch is kept with no slip.
-/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Exchange

/-- The records of the byte game under KMAC. -/
abbrev kmacRecords (e : B32 ≃ GF) : Whole.Prf := Labels.wireDesign (F := gfField) (M := etaMac) e e padLen Labels.kmac
/-- **The crate's own bodies.** For each valid plan, one table serves the dealer and both signers under all pair keys. -/
structure Served (kem : nunatak.Ext) : Prop where
  defined : @Defined (made kem)
  serves : ∀ e, IsBits e → ∀ tr (p : Plan), p.Ok → ∃ g gh mac names, ∃ pad : Bytes → Bytes → Signer → ℕ → ℕ → Fin 256,
    @Tabled (made kem) tr p g ∧ ∀ (I : In) (own common : PairKey), I.rq.plan = p →
      I.seedD = (fun s => (kmacRecords e own s).1) → I.seedC = (fun s => (kmacRecords e common s).1) →
      let S : Setup := ⟨tr, b32Bytes own, b32Bytes common, mac, names, pad (b32Bytes common), g⟩
      @Serves (made kem) S I ∧ Links S I gh fun s => (kmacRecords e common s).2
  game : ∀ e, IsBits e → ∃ C : Whole.Outside, C.sign = made kem ∧ C.O = realOracles ∧ C.Fw = kmacRecords e
def EngineServed : Prop := (∀ O, ∃ C : Whole.Outside, C.O = O) ∧ (AmpleEngine → ∀ kem, Served kem)

end Refine.Nunatak.Engine
