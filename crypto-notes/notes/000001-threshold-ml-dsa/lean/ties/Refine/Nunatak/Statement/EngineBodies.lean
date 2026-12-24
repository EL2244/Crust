import Refine.Nunatak.Statement.Bodies
import Refine.Nunatak.Statement.EngineValues
import Nunatak.Engine.Statement.Labels
/-!
# The crate's own hashes meet the laws of the engine

The claims on the dealer and the signers of a batch hold for all outside calls that meet the laws of Statement.EngineValues.
Here the crate's own bodies of src/hash.rs (made, Statement.Bodies) meet them. Each pair key gives the seeds that
Nunatak.Engine.Labels reads from KMAC, so the PRF of the model is the design's, and for each plan the hashes answer as
some table does. That last law holds for any calls that meet Defined of Statement.Total, since the table is chosen after the hashes; Statement.Bodies
names the hashes. The one premise, AmpleEngine, is that the streams hold enough values for their rejection loops. No proof
shows it of KMAC or cSHAKE. A uniform stream refuses a draw of 32 bytes with chance 2^-240, and a candidate of signing's
expansions with chance at most 7/16, so uniform streams meet it with chance 1, and constant streams of ones meet each clause (Witness.Ample).
-/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol

/-- From each place on, the stream holds a draw of 32 bytes that is no node. -/
def Pointed (f : Flow) : Prop := ∀ i, ∃ a, PointAt f i a
/-- **The premise on the streams**: those of signing (Plenty), those of the hidden coins under keys, names and numbers of the
crate's lengths, and those of the oracle H', which hold a point. -/
structure AmpleEngine : Prop where
  plenty : Plenty
  keys : ∀ k s : Bytes, ∀ i, ∀ n < 2 ^ 32, k.length = 32 → s.length = 64 → Pointed (prf k s (labelOf "coins" i) n)
  points : ∀ s x : Bytes, s.length = 64 → ∃ m, WordPoint (coinFlow s x) 0 m
/-- The crate's reading of 32 bytes as an element of GF(2^256). -/
def IsBits (e : B32 ≃ GF) : Prop := ∀ x, e x = fieldAt (b32Bytes x) 0
/-- The hashes answer as the table g does, for the plan p under the key's hash tr. -/
def Tabled [nunatak.Ext] (tr : Bytes) (p : Plan) (g : (z : Call gfField etaMac) → z.Reply) : Prop :=
  Answers tr p g ∧ (∀ s, Digests p s g) ∧ ∀ key, SealsOne p key g ∧ SealsTwo p key g
/-- **The seeds and the oracles of the engine.** The first law needs no premise. -/
structure BodiesMeet (kem : nunatak.Ext) : Prop where
  coinWords : @CoinWords (made kem)
  seeds : AmpleEngine → ∀ e, IsBits e → ∀ k : PairKey,
    @Seeded (made kem) (b32Bytes k) (Labels.design (F := gfField) (M := etaMac) e e Labels.kmac k)
  answers : AmpleEngine → ∀ tr (p : Plan), p.Ok → ∃ g, @Tabled (made kem) tr p g
def EngineJoins : Prop := (∃ e, IsBits e) ∧ ∀ kem, BodiesMeet kem

end Refine.Nunatak.Engine
