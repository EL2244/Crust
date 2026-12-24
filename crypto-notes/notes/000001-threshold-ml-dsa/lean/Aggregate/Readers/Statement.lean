import Aggregate.Alone.Statement
import Aggregate.Built.Statement.OnDemand
import Aggregate.Flat.Statement.Digest
import Aggregate.Half.Statement
import Aggregate.High.Statement
import Aggregate.Registered.Statement
import Aggregate.RingForm.Statement
import Aggregate.Statement.QuantumForms
import Aggregate.Trees.Statement.Bounds
import Aggregate.Unregistered.Statement
open Aggregate.Iop.KeyLists Aggregate.Reader

/-!
# The built forms against quantum adversaries that read tables by calls

Each claim gives the quantum bound of one form for adversaries that read the digest's table in superposition, and names
testers, forgers and players as quantum programs (`Aggregate.Statement.QuantumForms`). The extraction errors are those of
the bounds with whole tables. Module-LWE and ring-LWE are read with samples in superposition, an assumption of its own on
a list of about 2^80 bytes. The two-layer forms also rest on the inner game, which has no reduction, and the half form on
relaxed unforgeability at each hash in the place of SHAKE. By extraction, the fixed table of a flat form is held whole and its reads are not counted.

Costs. Lean counts slots, layers, calls, entries and comparisons, and no gates.
* A reduction that holds the database of the compressed oracle makes about `(3 d + n) (3 q + 5 n)` comparisons of
  inputs. With `n` below `d = 2^40` this is 2^107.2 at `q = 2^64` and 2^139.2 at `q = 2^96`, and at `q = n = 2^96` it is 2^195. It pays for one list decoding too.
* A keyed function for the hash takes about `(q + n) (2 q + n)` products, and one for coins or salts about `4 t^2` for `t` reads. Its key
  is as large as the table of 2^64 streams from about `t = 2^62` for coins (2^61 at the ring of the flat forms) and 2^59 for salts. For unregistered keys the table has
  1,008 streams, and the key is larger almost at once.
* As written an input has up to 2^24 bits (2^30 for the inner proof alone), and a value 7,040 bits, 13,824 near category 3
  or 14,848 for the inner proof alone.
* Where these costs pass the 2^132 gates of a quantum search among the 2^225 challenges of ML-DSA-65 at any depth, a forger's term is no standard
  reading of EUF-CMA, and a player's term needs the inner game against a program that records for free. Where no witness
  is read, `Aggregate.Statement.QuantumPseudo` brings a reduction to about the adversary's size.
  `Aggregate.Readers.Counts.Statement` states that for the flat forms with a digest, and counts the reads and requests of the reductions here.
-/

noncomputable section
namespace Aggregate
open Aggregate.Quantum.Tables Digest.Family
open Aggregate.Iop.KeyLists (Addr addr SName sName)

namespace Built
open Aggregate.Iop.Mod.Scheme Aggregate.Reader
/-- The salt function that `shown` draws, read at the name of the submission's list. -/
def saltReads (F b) : Layout (form F b shown) :=
  { J := SName, Piece := Salt, split := .refl _
    names := fun o : Sub => .inr (sName (keys o.list)) :: (named o).map .inl }
/-- **Two layers with the module digest,** with salts on request, or with the salt hash read in superposition. -/
def Readers : Prop := ∀ F₀ sol, SolverOk sol → ∀ b (a e : ℝ), 0 < a → 0 < e → let F := closedForm F₀ sol
  ∀ [Fintype (Outer.system F).In] [AddCommGroup (Outer.system F).Out],
  let bound {S} (Y : Layout (form F b S)) := @LayersAt _ _ _ _ _ (form F b S) (Lazy.streams Addr) Y
    (.streams module Digest.plant) ‹_› ‹_› ((Outer.core F).keyed cv).extract (Outer.quantumError a e) 1692 addr
  bound (.short (form F b onRequest) named) ∧ bound (saltReads F b)
end Built

namespace RingForm
open Aggregate.Built (onRequest)
@[inherit_doc Built.saltReads] def saltReads (F b) : Layout (form F b Built.shown) :=
  { J := SName, Piece := Salt, split := .refl _
    names := fun o : Sub => .inr (sName (keys o.list)) :: (named o).map .inl }
/-- **Two layers with the ring digest.** -/
def Readers : Prop := ∀ F₀ sol, sol.Ok → ∀ b (a e : ℝ), 0 < a → 0 < e → let F := closed F₀ sol
  ∀ [Fintype (Outer.system F).In] [AddCommGroup (Outer.system F).Out],
  let bound {S} (Y : Layout (form F b S)) := @LayersAt _ _ _ _ _ (form F b S) (Streams.pointwise source Addr) Y
    (.streams _ source.write) ‹_› ‹_› ((Outer.core F).keyed cv).extract (Aggregate.Outer.quantumError a e) 1692 addr
  bound (.short (form F b onRequest) named) ∧ bound (saltReads F b)
end RingForm

namespace High
/-- **Two layers near category 3.** The forgers hold a keyed function and no database. -/
def Readers : Prop := ∀ F b [Fintype (scheme F b).proof.In] [AddCommGroup (scheme F b).proof.Out] (a e : ℝ), 0 < a → 0 < e →
  ShownAt (Streams.pointwise source Addr) (.short (scheme F b) named) (.streams _ source.write)
    ((core F).keyed Flat3.cv).extract (quantumError a e) 2048 addr
end High

namespace Unregistered
/-- Each submission names all 1,008 positions, and the inputs of the salt hash for its lists and its identifier. -/
def saltReads (F b) : Layout (form F b shown) :=
  { J := _, Piece := _, split := .refl _, names := fun o : Sub => .inr o.idName ::
      (List.range (proofs o.cls)).map (fun c => .inr (nameOf (o.list c))) ++ (List.finRange 1008).map .inl }
/-- **Two layers on unregistered keys.** -/
def Readers : Prop := ∀ F b (a e : ℝ), 0 < a → 0 < e →
  ∀ [Fintype (More.system F.Ms len).In] [AddCommGroup (More.system F.Ms len).Out],
  let bound {S} (Y : Layout (form F b S)) := @PositionsAt _ _ _ _ _ (form F b S) (Streams.pointwise (Streams.pairs 1008) Place)
    Y (.streams _ (Streams.pairs 1008).write) ‹_› ‹_› (More.keyed F.Ms len).extract (fun q d n =>
      Iop.Chains.yFR { Iop.CompileOuter.nums 241 with nb := 201326590 } q d (n + 1701) ((n + 1701) / 2 ^ 142) a e ^ 2) 1701
  bound (.short (form F b onRequest) fun _ => List.finRange 1008) ∧ bound (saltReads F b)
end Unregistered

namespace Flat
/-- Both readings of a flat proof with a digest: by the digest, and by extraction at each fixed table. -/
def DigestReaders (b : Fips204.Bound) (S : ProofSystem (Table × Shown)) (read : S.Wit → ℕ → Digits flatRing) [Fintype S.In]
    [AddCommGroup S.Out] (ext : Quantum.Extractor S) (ε : ℕ → ℕ → ℕ → ℝ) (c : ℕ) : Prop :=
  DigestAt (Streams.pointwise Ring.source Addr) (.short (byDigest b S) Shown.places) (.streams _ Ring.source.write) ext ε c
    addr (1 / 2 ^ 276) ∧ ∀ T, PlainAt ε c (byExtraction b S read T) ext
/-- **One proof at 142 bits,** with no digest and with one. -/
def Readers : Prop := ∀ b (a e : ℝ), 0 < a → 0 < e →
  (∀ [Fintype (form b).proof.In] [AddCommGroup (form b).proof.Out],
    PlainAt (quantumError a e) 2048 (form b) compiled.extract) ∧
  ∀ [Fintype digestSystem.In] [AddCommGroup digestSystem.Out],
    DigestReaders b digestSystem id digestCompiled.extract (digestQuantumError a e) 2048
end Flat

/-- **One proof at category 3.** -/
def Flat3.Readers : Prop := ∀ b [Fintype Flat3.system.In] [AddCommGroup Flat3.system.Out] (a e : ℝ), 0 < a → 0 < e →
  Flat.DigestReaders b Flat3.system id Flat3.compiled.extract (Flat3.quantumError a e) 4096

namespace Half
/-- **The half form,** against relaxed unforgeability, for each hash of the signatures. -/
def Readers [Shake] : Prop := ∀ b [Fintype system.In] [AddCommGroup system.Out] (a e : ℝ), 0 < a → 0 < e →
  let ext := compiled.extract; let ε := Flat3.quantumError a e
  DigestAt planted (.short (byDigest b) fun x : Shown => x.places) (.streams flatRing Flat.Ring.source.write) ext ε 4096
    Flat.addr (1 / 2 ^ 276) ∧ ∀ T, PlainAt ε 4096 (byExtraction b T) ext
end Half

namespace Registered
/-- **The registered form.** -/
def Readers {E : Type} [Field E] [Algebra Iop.Fields.K E] [Fintype E] (c : Coins E) [Fact (c.hw ≤ 8)] : Prop :=
  ∀ b [Fintype (system c).In] [AddCommGroup (system c).Out] (a e : ℝ), 0 < a → 0 < e →
  DigestAt entries (.short (byDigest c b) Claim.places) (.streams flatRing Flat.Ring.source.write) (extract c)
    (quantumError c a e) (2 ^ 25) Flat.addr (3 / 2 ^ 276) ∧ ∀ T, PlainAt (quantumError c a e) (2 ^ 25) (byExtraction c b T) (extract c)
end Registered

namespace Alone
open Aggregate.Iop.Fidelity.Shown (System sorts)
/-- **The inner proof alone,** for an ideal function on cells. -/
def Readers {β : Type} (ys : List (System β)) [Fintype (Iop.Oracle.Cell sorts)] [Fintype sorts.Val] [AddCommGroup sorts.Val] :
    Prop := Reads ys → ∀ b (a e : ℝ), 0 < a → 0 < e → let ext := (compiled ys).extract
  DigestAt (Lazy.streams Addr) (.short (shown ys b) Claim.places) (.streams module Digest.plant) ext (quantumError a e)
    (2 ^ 23) addr 0 ∧ PlainAt (quantumError a e) (2 ^ 23) (extracted ys b) ext
end Alone

namespace Tree
/-- **The top of the tree.** -/
def Readers : Prop := ∀ F J f b [Fintype (scheme F J f b).proof.In] [AddCommGroup (scheme F J f b).proof.Out] (a e : ℝ),
  0 < a → 0 < e → LayersAt pointwise (.short (scheme F J f b) named) (.streams _ source.write)
    ((check (fixed F f) J).keyed cv).extract (quantumError a e) 1703 addr
/-- Where the whole salt function is shown, it is read at the name of the list. -/
def saltReads (F : Fixed) (J f b) : Layout (scheme { F with salting := shown } J f b) :=
  { J := Name, Piece := Salt, split := .refl _,
    names := fun o : Sub => .inr (nameOf (keys o.list)) :: (named o).map .inl }
/-- **The top of the tree, for calls of the salt hash in superposition.** -/
def SaltReaders : Prop := ∀ (F₀ : Fixed) J f b, let F : Fixed := { F₀ with salting := shown }
  ∀ [Fintype (scheme F J f b).proof.In] [AddCommGroup (scheme F J f b).proof.Out] (a e : ℝ),
  0 < a → 0 < e → LayersAt pointwise (saltReads F₀ J f b) (.streams _ source.write)
    ((check (fixed F f) J).keyed cv).extract (quantumError a e) 1703 addr
end Tree
end Aggregate
