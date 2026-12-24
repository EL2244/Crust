import Refine.NilasRoot.Statement.Game
import Refine.Nilas.Statement.Stock
import NilasRoot.Statement.MoulinMajority
import Common.Hops.Statement.Reduction
/-!
# The premises of the game under a root can be met

One stock signer, Graupel, both forms of Moulin and Gyre's engine are roots that the crate meets. Rime is one too
(`Statement/Rime.lean`), where the forger names the group. The counts of `Carried` ask for a bound on a root's calls of `H`
on every path, which `NilasRoot.GraupelWorks`, `MoulinUnaidedWorks`, `MoulinMajorityWorks`, `GyreWorks` and `RimeWorks` give. The named
roots' own oracles take countably many values, as `Carried` asks. Under Graupel, both forms of Moulin and Gyre's engine refused commands to move the key can end the count (`Refused/Statement.lean`).
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas.Code
open _root_.NilasRoot (Root sharedH graupelHash moulinHash majorityHash gyreHash)

/-- For each policy on lists and anchors the root has a face, under which verifiers hold the key `pk`. -/
def HasFace (Y : Setting) {Z₀ : _root_.NilasRoot.Oracles} (root : Root (sharedH.sum Z₀))
    (pk : Tables Y Z₀ → root.Key → root.σ → PK) : Prop :=
  ∀ holds both anchors, ∃ F : Face Y root, F.holds = holds ∧ F.both = both ∧ F.anchors = anchors ∧ ∀ t x s, F.pk t x s = pk t (F.key x) s
/-- **The named roots.** Under both forms of Moulin the matrix of the key is the value of the root's oracle for ExpandA. -/
def NamedFaces : Prop := ((∀ z, Countable (graupelHash.rest.V z)) ∧ (∀ z, Countable (moulinHash.rest.V z)) ∧
    (∀ z, Countable (majorityHash.rest.V z)) ∧ ∀ p z, Countable ((gyreHash p).rest.V z)) ∧ ∀ Y : Setting,
  (∀ Z₀ L, HasFace Y (.single (O := sharedH.sum Z₀) ((World.romWith Z₀.ν).mldsa false Stock.key L 55))
    fun _ _ s => .of s.1.1 s.1.2) ∧
  (∀ E (F : Graupel.Primitives E) T N C, HasFace Y (.scheme graupelHash (Graupel.model F T N) C id 4) fun _ k _ => k) ∧
  (∀ Q C, HasFace Y (.scheme moulinHash (MoulinUnaided.model Q) C id 4) fun t k _ => ⟨k.1, t (.inr ⟨.expandA k.1, nofun⟩), k.2⟩) ∧
  (∀ G level, HasFace Y (.scheme majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level) fun t k _ =>
    ⟨k.1, t (.inr ⟨.a k.1, nofun⟩), k.2⟩) ∧
  ∀ p E, HasFace Y (.scheme (gyreHash p) (Gyre.Engine.Scheme.model p E) p.C id 2) fun _ k _ => k
/-- **With FIPS 204 as the identity scheme**, the other premises hold: outside calls that are the standard's meet the laws if
their hashes for serial numbers and for lists of the other set are fixed functions, and programs compute Verify with no draw and a
bounded number of calls. -/
def StockFits : Prop := ∀ (T : ℕ) (row : ShortLived.Row) (s : mldsa.params.Set) (G : Stream) (Λ : Layout), ∃ K : Keys,
  let Y : Setting := ⟨T, row, K, s⟩
  K.Standard G Λ (Mldsa.par s) ∧ Nilas.Bounded Y.I 36008 ∧ (∀ k m σ, NoDraw (K.verify k m σ)) ∧
    (∃ (S : Stock Y G Λ) (f : Bytes → Bytes) (h : Bytes → Dig), ∀ g a, serial (S.O g a) = f ∧ Apart Y (S.O g a) h) ∧
    ∀ (S : Stock Y G Λ) (f : Bytes → Bytes) (h : Bytes → Dig), (∀ g a, serial (S.O g a) = f ∧ Apart Y (S.O g a) h) →
      ∃ (C : Calls Y) (W : Tester C.toOutside), C.toOutside = S.toOutside ∧ ∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) 36008
/-- **The two premises of `Solvers`** hold for one stock signer with no oracle of its own and for both forms of Moulin: the root's own oracles
are uniform, and a step makes a bounded number of calls of all oracles. -/
def SolversFit : Prop :=
  (let Z₀ : _root_.NilasRoot.Oracles := ⟨Empty, fun _ => Unit, nofun⟩; Hop.Uniform Z₀.ν [] ∧ ∀ L, (Root.single (O := sharedH.sum Z₀)
    ((World.romWith Z₀.ν).mldsa false Stock.key L 55)).toChallenger.Works false (fun _ => true) (2 * L + 4)) ∧
  ((∃ kinds, Hop.Uniform moulinHash.rest.ν kinds) ∧
    ∀ Q C, (Root.scheme moulinHash (MoulinUnaided.model Q) C id 4).toChallenger.Works false (fun _ => true) 39) ∧
  (∃ kinds, Hop.Uniform majorityHash.rest.ν kinds) ∧
    ∀ G level, (_root_.NilasRoot.majorityRoot G level).toChallenger.Works false (fun _ => true) 1024
end Refine.NilasRoot.Code
