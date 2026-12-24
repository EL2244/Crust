import Refine.NilasRoot.Statement.Faces
import NilasRoot.Refused.Statement.Born
/-!
# Faces of the roots whose key counts from its birth

Under the faces of `NamedFaces` a key is guarded while the root's model protects it, which refused commands to move the key can end
(`NilasRoot.Refused.Lost`). Under the faces below a key is guarded from its birth on. The roots' terms are those of
`NilasRoot.Refused`, and `NilasRoot.Refused.Works` has the counts of their calls.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Common.Threshold Refine.Nilas.Code
open _root_.NilasRoot (Root sharedH graupelHash moulinHash majorityHash gyreHash)

/-- `HasFace` for `Root.born`, where a key is guarded exactly if it was born in the holding that the forger names. -/
def HasBornFace (Y : Setting) {O : _root_.NilasRoot.Oracles} {τ : Types} {X : Scheme τ O.Z O.V} (ι : sharedH.Among O) (M : Model X)
    (C : Finset τ.Id) (enc : τ.Msg → Bytes) (level : Fin 5) (pk : Tables Y ι.rest → τ.Key → PK) : Prop :=
  ∀ holds both anchors, ∃ F : Face Y (.born ι M C enc level), F.holds = holds ∧ F.both = both ∧ F.anchors = anchors ∧
    (∀ t x s, F.pk t x s = pk t (F.key x)) ∧ ∀ t x m σ s, F.guarded t x m s ↔ s.log.Born (F.wit x m σ).origin
def BornFaces : Prop := ∀ Y : Setting,
  (∀ E (F : Graupel.Primitives E) T N C, HasBornFace Y graupelHash (Graupel.model F T N) C id 4 fun _ k => k) ∧
  (∀ Q C, HasBornFace Y moulinHash (MoulinUnaided.model Q) C id 4 fun t k => ⟨k.1, t (.inr ⟨.expandA k.1, nofun⟩), k.2⟩) ∧
  (∀ G level, HasBornFace Y majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level fun t k =>
    ⟨k.1, t (.inr ⟨.a k.1, nofun⟩), k.2⟩) ∧
  ∀ p E, HasBornFace Y (gyreHash p) (Gyre.Engine.Scheme.model p E) p.C id 2 fun _ k => k
end Refine.NilasRoot.Code
