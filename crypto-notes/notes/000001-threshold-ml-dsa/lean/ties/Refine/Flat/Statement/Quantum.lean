import Refine.Flat.Statement
import Refine.Flat.Statement.Readers

/-! # The quantum bounds on the code at 142 bits a round

Statement/Readers gives the errors, the costs and the limits. -/

noncomputable section
namespace Refine.Flat
open Common _root_.Aggregate Refine.Aggregate
open Aggregate.Flat (Addr addr form byDigest digestSystem compiled digestCompiled quantumError digestQuantumError)

/-- **Quantum adversaries on the model's hash,** with no digest, by the digest on uniform streams, and by extraction. -/
def Shadows : Prop := ∀ b (r : Sha) (a e : ℝ), 0 < a → 0 < e →
  let sha (G : In → Aggregate.Reader.Val) T := cells.withStreams.patch (both G T) r
  (∀ T [Fintype (form b).proof.In] [AddCommGroup (form b).proof.Out],
    PlainOnCode (F := form b) (code false) (quantumError a e) 2048 compiled.extract Play.plain (sha · T)) ∧
  (∀ [Fintype (byDigest b digestSystem).proof.In] [AddCommGroup (byDigest b digestSystem).proof.Out],
    DigestOnCode (F := byDigest b digestSystem) (code true) (digestQuantumError a e) 2048
      (Streams.pointwise Aggregate.Flat.Ring.source Addr) Aggregate.Flat.Shown.places
      (.streams _ Aggregate.Flat.Ring.source.write) digestCompiled.extract addr (1 / 2 ^ 276) Play.shown sha) ∧
  ∀ T [Fintype (extracted b T).proof.In] [AddCommGroup (extracted b T).proof.Out],
    PlainOnCode (F := extracted b T) (code true) (digestQuantumError a e) 2048 digestCompiled.extract Play.shown (sha · T)

end Refine.Flat
