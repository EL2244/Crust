import Refine.Flat203.Statement.Held
import Refine.Flat.Statement.Readers

/-! # The quantum bounds on the code on held keys at 203 bits a round

Flat/Statement/Readers gives the errors, the costs and the limits. The half form ends at relaxed unforgeability at SHAKE
itself, which EUF-CMA does not give and the model's step to lattice problems does not reach. -/

noncomputable section
namespace Refine.Flat203
open Common _root_.Aggregate Refine.Flat Aggregate.Quantum.Tables
open Refine.Aggregate (Sha)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr addr)

/-- **Quantum adversaries on the model's hash,** by the digest on uniform streams and by extraction, in both forms. -/
def Shadows : Prop := ∀ b (r : Sha) (a e : ℝ), 0 < a → 0 < e →
  let sha (G : In → Val) T := cells.withStreams.patch (both G T) r
  let ε := Aggregate.Flat3.quantumError a e
  let Λ := Solvers.streams (Place := Addr) _ Aggregate.Flat.Ring.source.write
  (∀ [Fintype (wholeD b).proof.In] [AddCommGroup (wholeD b).proof.Out],
    DigestOnCode (F := wholeD b) (code .Whole) ε 4096 (Streams.pointwise Aggregate.Flat.Ring.source Addr)
      Aggregate.Flat.Shown.places Λ Aggregate.Flat3.compiled.extract addr (1 / 2 ^ 276) Play.whole sha) ∧
  (∀ T [Fintype (wholeE b T).proof.In] [AddCommGroup (wholeE b T).proof.Out],
    PlainOnCode (F := wholeE b T) (code .Whole) ε 4096 Aggregate.Flat3.compiled.extract Play.whole (sha · T)) ∧
  (∀ [Fintype (halfD b).proof.In] [AddCommGroup (halfD b).proof.Out],
    DigestOnCode (F := halfD b) (code .Half) ε 4096 Aggregate.Half.planted (fun x : Aggregate.Half.Shown => x.places) Λ
      Aggregate.Half.compiled.extract addr (1 / 2 ^ 276) Play.half sha) ∧
  ∀ T [Fintype (halfE b T).proof.In] [AddCommGroup (halfE b T).proof.Out],
    PlainOnCode (F := halfE b T) (code .Half) ε 4096 Aggregate.Half.compiled.extract Play.half (sha · T)

end Refine.Flat203
