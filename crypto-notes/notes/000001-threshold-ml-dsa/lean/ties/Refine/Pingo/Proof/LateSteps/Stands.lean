import Refine.Pingo.Proof.Bound
import Refine.Pingo.Proof.Late
/-! # Which state a pool of form 3 holds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
/-- In these files the pool takes late binding. -/
@[reducible] def kind : Kind := ⟨true⟩
/-- The state with the stage that waits. -/
def StandsAt {Γ : Family} (K : Signer Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) (key : key.Key) (p : session.bound.Pool) (s : Waits) : Prop :=
  @Bound.Stands Γ kind K O live ⟨s.2⟩ key p s.1

end Late
end Refine.Pingo
