import Gyre.Async.Proof.Signing.StageInv
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {σ σf : State ℕ (V L)}

theorem Below.noLuck (h : Below σ σf) {c : Ctx Fq (V L) ℕ} (hn : c.NoLuck σf) : c.NoLuck σ := h.noLuck' hn
end Gyre.Async.Base
