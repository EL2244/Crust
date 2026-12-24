import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]

def vecL (L : Type) [Field L] [Algebra Fq L] (n : ℕ) : (Fin n → Fq) →ₗ[Fq] V L where
  toFun := vec
  map_add' x y := funext fun c => by simp only [vec, nth, Pi.add_apply]; split_ifs <;> simp
  map_smul' a x := funext fun c => by
    simp only [vec, nth, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [Algebra.smul_def]

end Gyre.Async.Base
