import Refine.PingoHelped.Statement.Shape
import Rust.PingoHelped.Funs.Nonce
/-! # The nonce of an attempt

build computes the model's integer program Nonce on the words of its stream, in the terms of Refine.Pingo.Statement.Draws. No claim here
gives the law of a value, and no premise here ties inverse and phi to kappa or to the rest: Statement.Shape does, for a shape that the key
check gives. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped
open pingo (params.Derived params.FORMAT shape.Shape)
open _root_.Pingo Refine.Pingo
open Refine.Mldsa (Gives)
open _root_.JointTest (cells parts)

/-- s holds the samplers of the row of d for cells of 10 bits, and p the format and the matrix A. -/
def Samples (s : nonce.Samplers) (d : params.Derived) (p : glaze.fips.Public) (A : Vector (Vector Fips204.Rq 5) 6) : Prop :=
  nonce.Samplers.with d.row 10#u32 = .ok s ∧ p.format = params.FORMAT ∧ Mldsa.IsMatrix p.a A

/-- Samplers::with returns on each row, and build computes Nonce, with the model's cells of the image. -/
def Nonces : Prop := Words64 → ∀ d r, OnRow d r → (∃ s, nonce.Samplers.with d.row 10#u32 = .ok s) ∧
  ∀ s p A (t : shape.Shape) S x f i (g0 : Slice I128) g, Samples s d p A → IsShape t r S → Gives x f i →
    ints g0.val = (List.ofFn g).take 256 → ∑ k : Fin 257, g k ^ 2 < 2 ^ 170 →
    (Prompt → nonceAt r S (Fips204.toMat A) g f i = none → nonce.build x s p t g0 = .div) ∧
    ∀ y ∈ nonceAt r S (Fips204.toMat A) g f i, nonce.build x s p t g0 ⦃ n x' => Gives x' f y.2 ∧
      n.y.length = 11 ∧ joined n.y.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ n.cells.length = 6 ∧ n.cells.val.flatMap (nats ·.val) =
        List.ofFn fun k => (cells (Common.image (Fips204.toMat A) (parts y.1)) k).val ⦄

end Refine.PingoHelped
