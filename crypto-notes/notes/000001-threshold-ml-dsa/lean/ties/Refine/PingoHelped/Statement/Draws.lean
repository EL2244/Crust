import Refine.PingoHelped.Statement.Calls
import Refine.PingoHelped.Statement.Nonce
import Refine.Pingo.Statement.Steering
/-! # The steps on the code's own rotation, steering and draws

The premises of Refines, shown for the code's own calls. propose and matrix read floats and are not translated: they enter by the laws
Proposes and Matrices of Refine.Pingo. Prompt says that each queue of the rounding ends within 2^56 turns. None of the three is shown. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open _root_.Pingo
open pingo (latent.Twist steer.Table.new)
open List (ofFn)

/-- The table of the group is that of Table::new on a public part that holds the matrix and the low part of the model's key k. -/
def Steered (g : key.Group) (k : Common.KeyOnly.Public) : Prop :=
  IsPublicKey g.public k ∧ steer.Table.new g.public g.d.row.dev2 = .ok g.steering
/-- The group holds the samplers of its row and the matrix A, and the shape of each own turn n is S n. -/
def Drawing (key : key.Key) (r : Coin.Row) (A : Vector (Vector Fips204.Rq 5) 6) (S : ℕ → Shaped) : Prop :=
  ∀ (n : ℕ) t, key.turns.val[n]? = some (some t) → Samples key.group.val.samplers key.group.val.d key.group.val.public A ∧ IsShape t.shape r (S n)

/-- steer and twist meet their premises with the model's choice under the rules of the specification and with the model's printed
rotation. Each pick is fit. -/
def OwnRest : Prop := ∀ [Ext] [Nonempty Scores.KeptWords], Proposes → Matrices → Words64 → ∀ (key : key.Key) r k,
  OnRow key.group.val.d r → Steered key.group.val k → ∃ twist void matrix steer, ∃ toW : latent.Twist → Scores.printed.W,
    (∀ (O : Outside) live, MeetsEngine (partsOf key) O live → MeetsRest key { O with twist, void, matrix, steer } live) ∧
    (∀ tr b k p, ∀ w ∈ twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (Scores.vectors (toW w).2) ∧
      Scores.printed.shift (toW w) = w.shift.val ∧ Scores.printed.matrix (toW w) = matrix w ∧ (Scores.printed.void (toW w) ↔ void w = true)) ∧
    (∀ mu x, Common.fixed shake (Pingo.steer (.spec r.active r.dev2) k mu x) =
      pure ((steer mu (ofFn fun c => (x c).val)).map World.pickOf)) ∧
    ∀ mu l, ∀ c ∈ steer mu l, JointTest.Fit (World.pickOf c).c

/-- fix, draw and build meet their premises with the model's programs Fix, Latent and Nonce, if rotations, group and shapes are in
their ranges. -/
def Joined : Prop := ∀ [Ext], Prompt → Words64 → ∀ (key : key.Key) r O live T S A, OnRow key.group.val.d r → MeetsRest key O live →
  (∀ tr b k p, ∀ w ∈ O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) → Drawing key r A S →
  Meets key (own O r T S (Fips204.toMat A)) live

/-- So, with the code's own engine, such a key meets all premises of Refines on calls outside. -/
def OwnCalls : Prop := ∀ [Ext] [Nonempty Scores.KeptWords], Proposes → Matrices → Prompt → Words64 →
  ∀ (Γ : Family) (key : key.Key) (K : Signer Γ) k A S, IsKey key K → Steered key.group.val k → Drawing key Γ.row A S →
  ∃ O live, Meets key O live

end Refine.PingoHelped
