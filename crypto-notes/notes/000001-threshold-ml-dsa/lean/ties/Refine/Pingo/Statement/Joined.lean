import Refine.Pingo.Statement.Calls
import Refine.Pingo.Statement.Draws
/-! # The steps on the code's own draws -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.JointTest (parts cells)
instance : Nonempty latent.Fixed := ⟨⟨.new _, .repeat _ 0#i64, 0#u64⟩⟩
instance : Nonempty glaze.latent.Latent := ⟨⟨0#usize, 0#i128, .new _⟩⟩

/-- The value o, at the places of streams of Keccak. -/
def onStream {α : Type} (f : Flow) (i : ℕ) (o : Option α) : Option α := if ∃ d, Gives d f i then o else none
/-- O with the programs Fix, Latent and Nonce in the place of its draws. T gives the vectors of a rotation, and S the shape of a turn. -/
def own (O : Outside) (r : Coin.Row) (T : latent.Twist → Squares.Vectors) (S : ℕ → Shaped) (A : Common.Mat) : Outside := { O with
  fix f i := onStream f i <| (fixAt f i).map fun y => (epsilon (IsFixed · y.1), y.2)
  latent x w f i := onStream f i <| (latentAt (fun t => (x.direction.val[t.val]!).val) x.u.val w.shift.val (T w) f i).map fun y =>
    (epsilon (IsLatent · y.1), y.2)
  nonce n l f i := (nonceAt r (S n) A (fun t => (l.g.val[t.val]!).val) f i).map fun y =>
    ((Common.modq (parts y.1).1, List.ofFn fun k => (cells (Common.image A (parts y.1)) k).val), y.2) }

/-- fix, draw and build meet the premises of Refines with these programs, if rotations, group and shapes are in their ranges and Prompt holds, which is not shown. -/
def Joined : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : key.Key) (K : Signer Γ) O live T S A,
  OnRow key.group.val.d Γ.row → MeetsRest key O live →
  (∀ tr b k p, ∀ w ∈ O.twist tr b k p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) →
  (∀ (n : ℕ) t, key.turns.val[n]? = some (some t) → Prompt ∧ IsGroup key.group.val A ∧ IsShape t.shape Γ.row (S n)) →
  Meets key K (own O Γ.row T S (Fips204.toMat A)) live

end Refine.Pingo
