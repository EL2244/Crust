import Refine.PingoHelped.Statement.Store
import Refine.PingoHelped.Statement.DealtOwn
import Refine.PingoHelped.Statement.DealtDesk
import Rust.PingoHelpedDealtKey.Funs
/-! # The key that a holder derives for dealt masks

The allocator never refuses. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range)

/-- The groups of 1 to a + 1 among 25 holders that hold i, as rising numbers. -/
def groupsOf (i a : ℕ) : List ℕ := (range (2 ^ 25)).filter fun G => G.testBit i ∧ size G ≤ a + 1
/-- What all know of the key on the plan x. -/
def groupOf (x : Plan) (kid tr : Bytes) : Group := ⟨x.row, x.line.cell, x.approvers, x.receivers, kid, tr, 0, 0⟩
/-- The signer of the store k. Its piece is its share and its rest. -/
def signerOf (k : Keyed) (tr : Bytes) (κ : Fin 128 → ℤ) : Signer :=
  ⟨groupOf k.x k.kid tr, k.i, fun q => k.sigma (2 ^ k.i ||| 2 ^ q), (1024 : Fq)⁻¹ • Common.modq (k.share k.x.all).1, κ⟩

/-- The group of a record for dealt masks meets the premises on a group, on steering and on Combine. -/
def Glues : Prop := Words64 → ∀ g x y, IsRecord g x y → x.Dealt → IsGroup g (groupOf x (bytes g.kid.val) (Fips204.real.h y.pk 64)) ∧
  Verifies g (matrix y.rho) (flat g.fraction.val) ∧ key.dealt.steering g ⦃ T => ∃ steer, Steers T steer ⦄

/-- dealt_key refuses a key of another form, and a failed draw or key check. Else it gives a key that meets the premises on key and shape,
with the seed of each of these groups. -/
def Stores : Prop := ∀ [pingo.Keys], Words64 → ∀ s y k, IsStore s y k →
  (k.x.line.dealt = false → key.dealt.Store.dealt_key s = .ok (.Err .Refused)) ∧
  (k.x.Dealt → let r := shaping k.x.line; let x := k.rest k.x.all
    key.dealt.Store.dealt_key s ⦃ v => match if k.Good then (checked r 1024 x).toOption else none with
      | some κ => ∃ key, v = .Ok key ∧ key.group = s.group ∧ let S := signerOf k (Fips204.real.h y.pk 64) κ
          IsKey key S ∧ Equipped key S.toGroup ∧ IsShape key.turn.shape r (shapeOf r 1024 x κ) ∧ key.groups.a.val = k.x.receivers ∧
          nats key.groups.groups.val = groupsOf k.i k.x.receivers ∧ key.groups.seeds.val.map (bytes ·.val) = (groupsOf k.i k.x.receivers).map k.sigma
      | none => v = .Err .Own ⦄)

end Refine.PingoHelped.Dealt
