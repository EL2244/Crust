import Refine.RangeKeys.Statement.Claims
import Refine.NilasRoot.Statement
import Rust.RangeKeysRoot.Funs
/-!
# The approver under a root

It holds the group of its domain and list, tests a card on it, applies the policy, and gives the string of the vouches or the model's
X.509 string under the unit of range keys, for another key than the anchor's. That the list's dates are seconds is not
tested. The claim is functional, and the model's bound under a root is not carried to these calls.
-/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Classical
open Refine.Nilas (label)
open Refine.NilasRoot (Allows HoldsAnchor serial)

/-- The key and the terms of a card that passes, if the policy allows the terms at this time. -/
def Spec.approved (O : Oracles) (g : Group) (p : nilas_root.Policy) (card : Bytes) (now : ℕ) : Except Abort (Bytes × Terms) :=
  (checkCard O g card).bind fun k => if Allows p k.2 now then .ok k else .error .Terms

/-- **The approver.** A card has under 2^61 bytes. -/
def Approves : Prop := ∀ O [X : Ext],
  (∀ (domain : A32) (list : Slice U8) p, Wide → Runs X O → root.Approver.new domain list p ⦃ r =>
    ∃ y, shape.Group.new domain list = ok y ∧ r = match y with | .Ok grp => .Ok ⟨grp, p⟩ | .Err e => .Err e ⦄) ∧
  ∀ g (a : root.Approver), Under X O a.group g → ∀ (card : Slice U8) (now : U64), card.val.length < 2 ^ 61 →
    let y := approved O g a.policy (bytes card.val) now.val
    root.Approver.plain a card now ⦃ r => Replies id r (y.map fun k => statement g k.1 k.2) ⦄ ∧
    ∀ anchor m, HoldsAnchor anchor m → root.Approver.x509 a anchor card now ⦃ r => Replies id r (y.bind fun k =>
      if k.1 = bytes anchor.key.val then .error .Terms else
      (_root_.NilasRoot.X509.stringIn (label "range-keys") m (serial O.toOracles (statement g k.1 k.2)) g.h k.1 k.2).elim
        (.error .Terms) .ok) ⦄

end Refine.RangeKeys
