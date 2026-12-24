import Refine.Graupel.Statement.Coordinator
/-! # The identifier of a key, and the readers of a share -/
namespace Refine.Graupel
open Aeneas Aeneas.Std Aeneas.Std.WP Rust graupel
/-- The identifier is the party's handle, each reader gives its field, held copies a secret of its length,
and a report is written field by field. -/
def Readers : Prop :=
  (∀ (N : Usize) (x : Slice U8), x.length = N.val → key.held N x ⦃ z => z.val.val = x.val ⦄) ∧
  (∀ o c g h, key.report o c g h ⦃ y => bytes y.val = le 8 o.val ++ bytes c.val ++ groupBytes g ++ bytes h.val ⦄) ∧
  (∀ (C : Setting) g, C.HoldsGroup g → @key.GroupKey.id C.X g ⦃ d => dig d = C.p.handle ⦄) ∧
  ∀ k, key.KeyShare.impl.order k ⦃ y => y = k.order ⦄ ∧ key.KeyShare.impl.committee k ⦃ y => y = k.committee ⦄ ∧
    key.KeyShare.impl.group k ⦃ y => y = k.group ⦄ ∧ key.KeyShare.impl.party k ⦃ y => y = k.party ⦄ ∧
    key.KeyShare.impl.share k ⦃ y => y.val = k.share.val.val ⦄ ∧
    key.KeyShare.impl.pair_keys k ⦃ y => y.val = k.pair_keys.val.val ⦄ ∧ key.KeyShare.impl.coin_key k ⦃ y => y = k.coin_key.val ⦄
end Refine.Graupel
