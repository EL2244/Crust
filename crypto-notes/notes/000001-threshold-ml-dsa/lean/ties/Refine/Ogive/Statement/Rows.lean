import Refine.Ogive.Statement.Values
/-! # The calls that find a row or read a value -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
variable [ogive.Ext]

structure RowClaims : Prop where
  /-- Row::find gives the row of Tables 1 and 2 with this number, if there is one. -/
  find : ∀ n, params.Row.find n ⦃ r => Option.Rel IsRow r (Row.find n.val) ⦄
  row : ∀ x ρ, IsRow x ρ → params.Row.impl.number x ⦃ n => n.val = ρ.number ⦄ ∧
    params.Row.impl.pieces x ⦃ p => (p = .Stock ↔ ρ.vp1 = 0) ⦄ ∧ params.Row.on_grid x ⦃ b => (b = true ↔ ρ.L ≠ 0) ⦄ ∧
    params.Row.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄
  group : ∀ x g, IsGroup x g → group.Group.public_key x ⦃ k => bytes k.val = g.pk ⦄ ∧
    group.Group.impl.gid x ⦃ d => bytes d.val = g.gid ⦄ ∧ group.Group.description_id x ⦃ d => bytes d.val = g.did ⦄ ∧
    group.Group.form x ⦃ f => form f = g.τ.form ⦄ ∧ group.Group.row x ⦃ r => IsRow r g.τ.row ⦄ ∧
    group.Group.approvers x ⦃ t => t.val = g.τ.T ⦄ ∧ ∀ S, group.Group.serves x S ⦃ b => (b = true ↔ g.τ.Serves S.val) ⦄
  signer : ∀ x s, IsSigner x s → signer.Signer.group x ⦃ y => IsGroup y s.g ⦄ ∧ signer.Signer.party x ⦃ i => i.val = s.i ⦄
end Refine.Ogive
