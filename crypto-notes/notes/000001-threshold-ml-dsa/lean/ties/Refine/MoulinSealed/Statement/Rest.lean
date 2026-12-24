import Refine.MoulinSealed.Statement.Chain
/-! # The claims on the small calls -/
noncomputable section
namespace Refine.MoulinSealed
open Classical Common MoulinMajority Refine.Moulin Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
variable {G : Setup} (R : Reading G)

structure RestClaim : Prop where
  /-- With no sum due, whether the layer is on or off, handed tags and an idle round are out of turn. -/
  quiet : letI := R.X.ext; ∀ i keys ch olds news (y : sealed.party.Layer) tags last incoming, Seated R ch olds news i keys → (show Octets from y.due).val = [] →
    y.handed ch tags ⦃ r => r = .OutOfTurn ⦄ ∧ y.idle ch last incoming ⦃ r => r = (.Err .OutOfTurn, y, ch) ⦄
  fresh : letI := R.X.ext; (∀ on, sealed.party.Layer.new on = .ok ⟨on, alloc.vec.Vec.new U8, alloc.vec.Vec.new U8⟩) ∧
    ∀ seed, sealed.party.Layer.off seed ⦃ y => y.on = false ∧ (show Octets from y.due).val = [] ⦄
  lastOff : letI := R.X.ext; ∀ (P : Type) I (s : sealed.chain.Preparing P) ms, s.chain.on = false → sealed.chain.Preparing.open_last I s ms ⦃ r => ∃ v, r = .Ok v ∧ v.val = ms.val ⦄
  none : letI := R.X.ext; ∀ x set c on, committee.Task.reshare x set c = .ok none → sealed.chain.Keying.reshare x set c on = .ok none
  reads : letI := R.X.ext; (∀ y : sealed.party.Layer, y.is_on = .ok y.on) ∧ (∀ c : sealed.chain.Chain, c.is_on = .ok c.on) ∧ ∀ (P : Type) (I : prepare.Program P),
    (∀ s, sealed.party.Prepare.early I s = .ok s.inner.early ∧ sealed.party.Prepare.is_early I s = prepare.Prepare.is_early I s.inner) ∧
    ∀ s, sealed.chain.Preparing.group I s = .ok s.inner.follower.early.ch.group ∧ sealed.chain.Preparing.channel I s = .ok s.inner.follower.early.ch
end Refine.MoulinSealed
