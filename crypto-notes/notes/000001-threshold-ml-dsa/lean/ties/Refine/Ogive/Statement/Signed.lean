import Refine.Ogive.Statement.Values
/-! # A witness that reaches a signature -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Result Rust ogive
open Aeneas.Std.alloc.vec (Vec)

/-- Under some outside calls that meet the laws, the coordinator of a key of two pairs and party 1 run from Recover to a signature
that Verify of FIPS 204 accepts. Each request q to party 1 is the coordinator's, and each of its replies stands at place 0 of the
list r. The replies at the other places are made by hand. In the proof the key and the signature come from another run, these
replies are fitted to cancel the party's parts, and the other pair could not recover. -/
def Signed : Prop := ∃ (_ : ogive.Ext) (φ : Fns), Computes φ ∧ ∃ (d data ctx msg sig : Vec U8) (q : ℕ → Vec U8)
  (r : ℕ → Vec (Vec U8)),
  (∃ g S J kits y₀ y₁ z c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ id s₁ s₂ approvers plan t₀ t₁ t₂ q₁ q₃ q₆ q₇ last,
    record.group d.deref data.deref = ok (.Ok g) ∧ g.terms.form = .Pairs ∧ relay.PoolRelay.begin g S J kits = ok (.Ok (y₀, q 0)) ∧
    relay.PoolRelay.impl.round y₀ (r 0).deref = ok (.Ok q₁, y₁) ∧ y₁.seen = ok (.Ok z) ∧
    coordinator.Coordinator.new g S = ok (.Ok c₀) ∧ c₀.keep z = ok (.Ok id, c₁) ∧ c₁.commit id 1#usize = ok (.Ok (s₁, q 2), c₂) ∧
    s₁.committed c₂ (r 1).deref = ok (.Ok (s₂, q₃)) ∧ s₂.opened c₂ (r 2).deref = ok (.Ok (q 4), c₃) ∧
    session.Coordinator.list c₃ id approvers plan ctx.deref msg.deref = ok (.Ok (t₀, q 5), c₄) ∧
    t₀.step c₄ (r 3).deref = ok (.Ok (.Test t₁ q₆), c₅) ∧ t₁.step c₅ (r 4).deref = ok (.Ok (.Call t₂ q₇), c₆) ∧
    t₂.step c₆ (r 5).deref = ok (.Ok (.Released (some sig) last), c₇) ∧
    q₁.val[0]! = q 1 ∧ q₃.val[0]! = q 3 ∧ q₆.val[0]! = q 6 ∧ q₇.val[0]! = q 7 ∧
    Fips204.verify Fips204.ml65 Fips204.real Mldsa.used (bytes g.pk.val) (bytes msg.val) (bytes sig.val) (bytes ctx.val) =
      some (some true)) ∧
  ∃ seed x fresh u p k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇, load.Signer.recover seed d.deref data.deref = ok (.Ok x) ∧ x.i.val = 1 ∧
    making.Signer.toss x (q 0).deref fresh = ok (.Ok (u, (r 0).val[0]!)) ∧ u.step x (q 1).deref = ok (.Ok (.Kept p)) ∧
    keeper.Keeper.new x = ok k₀ ∧ k₀.keep p = ok (.Ok (), k₁) ∧ block.Keeper.commit k₁ (q 2).deref = ok (.Ok (r 1).val[0]!, k₂) ∧
    block.Keeper.open k₂ (q 3).deref = ok (.Ok (r 2).val[0]!, k₃) ∧ block.Keeper.take k₃ (q 4).deref = ok (.Ok (), k₄) ∧
    list.Keeper.list k₄ (q 5).deref x.g.did x.g.gid x.i p.set ctx.deref msg.deref = ok (.Ok (r 3).val[0]!, k₅) ∧
    chain.Keeper.flags k₅ (q 6).deref = ok (.Ok (r 4).val[0]!, k₆) ∧ chain.Keeper.call k₆ (q 7).deref = ok (.Ok (r 5).val[0]!, k₇)
end Refine.Ogive
