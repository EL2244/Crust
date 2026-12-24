import Refine.Ogive.Statement.Runs
/-! # Witnesses that reach a response -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Result ogive
open Aeneas.Std.alloc.vec (Vec)

/-- Under some outside calls that meet the laws, a party of two pairs recovers, makes a pool and a block, approves a list, tests a
place that has a pick, and answers Call with a part of 1,600 bytes. The requests q are made by hand. -/
def Called : Prop := ∃ (_ : ogive.Ext) (φ : Fns), Computes φ ∧ ∃ (d data ctx msg : Vec U8) (q r : ℕ → Vec U8),
  ∃ seed x fresh u p k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇, load.Signer.recover seed d.deref data.deref = ok (.Ok x) ∧ x.g.terms.form = .Pairs ∧
    making.Signer.toss x (q 0).deref fresh = ok (.Ok (u, r 0)) ∧ u.step x (q 1).deref = ok (.Ok (.Kept p)) ∧
    keeper.Keeper.new x = ok k₀ ∧ k₀.keep p = ok (.Ok (), k₁) ∧ block.Keeper.commit k₁ (q 2).deref = ok (.Ok (r 1), k₂) ∧
    block.Keeper.open k₂ (q 3).deref = ok (.Ok (r 2), k₃) ∧ block.Keeper.take k₃ (q 4).deref = ok (.Ok (), k₄) ∧
    list.Keeper.list k₄ (q 5).deref x.g.did x.g.gid x.i p.set ctx.deref msg.deref = ok (.Ok (r 3), k₅) ∧
    chain.Keeper.flags k₅ (q 6).deref = ok (.Ok (r 4), k₆) ∧ chain.Keeper.call k₆ (q 7).deref = ok (.Ok (r 5), k₇) ∧
    (r 5).length = 1600
/-- Under some outside calls that meet the laws, one of three signers recovers, makes a pool and a block, approves a list, scores a
place that has a pick, answers Release with 1,664 bytes, and takes its own seal at Reclaim. The requests are made by hand. -/
def Released : Prop := ∃ (_ : ogive.Ext) (φ : Fns), Computes φ ∧ ∃ (d data ctx msg : Vec U8) (q r : ℕ → Vec U8),
  ∃ seed x fresh u rest p k₀ k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈, load.Signer.recover seed d.deref data.deref = ok (.Ok x) ∧
    x.g.terms.form = .Three ∧ making.Signer.toss x (q 0).deref fresh = ok (.Ok (u, r 0)) ∧ Steps x u rest p ∧
    keeper.Keeper.new x = ok k₀ ∧ k₀.keep p = ok (.Ok (), k₁) ∧ block.Keeper.commit k₁ (q 1).deref = ok (.Ok (r 1), k₂) ∧
    block.Keeper.open k₂ (q 2).deref = ok (.Ok (r 2), k₃) ∧ block.Keeper.take k₃ (q 3).deref = ok (.Ok (), k₄) ∧
    list.Keeper.list k₄ (q 4).deref x.g.did x.g.gid x.i p.set ctx.deref msg.deref = ok (.Ok (r 3), k₅) ∧
    stage.Keeper.score k₅ (q 5).deref = ok (.Ok (r 4), k₆) ∧ stage.Keeper.release k₆ (q 6).deref = ok (.Ok (r 5), k₇) ∧
    (r 5).length = 1664 ∧ stage.Keeper.reclaim k₇ (q 7).deref = ok (.Ok (), k₈)
end Refine.Ogive
