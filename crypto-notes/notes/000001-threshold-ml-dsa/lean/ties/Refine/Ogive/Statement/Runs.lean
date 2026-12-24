import Refine.Ogive.Statement.Making
/-! # Witnesses: runs of the translated calls

Each run stands under some outside calls that meet the laws. It goes from Recover through a pool, a block and List to the reply to
the first test. In the proofs no place has a pick, so the coordinator ends the list, and the parties answer a test that it did not send.
Statement/Calls holds runs of one party up to Call and Release. -/
noncomputable section
namespace Refine.Ogive
open Aeneas Aeneas.Std Result ogive
open Aeneas.Std.alloc.vec (Vec)
variable [ogive.Ext]

/-- The signer x takes the run u through the requests to the pool p. -/
def Steps (x : signer.Signer) : making.Making → List (Vec U8) → pool.Pool → Prop
  | _, [], _ => False
  | u, [b], p => u.step x b.deref = ok (.Ok (.Kept p))
  | u, b :: rest, p => ∃ u' m, u.step x b.deref = ok (.Ok (.Round u' m)) ∧ Steps x u' rest p
/-- The relay takes the replies of each round, and then gives the record z. -/
def Relays : relay.PoolRelay → List (Vec (Vec U8)) → seen.Seen → Prop
  | y, [], z => y.seen = ok (.Ok z)
  | y, v :: rest, z => ∃ q y', relay.PoolRelay.impl.round y v.deref = ok (.Ok q, y') ∧ Relays y' rest z
/-- Party i recovers from the data and gives the replies r to the requests q: Toss, the next request of the pool, Commit, Open, Take
and List, which it approves or helps with. Further requests finish its pool, and one more gets the reply to the first test. -/
def Answers (d data ctx msg : Vec U8) (i : ℕ) (q r : ℕ → Vec U8) : Prop :=
  ∃ seed x fresh u rest p k₀ k₁ k₂ k₃ k₄ k₅ k₆, ∃ b : Vec U8, load.Signer.recover seed d.deref data.deref = ok (.Ok x) ∧ x.i.val = i ∧
    making.Signer.toss x (q 0).deref fresh = ok (.Ok (u, r 0)) ∧ Steps x u (q 1 :: rest) p ∧
    keeper.Keeper.new x = ok k₀ ∧ k₀.keep p = ok (.Ok (), k₁) ∧ block.Keeper.commit k₁ (q 2).deref = ok (.Ok (r 1), k₂) ∧
    block.Keeper.open k₂ (q 3).deref = ok (.Ok (r 2), k₃) ∧ block.Keeper.take k₃ (q 4).deref = ok (.Ok (), k₄) ∧
    (list.Keeper.list k₄ (q 5).deref x.g.did x.g.gid x.i p.set ctx.deref msg.deref = ok (.Ok (r 3), k₅) ∨
      list.Keeper.help k₄ (q 5).deref = ok (.Ok (r 3), k₅)) ∧
    (stage.Keeper.score k₅ b.deref = ok (.Ok (r 4), k₆) ∨ chain.Keeper.flags k₅ b.deref = ok (.Ok (r 4), k₆))
/-- The coordinator of a key of the form f makes the requests q from the replies r, by place, and takes the replies to List. The
requests 0, 2, 4 and 5 go to all places alike. Further replies finish its record of the pool. -/
def Steers (f : Form) (d data ctx msg : Vec U8) (all : ℕ → Vec U8) (q r : ℕ → Vec (Vec U8)) : Prop :=
  ∃ g S J kits y₀ y₁ rest z c₀ c₁ c₂ c₃ c₄ c₅ id s₁ s₂ approvers plan t next, record.group d.deref data.deref = ok (.Ok g) ∧
    form g.terms.form = f ∧ relay.PoolRelay.begin g S J kits = ok (.Ok (y₀, all 0)) ∧
    relay.PoolRelay.impl.round y₀ (r 0).deref = ok (.Ok (q 1), y₁) ∧ Relays y₁ rest z ∧
    coordinator.Coordinator.new g S = ok (.Ok c₀) ∧ c₀.keep z = ok (.Ok id, c₁) ∧ c₁.commit id 1#usize = ok (.Ok (s₁, all 2), c₂) ∧
    s₁.committed c₂ (r 1).deref = ok (.Ok (s₂, q 3)) ∧ s₂.opened c₂ (r 2).deref = ok (.Ok (all 4), c₃) ∧
    session.Coordinator.list c₃ id approvers plan ctx.deref msg.deref = ok (.Ok (t, all 5), c₄) ∧
    t.step c₄ (r 3).deref = ok (.Ok next, c₅)
omit [ogive.Ext] in
/-- The n parties of a key of the form f and their coordinator run together. Among two pairs the pool is whole after the first two
requests. Among three signers the later messages of the pool are chosen for each side alone. -/
def Runs (f : Form) (n : ℕ) : Prop := ∃ (_ : ogive.Ext) (φ : Fns), Computes φ ∧ CoinsEnd φ ∧ ∃ d data ctx msg all q r,
  Steers f d data ctx msg all q r ∧ ∀ p < n, (∀ k < 5, (r k).length = n) ∧
    Answers d data ctx msg (p + 1) (fun k => if k = 1 ∨ k = 3 then (q k).val[p]! else all k) fun k => (r k).val[p]!
end Refine.Ogive
