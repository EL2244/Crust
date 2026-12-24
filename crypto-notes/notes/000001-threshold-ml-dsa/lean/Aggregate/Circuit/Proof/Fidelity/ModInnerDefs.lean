import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Inner.Statement.Events
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Statement.Scheme

open Classical Aggregate.Iop.Oracle Aggregate.Iop.MessageClaim Aggregate.Iop.ClaimFold
open Aggregate.Iop.FoldGame hiding foldGame Miss doomedAfter
open Aggregate.Iop.Events (Index Call digOf regDig climb Hashed Bundle Snd Five)

namespace Aggregate.Iop.Mod.Fidelity.Inner

variable {T : Sorts} {E : Type} [Field E] (G : Game T) (D : Compressed.DB (Cell T) T.Val) {X : Index T}
variable {A : Type} (F : Reader T E) (S : Snd E X A) (b : Bundle E X A)

structure Played : Prop where
  named : ∀ c < b.f.k, b.shard c < 2 ^ b.call.depth ∧ b.call.com (b.shard c) ≠ none ∧
    1 ≤ b.weight c ∧ b.weight c ≤ 2 ^ b.f.ln - 64 ∧ (b.msgList c).length = b.weight c ∧
    digOf G D b.call.salt G.msgLab (G.code (b.msgList c)) = some (b.dg c)
  words : b.f.toPinned ∈ F.systems ∧ b.salt = b.call.salt ∧
    regDig G D b.call b.call.depth 0 = some b.root ∧ b.c < b.f.k
  sameClass : S.levels b.f.toPinned = b.call.depth
  runs : (climb G D b.call.salt b.com (b.shard b.c) b.free).isSome ∧ G.Linked D b.fold ∧
    (D b.fold.last).isSome ∧ G.Linked D b.inner ∧ (D b.inner.last).isSome ∧
    ∀ p ws lab l, b.rows p = some ws → G.shape b.inner.start p = some (lab, l) →
      (D (.hash b.inner.start.salt lab ws)).isSome
  reg : b.inner.start.salt = b.call.salt → b.call.com (b.shard b.c) = some (S.com b.inner.start) →
    G.derived b.inner.start (b.call.word (b.shard b.c)) ∧ Hashed G D (.first b.inner.start) fun p =>
      if G.isCom b.inner.start p then some (b.call.word (b.shard b.c) p) else none

structure Shown : Prop where
  salts : b.inner.start.salt = b.salt ∧ b.fold.start.salt = b.salt
  path : b.free.length = S.levels b.f.toPinned ∧
    climb G D b.salt b.com (b.shard b.c) b.free = some b.root
  inner : G.inner b.inner.start ∧ S.com b.inner.start = b.com ∧ G.weight b.inner.start = b.weight b.c ∧
    G.msgPtrs b.inner.start = [b.dg b.c] ∧ G.room b.inner.start = 2 ^ b.f.ln - 64
  fold : ¬ G.inner b.fold.start ∧ b.fold.start.tag = F.tag ∧
    F.opening b.fold.start.msg = some ⟨6 * b.f.k, b.f.name, b.f.dgs, b.f.inners⟩ ∧
    b.f.dgs = (List.range b.f.k).map b.dg ∧
    b.fold.round = (order b.f.MU b.f.M b.f.Cz).length ∧ ∀ u, D b.fold.last = some u →
      let s := state F b.f b.fold (b.fold.vals D) (F.draw u)
      b.acc.1 = s.Q ∧ b.acc.2 * ClaimFold.weight b.f.S s.γ b.f.P s.Q = s.claim
  native : G.runs b.inner ∧ Hashed G D b.inner b.rows ∧
    ∀ u, D b.inner.last = some u → let L := S.left b (b.inner.vals D) u
      b.f.inners b.c = { L with Mv := (b.f.inners b.c).Mv } ∧ ∀ ρ, ρ.length = b.weight b.c →
        digOf G D b.inner.start.salt G.msgLab (G.code ρ) = some (b.dg b.c) →
        MM b.f.ln (Scheme.word (ρ.map F.bytes)) L.zo L.zc = (b.f.inners b.c).Mv →
        S.passes b (b.inner.vals D) u ρ

structure Premises : Prop where
  fidelity : ∀ D b, Played G D F S b → S.rows D b → Shown G D F S b
  accept : ∀ D b, Played G D F S b → S.rows D b → ∀ vals u ρ, S.passes b vals u ρ →
    Five b (S.left b vals u) → ∀ com opened, G.derived b.inner.start com →
    (∀ p, G.isCom b.inner.start p → opened p = some (com p)) →
    (∀ p ws, b.rows p = some ws → opened p = some ws) → G.accepts ⟨b.inner, [ρ], com, opened⟩ vals u
  good : ∀ D b, Played G D F S b → S.rows D b → S.valid b → b.call.com (b.shard b.c) = some b.com →
    G.holds b.inner.start (b.call.word (b.shard b.c)) [b.msgList b.c] → S.ok b

end Aggregate.Iop.Mod.Fidelity.Inner
