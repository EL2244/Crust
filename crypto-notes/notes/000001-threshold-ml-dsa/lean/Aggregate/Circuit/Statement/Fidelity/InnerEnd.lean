import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
import Aggregate.Circuit.Statement.Fidelity.OuterParameters
/-! # The inner games on the rows of the outer circuit

This module links the soundness games of the inner proofs to the outer relation (section 8 of specs/moraine-two-layer.md), for the ring digest of section 1 of
specs/two-layer-variants.md. `Hosts` says that the matrices of a system hold the
recorded circuit, and `Called` says that a database of hash calls holds the registration of a key list. `texts` keeps
the messages of at most 207 bytes, and `play` builds the play
that a bundle gives
for a registration call, a system, an inner proof,
a trapdoor and two transcript chains. -/
open Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Placement Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Events Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ} {β : Type} (F : Fixed Nw)

/-- The system `b` hosts the circuit that `y` describes. `placed` says that the matrices of `b` hold the recording `R`
under the placement `pl`, and `within` says that `R` contains the recorded part of `y.whole`, mapped by `emb`. `name`
equates the name words of `y` with the key of `b`, and `sizes` equates its two table sizes, its count of inner proofs,
its value nu and its height of the tree of shards with those of `b`. `key` says that the extension Tab of the tables
equals, at every point, the sum over the entries `y.pinned.key`. `clear` says that, for every witness `W`, the digest
word that inner verifier `c` takes for word `x` of the plane block of spare slot `k` is the word of `W` at address
`F.clear b c k x`. `read` says that such a digest word exists for blocks 7 to 14 of all 16 spare slots and for blocks
20 to 24 of the slots below 11. -/
structure Hosts (b : Cls) (y : System β) (R : Placement.Recorded E4) (pl : Placement) : Prop where
  placed : Placed (sysOf F b []) R pl
  within : Within (y.whole.2.map emb) R
  name : List.ofFn y.pinned.name = inK (List.ofFn (F.key b))
  sizes : let s := (KeyLists.each F).shape b
    y.pinned.MU = (pinOf b).MU ∧ y.pinned.M = (pinOf b).M ∧ y.pinned.k = (KeyLists.each F).k b ∧
    y.pinned.ln = s.ln ∧ y.levels = s.lc - s.ln
  key : ∀ P : ℕ → E4, (sysOf F b []).tab P =
    ClaimFold.entrySum y.pinned.MU y.pinned.M y.pinned.key fun i => P i
  clear : ∀ W c l, y.whole.1.1[c]? = some l → ∀ k < 16, ∀ x a, y.kind.clearAt k x = some a →
    (y.ran limbs (asg (sysOf F b []) pl W) l.left).clear.getD a 0 = W (F.clear b c k x)
  read : ∀ k < 16, ∀ x, x / 16 ∈ Icc 7 14 ∨ (x / 16 ∈ Icc 20 24 ∧ k < 11) → y.kind.clearAt k x ≠ none

/-- The messages of the message list `ρ` that have at most 207 bytes, in their order. Each kept message carries the proof
of its length bound, and longer messages are dropped. -/
def texts (ρ : MsgList) : List sorts.Txt :=
  ρ.filterMap fun m => if h : m.length ≤ 207 then some ⟨m, h⟩ else none

variable (ys : List (System β)) (d : Doms) (D : Compressed.DB (Oracle.Cell sorts) sorts.Val)

/-- The database `D` holds the registration `call` of the key list `l` with matrices `ps`, which gave the header `com`;
`rows t` lists the rows of the key table of shard `t`. `salt` says that `call` has the salt of the header and that its
tree of shards has height `s.lc - s.ln`. `root` says that the top of this tree, computed in `D`, is words 1 to 7 of
the header. `indices` says that each shard with a key has a commitment in `call`. `derived` says that `rows t` is
derived from the keys and matrices of shard `t`, for every bitmap, all digest words and all messages of at most 207
bytes at the set offsets. `words` covers each admitted start `st` of an inner proof that has the salt of `call` and
carries the commitment of shard `t`: `Hashed` holds in `D` for the words `call.word t x` at the places `x` of that
commitment, and `IsC0` ties `rows t` to the rows read from these words. -/
structure Called (l : Lst) (ps : List Vals) (com : Words Nw) (s : Entries.Shape) (y : System β)
    (call : Call index) (rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : Prop where
  salt : List.ofFn call.salt = inK (saltOf com) ∧ call.depth = s.lc - s.ln
  root : regDig (game ys d) D call call.depth 0 = some fun i : Fin 7 => Fields.word (com.at (1 + i)).val
  indices : ∀ t, 0 < ((roster F l ps).reg s t).nKeys → call.com t ≠ none
  derived : ∀ t bm M clear, (∀ i ∈ bm, (M i).length ≤ 207) →
    Decode.Derived F.eA ((roster F l ps).reg s t) ⟨rows t, bm, M, clear⟩
  words : ∀ t st, y.kind.Admits st → st.salt = call.salt → call.com t = some (input
      (y.kind.pre.map Fields.word ++ cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) →
    (Hashed (game ys d) D (.first st) fun x =>
      if (game ys d).isCom st x then some (call.word t x) else none) ∧
    IsC0 (wordOfCell (foldReader ys)) ((y.kind.head st).on [] (rows t))
      ((InnerGame.reading (innerReader ys d) (foldReader ys)).rows st (fun x => {call.word t x}) 0)

/-- The play that the bundle `z` gives for the registration call `call`, the system `y`, the inner proof `c`, the trapdoor
`ce` and the chains `inner` and `fold`. For each inner proof `j` it takes the named shard, the words of the bitmap,
the messages that `texts` keeps, and the digest `F.dig` of the code of the whole unfiltered message list under the
salt of the header `com`, whose words 1 to 7 give the top of the tree of shards. It uses the circuit's permutation
`limbs.U`, the assignment that the witness `z.W` gives under the placement `pl`, the key table `z.reg F l ps c`, and
the rows of the shard that inner proof `c` names. -/
noncomputable def play (l : Lst) (ps : List Vals) (com : Words Nw) (z : KeyLists.Bundle (KeyLists.each F))
    (c : ℕ) (ce : Decode.Trapdoor) (y : System β) (pl : Placement) (call : Call index)
    (rows : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (leaf fold : Oracle.Chain sorts) : Play β where
  call := call
  y := y
  shard j := (z.nm j).1.t
  bm j := inK (bitWords (z.nm j).1.bm y.kind.bms)
  msgList j := texts (z.nm j).2
  dg j i := Fields.word (F.dig (saltOf com) (code (z.nm j).2) i).val
  root i := Fields.word (com.at (1 + i)).val
  u := limbs.U
  σ := asg (sysOf F z.cls []) pl z.W
  c := c
  inner := leaf
  fold := fold
  reg := z.reg F l ps c
  rows := rows (z.nm c).1.t
  trapdoor := ce

end Aggregate.Iop.Fidelity.Shown
