import Aggregate.Trees.Statement.Fold
open Aggregate.Iop.Fidelity.OneMessage Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables Aggregate.Iop.InnerGame Aggregate.Iop.OneMessageInner

/-!
# The game at depth 0, on a record of calls of the inner hash

Here the root of a key list comes from the hash that the circuits evaluate. A win at depth 0 gives a bad record among the
calls of registration and of the wrap: a collision, a false fold, an accepted inner proof with no good table or a false
count, or an input that hashes to zero, which is the digest of an empty shard. Where the inner hash is ideal these events
are rare. The circuits evaluate a fixed hash, so the bounds are evidence for the assumption on this game, and no theorem
joins them to the bound on forgers.
On the built hash two free inputs give a collision, even with no call of the permutation. So the events have content
only on the calls of a node, which are rooted at the salt (`ZeroRooted`). A challenger does not decide that no table or witness exists.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Tree.Rec Aggregate.Descent
open Aggregate.Iop.Fidelity.Shown (sorts input index)
open Aggregate.Iop.Fidelity.Built (asked cell chainOf indexDig rowsOf)
open Aggregate.Iop.Fidelity.PinsTie (Row doms)
open Aggregate.Iop.KeyLists (Vals Salt half wd)
open Aggregate.Iop.Fields (K E4)
open Common (Bytes)

/-- The class of the inner proofs of a size, and that class with the key of this form. -/
def rowOf (c : Size) : Row := if c.ln = 8 then ⟨Pins.c8, pins8, tabs8⟩ else ⟨Pins.c10, pins10, tabs10⟩
@[inherit_doc rowOf] def kindOf (c : Size) : Shown.Kind := OneMessagePinned.kind { rowOf c with c := c.inner }

section
variable (absent : Bytes) (ks : List Bytes) (ps : List Vals) (σ : Salt)
/-- Shard `u` of the keys with their pairs, where `absent` fills the places past the list, and its tree of rows. -/
def shardAt (u : ℕ) : Decode.Shard := let H := 2 ^ (sizeOf ks.length).ln
  ⟨min H (ks.length - u * H), fun i => ks.getD (u * H + i) [], absent, fun i => KeyLists.half (ps.getD (u * H + i) 0) 0,
    fun i => KeyLists.half (ps.getD (u * H + i) 0) 4096⟩
@[inherit_doc shardAt] def treeAt (u : ℕ) : Built.Tree :=
  ⟨rowOf (sizeOf ks.length), rowsOf Built.expand (shardAt absent ks ps u), Built.saltOf σ⟩
/-- Registration: a descriptor for each shard with a key, and a binary tree over the digests of the descriptors. -/
def registration : Events.Call Shown.index where
  salt := Built.saltOf σ
  depth := (sizeOf ks.length).height
  com u := let n := (shardAt absent ks ps u).nKeys
    if 0 < n then some (input ((treeAt absent ks ps σ u).descriptor limbs n)) else none
  word u := (treeAt absent ks ps σ u).word limbs
/-- Its calls of the inner hash. -/
def regCalls : List (Oracle.Cell sorts) := let r := registration absent ks ps σ
  ((List.range (2 ^ r.depth)).flatMap fun u => (r.com u).elim [] fun w =>
    cell r.salt 0 0x1d w.1 :: (treeAt absent ks ps σ u).cells limbs) ++
  (List.range r.depth).flatMap fun h => (List.range (2 ^ (r.depth - 1 - h))).map fun j =>
    cell r.salt 0 0x1e (indexDig limbs r h (2 * j) ++ indexDig limbs r h (2 * j + 1))
end
/-- The instance whose root comes from the inner hash. -/
def Fixed.hashed (F : Fixed) (absent : Bytes) : Fixed :=
  { F with root ks ps σ i := let r := registration absent ks ps σ; KeyLists.wd (Ran.num ((indexDig limbs r r.depth 0).getD i 0)) }

/-- The calls of a wrap beside its fold: the inner transcript, the descriptor, the path and the opened rows. -/
def wrapCalls {tables} : (parts tables).Node → List (Oracle.Cell sorts)
  | .wrap x _ y => let s : sorts.Salt := fun i => saltIn x.pub i; let k := kindOf x.pub.1
    (chainOf limbs s k.cls.tag y.run.last).prefixes.map Chain.last ++
      cell s 0 0x1d (k.pre.map Fields.word ++ y.com) :: y.path.map (cell s 0 0x1e) ++ y.run.opened.flatMap fun o =>
        cell s 1 (k.cls.doms o.tree).1 o.row :: o.kids.map (cell s 1 (k.cls.doms o.tree).2)
  | _ => []

/-- The reading of inner proofs on one message, where a success of the extractor also needs a true count. -/
def counting (L : OneMessageInner.Reader sorts (List (List K)) (Fin 224 → K)) :=
  let R := OneMessageInner.reading L
  let counted st := ∀ h ∈ L.head st, (OneMessageInner.wide h [] 0).Counted
  { R with found st a b l := R.found st a b l ∧ counted st, holds st a l := R.holds st a l ∧ counted st }
/-- The game of inner proofs of a size. A run misses if it is accepted with true claims on the rows of some key table, while no good
table exists or its count is false. -/
def innerGame (c : Size) : Game sorts :=
  let ys : List (OneMessage.System Pinned.Rest) := [⟨⟨0, 20, 19, 19, c.ln, 1, [], ∅⟩, kindOf c, 0,
    All.verifyRing ops Q.limb ⟨c.inner, 0, 1, 0, stack⟩ 0,
    fun X σ _ o => Top.runOf X embAlg σ (c.inner.top false stack) (Pinned.opened σ) o.rest⟩]
  OneMessageWalk.game (counting (innerReader ys doms)) nums.κ (Shown.base doms)
/-- Some recorded input hashes to zero. -/
def HitsZero (D : Compressed.DB (Oracle.Cell sorts) sorts.Val) : Prop := ∃ s l w u, D (.hash s l w) = some u ∧ (Shown.base doms).dig u = 0

/-- **A win at depth 0 is a bad record,** if the lists pass their tests and the keys of the middle systems differ. -/
def ZeroShown : Prop := ∀ (F : Fixed) absent J f b, f.Tested → Apart F.names → ∀ h o n k,
  Win (shape f) 0 ⟨run (F.hashed absent) J f b h o, n, k⟩ →
  let D := asked limbs (nodeFold f.entries n ++ (regCalls absent (keys o.list) (pairs h.table o.list) o.salt ++ wrapCalls n))
  (foldGame F.names f.entries).Miss D ∨ (innerGame (sizeOf o.list.length)).Miss D ∨ HitsZero D

/-- **These calls are rooted** at the list's salt, in the sense of the module form. No theorem joins the events among them to
the bounds below. -/
def ZeroRooted : Prop := ∀ (F : Fixed) absent J f b, Apart F.names → ∀ h o n k,
  Win (shape f) 0 ⟨run (F.hashed absent) J f b h o, n, k⟩ → Aggregate.Built.Rooted (Built.saltOf o.salt)
    (nodeFold f.entries n ++ (regCalls absent (keys o.list) (pairs h.table o.list) o.salt ++ wrapCalls n))

/-- **The other two events under an ideal hash.** Each event has its own bound here, and `IdealDepthZero` joins the three. The count `n` includes
the calls of registration and of the challenger. -/
def IdealZero : Prop := ∀ (Mem : Type) [Fintype Mem] [Fintype (Oracle.Cell sorts)] [Fintype sorts.Val] k
    (A : Prog (Oracle.Cell sorts) sorts.Val Mem k) ψ (q d n : ℕ), A.Caps q d n → mass ψ = 1 →
  ∀ bad ∈ HitsZero :: sizes.map fun c => (innerGame c).Miss,
    (q = 0 → A.prob ψ bad ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449) ∧
      ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ bad ≤ yBound nums q d n (n / 2 ^ 218) a e ^ 2

/-- **Printed wins are rare.** A node holds 443 of the 448 bits of its salt, as seven words. With salts on request, a player
that names `q` lists by classical requests wins under a salt whose words lie in a fixed set `Y` with chance at most
`q |Y| / 2^443`. This is a union bound on fresh salts, in which the hash plays no part. No claim ties advice to the size of
`Y`, and no form at `shown` is stated. -/
def Printed : Prop := ∀ (F₀ : Fixed) J f b (Y : Finset (Fin 7 → ℕ)) (q j : ℕ), let F := { F₀ with salting := onRequest }
  ∀ Z : (scheme F J f b).Player (Play f), (∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) →
  pr (law (run F J f b) Z) (fun o => Win (shape f) j o ∧ (fun i : Fin 7 => o.node.head.1.2.getD (14 + i) 0) ∈ Y) ≤
    q * (Y.card / 2 ^ 443)

end Aggregate.Tree
