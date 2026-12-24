import Refine.Seed.Statement.Table

/-!
# The plan, sets of parties, the tree and the rows refine their specification

The plan says which row a view reads and where each row's pad and mask lie. A set of parties travels as 16 bytes.
The rows of a table are the leaves of a Merkle tree, whose top enters the root that T parties sign. The claims say
that each of these calls, under the premises that its claim names on inputs and hashes, returns, with no panic and no overflow, the value defined here, that a path from the tree
climbs to its top, and that a path which climbs there from another leaf shows a collision between a pair that it hashed and a pair of the tree.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP varve

/-! ## The plan -/

/-- The place of row u's mask: the masks follow the pads of all rows. -/
def maskAt (pl : setup.Plan) (u : ℕ) : ℕ := padAt pl (rowsOf pl + 1) + 21 * (u - 1)
/-- The values of all pads and masks. -/
def pairsLen (pl : setup.Plan) : ℕ := maskAt pl (rowsOf pl + 1)

/-- The methods of the plan. The test valid takes any plan, and the others but plain take a plan that passes it. The call keyed takes a rank up to count, and
pad_at and mask_at take a row from 1 to the number of rows plus one. -/
def Plans : Prop :=
  (∀ v, setup.Plan.plain v ⦃ p => p.views = v ∧ p.spare.val = 0 ∧ p.first.val = 1 ∧ p.every.val = 1 ∧ p.count.val = 0 ∧ p.timely = false ⦄) ∧
  (∀ pl, setup.Plan.valid pl ⦃ b => b = true ↔ PlanOk pl ⦄) ∧
  ∀ pl, PlanOk pl →
    setup.Plan.rows pl ⦃ r => r.val = rowsOf pl ⦄ ∧
    (∀ view, setup.Plan.row pl view ⦃ r => r.map (·.val) = rowOfView pl view.val ⦄) ∧
    (∀ k : Usize, k.val ≤ pl.count.val → setup.Plan.keyed pl k ⦃ r => r.val = pl.first.val + k.val * pl.every.val ⦄) ∧
    (∀ u, setup.Plan.keyed_below pl u ⦃ r => r.val = keyedBelow pl u.val ⦄) ∧
    (∀ u, setup.Plan.rank pl u ⦃ r => r.map (·.val) = rankOf pl u.val ⦄) ∧
    (∀ u, setup.Plan.pad_len pl u ⦃ r => r.val = padLen pl u.val ⦄) ∧
    (∀ u : Usize, 1 ≤ u.val → u.val ≤ rowsOf pl + 1 → setup.Plan.pad_at pl u ⦃ r => r.val = padAt pl u.val ⦄) ∧
    (∀ u : Usize, 1 ≤ u.val → u.val ≤ rowsOf pl + 1 → setup.Plan.mask_at pl u ⦃ r => r.val = maskAt pl u.val ⦄) ∧
    setup.Plan.pairs_len pl ⦃ r => r.val = pairsLen pl ⦄

/-- What the plan means: a view reads a row of the table or none, and each of the first views reads its own, which no other view reads; the keyed rows
are first, first + every, and so on, all among the first views; and the pads lie side by side from place 0. -/
def Layout : Prop := ∀ pl, PlanOk pl →
  (∀ view u, rowOfView pl view = some u → 1 ≤ u ∧ u ≤ rowsOf pl ∧ (u ≤ pl.views.val → u = view)) ∧
  (∀ view, 1 ≤ view → view ≤ pl.views.val → rowOfView pl view = some view) ∧
  (∀ u k, rankOf pl u = some k ↔ k < pl.count.val ∧ u = pl.first.val + k * pl.every.val) ∧
  (∀ u k, rankOf pl u = some k → 1 ≤ u ∧ u ≤ pl.views.val) ∧
  padAt pl 1 = 0 ∧ (∀ u, 1 ≤ u → padAt pl (u + 1) = padAt pl u + padLen pl u) ∧
  pairsLen pl = 42 * rowsOf pl + 205 * pl.count.val

/-! ## Sets of parties -/

/-- The 16 bytes of a set of parties, with party j at bit j - 1. -/
def setBytes (l : List ℕ) : List ℕ := (List.range 16).map fun i =>
  ((List.range 8).map fun b => if 8 * i + b + 1 ∈ l then 2 ^ b else 0).sum

/-- The first place of a party in a list, the parties of 1 to n outside a list, and sets as bytes. -/
def Sets : Prop :=
  (∀ (l : Slice U16) (x : U16), setup.place l x ⦃ r => r.map (·.val) = l.val.idxOf? x ⦄) ∧
  (∀ (n : Usize) (l : Slice U16), n.val ≤ 128 →
    setup.others n l ⦃ r => Rust.nats r.val = (List.range' 1 n.val).filter (fun j => j ∉ Rust.nats l.val) ⦄) ∧
  (∀ l : Slice U16, (∀ j ∈ l.val, 1 ≤ j.val ∧ j.val ≤ 128) →
    setup.set_bytes l ⦃ r => Rust.nats r.val = setBytes (Rust.nats l.val) ⦄) ∧
  ∀ (b : Slice U8) (a n : Usize), a.val + 16 ≤ b.length →
    setup.set_of b a n ⦃ r => r.map (fun y => Rust.nats y.val) =
      if ∀ j ∈ setOf b.val a.val, j ≤ n.val then some (setOf b.val a.val) else none ⦄

/-- Bytes and sets match one to one: any 16 bytes name a rising list within 1 to 128 whose bytes they are, and such a
list is read back from its bytes. -/
def SetsMatch : Prop :=
  (∀ (b : List U8) (a : ℕ), (setOf b a).Pairwise (· < ·) ∧ (∀ j ∈ setOf b a, 1 ≤ j ∧ j ≤ 128) ∧
    (a + 16 ≤ b.length → setBytes (setOf b a) = ((Rust.nats b).drop a).take 16)) ∧
  ∀ (l : List ℕ) (b : List U8) (a : ℕ), l.Pairwise (· < ·) → (∀ j ∈ l, 1 ≤ j ∧ j ≤ 128) →
    ((Rust.nats b).drop a).take 16 = setBytes l → setOf b a = l

/-! ## The tree

Node 1 is the top, node i has the children 2i and 2i + 1, and leaf k is node w + k, where w is the least power of two
that is at least the number of leaves. The function nd hashes two children. -/

section Tree
variable {α : Type} [Zero α] (nd : α → α → α)

/-- The least power of two that is at least n. -/
def widthOf (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n
/-- The top of the full subtree of height h over the leaves from k 2^h on. Missing leaves are zero. -/
def subtree (leaves : List α) : ℕ → ℕ → α
  | 0, k => leaves.getD k 0
  | h + 1, k => nd (subtree leaves h (2 * k)) (subtree leaves h (2 * k + 1))
/-- Node i of the tree: it lies at depth log i, at place i - 2^(log i) of that depth. Node 0 is unused and zero. -/
def nodeAt (leaves : List α) (i : ℕ) : α :=
  if i = 0 then 0 else subtree nd leaves (Nat.clog 2 leaves.length - Nat.log 2 i) (i - 2 ^ Nat.log 2 i)
/-- All nodes, by number. -/
def nodesOf (leaves : List α) : List α := (List.range (2 * widthOf leaves.length)).map (nodeAt nd leaves)
/-- The siblings of node i and of its ancestors below the top, from below. -/
def siblings (nodes : List α) (i : ℕ) : List α := (List.range (Nat.log 2 i)).map fun k => nodes.getD (i / 2 ^ k ^^^ 1) 0
/-- The two children that node i with value d and its sibling s form, left first. -/
def children (i : ℕ) (d s : α) : α × α := if i % 2 = 0 then (d, s) else (s, d)
/-- The value that node i with value d gives its ancestor, one step up for each sibling. -/
def rise : ℕ → α → List α → α
  | _, d, [] => d
  | i, d, s :: p => rise (i / 2) (nd (children i d s).1 (children i d s).2) p
/-- The top that a path gives for leaf k of n leaves, if the path is as long as the leaf is deep. -/
def climbOf (n k : ℕ) (d : α) (p : List α) : Option α :=
  if p.length = Nat.log 2 (widthOf n + k) then some (rise nd (widthOf n + k) d p) else none
end Tree

/-- A leaf's path climbs to the top, which is node 1. A path that climbs there from another value d hashes, at some
step, a pair that differs from the children of that node in the tree and has the same hash. -/
def Paths : Prop := ∀ (nd : Dig → Dig → Dig) (leaves : List Dig) (k : ℕ), k < widthOf leaves.length →
  let i := widthOf leaves.length + k
  nodeAt nd leaves i = leaves.getD k 0 ∧
  climbOf nd leaves.length k (leaves.getD k 0) (siblings (nodesOf nd leaves) i) = some (nodeAt nd leaves 1) ∧
  ∀ d p, climbOf nd leaves.length k d p = some (nodeAt nd leaves 1) → d ≠ leaves.getD k 0 → ∃ j < p.length,
    let x := children (i / 2 ^ j) (rise nd i d (p.take j)) (p.getD j 0)
    let y := (nodeAt nd leaves (2 * (i / 2 ^ (j + 1))), nodeAt nd leaves (2 * (i / 2 ^ (j + 1)) + 1))
    x ≠ y ∧ nd x.1 x.2 = nd y.1 y.2

/-! ## The hashes that give digests -/

/-- Pure functions for the code's H(node; ·), H(leaf; ·), H(table; ·) and H(capsules; ·). -/
structure Digests where
  node : Dig → Dig → Dig
  leaf : Dig → ℕ → List ℕ → Dig
  root : List ℕ → Dig → Dig
  capsules : List ℕ → Dig

/-- The code's hashes return, with the values of H. -/
def DigestsAre [varve.Ext] (H : Digests) : Prop :=
  (∀ l r, hash.node l r ⦃ d => dig d = H.node (dig l) (dig r) ⦄) ∧
  (∀ run u b, hash.leaf run u b ⦃ d => dig d = H.leaf (dig run) u.val (Rust.nats b.val) ⦄) ∧
  (∀ b top, hash.root b top ⦃ d => dig d = H.root (Rust.nats b.val) (dig top) ⦄) ∧
  ∀ b, hash.capsules b ⦃ d => dig d = H.capsules (Rust.nats b.val) ⦄

/-- The calls on trees of at most 2^30 leaves. A path that arrives may have any length and any digests. -/
def Trees [varve.Ext] : Prop :=
  (∀ n : Usize, n.val ≤ 2 ^ 30 → tree.width n ⦃ w => w.val = widthOf n.val ⦄) ∧
  (∀ (nodes : Slice (Array U8 48#usize)) (k : Usize), nodes.length % 2 = 0 → k.val < nodes.length / 2 →
    tree.path nodes k ⦃ r => r.val.map dig = siblings (nodes.val.map dig) (nodes.length / 2 + k.val) ⦄) ∧
  ∀ H, DigestsAre H →
  (∀ leaves : Slice (Array U8 48#usize), leaves.length ≤ 2 ^ 30 →
    tree.build leaves ⦃ r => r.val.map dig = nodesOf H.node (leaves.val.map dig) ⦄) ∧
  ∀ (n k : Usize) (d : Array U8 48#usize) (p : Slice (Array U8 48#usize)), n.val ≤ 2 ^ 30 → k.val ≤ 2 ^ 30 →
    tree.climb n k d p ⦃ r => r.map dig = climbOf H.node n.val k.val (dig d) (p.val.map dig) ⦄

/-! ## Rows -/

/-- The values of row u that dealers hold: a check value each, and an offset each outside the base. -/
def ownLen (st : setup.Setup) (hd : table.Head) (u : ℕ) : ℕ :=
  21 * hd.dealers.length + padLen st.plan u * (hd.dealers.length - st.t.val)
/-- All values of row u: then an offset and a check value for each missing party and helper. -/
def leafLen (st : setup.Setup) (hd : table.Head) (u : ℕ) : ℕ :=
  ownLen st hd u + (padLen st.plan u + 21) * hd.missing.length * hd.helpers.length
/-- The sizes that the lengths of rows need. A well-formed head of a setup in range has them (RowsMean). -/
def Sized (st : setup.Setup) (hd : table.Head) : Prop := PlanOk st.plan ∧ st.t.val ≤ hd.dealers.length ∧
  hd.dealers.length ≤ 128 ∧ hd.missing.length ≤ 128 ∧ hd.helpers.length ≤ 128
/-- The bytes of a head: the session, the run, the sets of dealers and helpers, the packed coin and the digest of the
capsules. -/
def headBytes (hd : table.Head) : List ℕ :=
  Rust.nats hd.sid.val ++ Rust.nats hd.run.val ++ setBytes (Rust.nats hd.dealers.val) ++
    setBytes (Rust.nats hd.helpers.val) ++ pack12 (Rust.nats hd.coin.val) ++ Rust.nats hd.capsules.val
/-- The values of a row can be packed. -/
def Packable (rw : table.Row) : Prop := Reduced rw.values.val ∧ packedLen rw.values.length ≤ Usize.max
/-- The digest of a row under a run. -/
def leafOf (H : Digests) (run : Dig) (rw : table.Row) : Dig :=
  H.leaf run (rw.u.val % 2 ^ 32) (pack12 (Rust.nats rw.values.val))

/-- The k rows from row u on, each with its values, in the bytes b from place a on, and the place after them. Each row
takes the bytes of len u packed values. None if the bytes end early or a row does not unpack. -/
def rowsFrom (len : ℕ → ℕ) (b : List ℕ) : ℕ → ℕ → ℕ → Option (List (ℕ × List ℕ) × ℕ)
  | 0, _, a => some ([], a)
  | k + 1, u, a =>
    if b.length < a + packedLen (len u) then none else
      (unpack12 ((b.drop a).take (packedLen (len u))) (len u)).bind fun v =>
        (rowsFrom len b k (u + 1) (a + packedLen (len u))).map fun r => ((u, v) :: r.1, r.2)

/-- What rowsFrom accepts: rows u, u + 1, and so on, of the right lengths and with values below 3329, whose packings
in turn are the bytes from a to e. -/
def RowsMean : Prop :=
  (∀ (len : ℕ → ℕ) (b : List ℕ) (k u a : ℕ) (rs : List (ℕ × List ℕ)) (e : ℕ), (∀ x ∈ b, x < 256) → a ≤ b.length →
    (rowsFrom len b k u a = some (rs, e) ↔ rs.map (·.1) = List.range' u k ∧
      (∀ r ∈ rs, r.2.length = len r.1 ∧ ∀ v ∈ r.2, v < 3329) ∧ a ≤ e ∧ e ≤ b.length ∧
      (b.drop a).take (e - a) = rs.flatMap fun r => pack12 r.2)) ∧
  ∀ st hd, SetupOk st → HeadOk st hd → Sized st hd

/-- The calls on rows. The bytes that arrive are any slice that Rust can hold, which has at most half as many bytes as
a word can count. The root of a table hashes the bytes that Head::to_bytes gives. A row keeps the digest d of its head,
which is the root over a node of zeros. -/
def Rows [varve.Ext] : Prop :=
  (∀ st hd u, Sized st hd → table.Head.own_len hd st u ⦃ r => r.val = ownLen st hd u.val ⦄) ∧
  (∀ st hd u, Sized st hd → table.Head.leaf_len hd st u ⦃ r => r.val = leafLen st hd u.val ⦄) ∧
  (∀ st hd u v d, Sized st hd → table.head_id hd = .ok d → table.Row.new st hd u v ⦃ r => r =
    if 1 ≤ u.val ∧ u.val ≤ rowsOf st.plan ∧ v.length = leafLen st hd u.val then some { u := u, values := v, head := d }
    else none ⦄) ∧
  (∀ rw, Packable rw → table.Row.to_bytes rw ⦃ r => Rust.nats r.val = pack12 (Rust.nats rw.values.val) ⦄) ∧
  (∀ st hd (b : Slice U8) (a : Usize) d, Sized st hd → table.head_id hd = .ok d → 2 * b.length ≤ Usize.max → a.val ≤ b.length →
    table.rows_of st hd b a ⦃ r => (∀ x ∈ r, ∀ rw ∈ x.1.val, RowOk st hd rw ∧ rw.head = d) ∧
      r.map (fun x => (x.1.val.map fun rw => (rw.u.val, Rust.nats rw.values.val), x.2.val)) =
        rowsFrom (leafLen st hd) (Rust.nats b.val) (rowsOf st.plan) 1 a.val ⦄) ∧
  ∀ H, DigestsAre H →
    (∀ rw run, Packable rw → table.Row.digest rw run ⦃ d => dig d = leafOf H (dig run) rw ⦄) ∧
    (∀ b, table.capsules_digest b ⦃ d => dig d = H.capsules (Rust.nats b.val) ⦄) ∧
    ∀ hd v, table.Head.to_bytes hd = .ok v → table.head_id hd ⦃ d => dig d = H.root (Rust.nats v.val) 0 ⦄ ∧
      ∀ top, table.table_root hd top ⦃ d => dig d = H.root (Rust.nats v.val) (dig top) ⦄

/-- A whole table: its tree stands over the digests of its rows, its root hashes the head's bytes and node 1, and the
path of row u is that of leaf u - 1, and empty for a row out of range. -/
def Tables [varve.Ext] : Prop := ∀ H, DigestsAre H →
  (∀ hd c (rows : alloc.vec.Vec table.Row), rows.length ≤ 2 ^ 30 → (∀ rw ∈ rows.val, Packable rw) →
    table.Table.new hd c rows ⦃ t => t.head = hd ∧ t.capsules = c ∧ t.rows = rows ∧
      t.tree.val.map dig = nodesOf H.node (rows.val.map (leafOf H (dig hd.run))) ⦄) ∧
  (∀ (t : table.Table) v, 2 ≤ t.tree.length → table.Head.to_bytes t.head = .ok v →
    table.Table.root t ⦃ d => dig d = H.root (Rust.nats v.val) ((t.tree.val.map dig).getD 1 0) ⦄) ∧
  ∀ (t : table.Table) (u : Usize), t.tree.length % 2 = 0 → t.rows.length ≤ t.tree.length / 2 →
    table.Table.path t u ⦃ r => r.val.map dig = if 1 ≤ u.val ∧ u.val ≤ t.rows.length then
      siblings (t.tree.val.map dig) (t.tree.length / 2 + (u.val - 1)) else [] ⦄

end Refine.Seed
