import Refine.Seed.Statement.Tree

/-!
# Heads, rows and tables read from bytes

A table travels as bytes: its head, the capsules of the listed helpers, and the packed leaves. A verifier reads a head,
one leaf and its path against a signed root. The claims say that the head's bytes are as written here, that each
reading returns, with no panic on any bytes that arrive, exactly what the bytes say, and that a head's bytes read back
to the head, so that a root binds the head's run, dealers, helpers, coin and capsules. They also say how a voter is
made and how fields are padded to one size.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP varve

/-! ## Heads -/

/-- A head as values: run, dealers, missing parties, helpers, coin and the digest of the capsules. -/
abbrev HeadView := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
def headView (hd : table.Head) : HeadView :=
  (Rust.nats hd.run.val, Rust.nats hd.dealers.val, Rust.nats hd.missing.val, Rust.nats hd.helpers.val,
    Rust.nats hd.coin.val, Rust.nats hd.capsules.val)

/-- The head that 545 bytes give under a setup: none unless they name its session, the sets lie within 1 to n, at least
T parties deal, 2f + 1 helpers are listed if a party is missing and none otherwise, and the coin unpacks. -/
def headOf (st : setup.Setup) (b : List U8) : Option HeadView :=
  let n := st.n.val
  let dealers := setOf b 96
  let helpers := setOf b 112
  let missing := (List.range' 1 n).filter (· ∉ dealers)
  if b.length = 545 ∧ Rust.nats (b.take 48) = Rust.nats st.sid.val ∧ (∀ x ∈ dealers, x ≤ n) ∧
      (∀ x ∈ helpers, x ≤ n) ∧ st.t.val ≤ dealers.length ∧
      helpers.length = (if missing = [] then 0 else 2 * st.f.val + 1) then
    (unpack12 (Rust.nats ((b.drop 128).take 369)) 246).map fun coin =>
      (Rust.nats ((b.drop 48).take 48), dealers, missing, helpers, coin, Rust.nats ((b.drop 497).take 48))
  else none

/-- Heads: the bytes that a head gives, the head that bytes give, and the round trip. -/
def Heads : Prop :=
  (∀ hd : table.Head, (∀ j ∈ hd.dealers.val, 1 ≤ j.val ∧ j.val ≤ 128) → (∀ j ∈ hd.helpers.val, 1 ≤ j.val ∧ j.val ≤ 128) →
    (∀ x ∈ hd.coin.val, x.val < 4096) → hd.coin.length ≤ 2 ^ 20 →
    table.Head.to_bytes hd ⦃ v => Rust.nats v.val = headBytes hd ⦄) ∧
  (∀ (st : setup.Setup) (b : Slice U8), SetupOk st →
    table.Head.from_bytes st b ⦃ r => r.map headView = headOf st b.val ∧
      ∀ hd ∈ r, hd.sid = st.sid ∧ HeadOk st hd ⦄) ∧
  ∀ (st : setup.Setup) (hd : table.Head) (b : List U8), SetupOk st → HeadOk st hd → hd.sid = st.sid →
    Rust.nats b = headBytes hd → headOf st b = some (headView hd)

/-! ## A row from its path, and a whole table -/

/-- The row u that a leaf and its path give against a signed root, as values: none unless u is a row, the head names the
session, the leaf unpacks to the row's length, and the path climbs from the leaf's digest to a top whose root with the
head's bytes is the signed root. -/
def rowOf (H : Digests) (st : setup.Setup) (root : Dig) (hd : table.Head) (u : ℕ) (leaf : List U8) (path : List Dig) :
    Option (List ℕ) :=
  if 1 ≤ u ∧ u ≤ rowsOf st.plan ∧ hd.sid = st.sid then
    (unpack12 (Rust.nats leaf) (leafLen st hd u)).bind fun vs =>
      (climbOf H.node (rowsOf st.plan) (u - 1) (H.leaf (dig hd.run) (u % 2 ^ 32) (pack12 vs)) path).bind fun top =>
        if H.root (headBytes hd) top = root then some vs else none
  else none

/-- A whole table from bytes, as its head, its capsules' bytes and its rows' values: none unless the head reads, the
capsules are whole and have the head's digest, the rows unpack one after the other to the end of the bytes, and the
root of their tree is the signed root. -/
def tableOf (H : Digests) (st : setup.Setup) (root : Dig) (b : List U8) : Option (HeadView × List ℕ × List (List ℕ)) :=
  (headOf st (b.take 545)).bind fun h =>
    let e := 545 + 1568 * h.2.2.1.length * h.2.2.2.1.length
    if b.length ≥ e ∧ H.capsules (Rust.nats ((b.drop 545).take (e - 545))) = fun i => Rust.byte ((b.drop 497).getD i.val 0#u8) then
      (rowsFrom (fun u => 21 * h.2.1.length + padLen st.plan u * (h.2.1.length - st.t.val) +
          (padLen st.plan u + 21) * h.2.2.1.length * h.2.2.2.1.length) (Rust.nats b) (rowsOf st.plan) 1 e).bind fun rs =>
        if rs.2 = b.length ∧
          H.root (Rust.nats (b.take 545)) ((nodesOf H.node (rs.1.map fun r =>
            H.leaf (fun i => Rust.byte ((b.drop 48).getD i.val 0#u8)) (r.1 % 2 ^ 32) (pack12 r.2))).getD 1 0) = root
        then some (h, Rust.nats ((b.drop 545).take (e - 545)), rs.1.map (·.2)) else none
    else none

/-- Rows and tables read from bytes, on any bytes, for a setup in range, so with at most 2^20 + 960 rows. Each row keeps the digest of the head under which it was read. -/
def Reading [varve.Ext] : Prop := ∀ H, DigestsAre H →
  (∀ (st : setup.Setup) (root : Array U8 48#usize) (hd : table.Head) (u : Usize) (leaf : Slice U8)
      (path : Slice (Array U8 48#usize)), SetupOk st → HeadOk st hd →
    table.Row.from_path st root hd u leaf path ⦃ r => r.map (fun rw => (rw.u.val, Rust.nats rw.values.val)) =
      (rowOf H st (dig root) hd u.val leaf.val (path.val.map dig)).map (u.val, ·) ∧ ∀ rw ∈ r, OfHead st hd rw ⦄) ∧
  ∀ (st : setup.Setup) (root : Array U8 48#usize) (b : Slice U8), SetupOk st → 2 * b.length ≤ Usize.max →
    table.Table.from_bytes st root b ⦃ r => r.map (fun t => (headView t.head, Rust.nats t.capsules.val,
      t.rows.val.map fun rw => Rust.nats rw.values.val)) = tableOf H st (dig root) b.val ∧
      ∀ t ∈ r, (t.head.sid = st.sid ∧ ∀ rw ∈ t.rows.val, dig rw.head = H.root (headBytes t.head) 0) ∧ t.rows.val.map (·.u.val) = List.range' 1 (rowsOf st.plan) ∧
        t.tree.val.map dig = nodesOf H.node (t.rows.val.map (leafOf H (dig t.head.run))) ⦄

/-! ## Voters, and fields of one size -/

/-- Pure functions for the voter's decapsulation: the seed of a party's lasting KEM key, its expanded key, and Decaps, which may refuse. -/
structure Kems where
  kemSeed : List ℕ → List ℕ
  expanded : List ℕ → List ℕ
  decaps : List ℕ → List ℕ → Option Key

def KemsAre [varve.Ext] (K : Kems) : Prop :=
  (∀ s, hash.kem_seed s ⦃ k => Rust.nats k.val = K.kemSeed (Rust.nats s.val) ⦄) ∧
  (∀ s, ext.kem_expanded s ⦃ k => Rust.nats k.val.val = K.expanded (Rust.nats s.val) ⦄) ∧
  ∀ d c, ext.decapsulate d c ⦃ r => r.map (fun y => key y.val) = K.decaps (Rust.nats d.val) (Rust.nats c.val) ⦄

/-- Voter::new: a voter exactly if the capsules are whole and have the head's digest, with the party's own secret, and
for a missing party the keys that its decapsulation key opens from the capsules of the listed helpers in turn (zero
where Decaps refuses). It keeps the head's session and run. Fields padded to one size, and unpadded. -/
def Voting [varve.Ext] : Prop := ∀ (H : Digests) (K : Kems), DigestsAre H → KemsAre K →
  (∀ (me : setup.Identity) (j : U16) (hd : table.Head) (c : Slice U8),
    hd.missing.length ≤ 128 → hd.helpers.length ≤ 128 →
    table.Voter.new me j hd c ⦃ r => r.map (fun v => (v.j, key v.secret.val, v.keys.val.map fun z => key z.val)) =
      (if c.length = 1568 * hd.missing.length * hd.helpers.length ∧ H.capsules (Rust.nats c.val) = dig hd.capsules then
        some (j, key me.own, match hd.missing.val.idxOf? j with
          | some a => (List.range hd.helpers.length).map fun h =>
              (K.decaps (K.expanded (K.kemSeed (Rust.nats me.secret.val)))
                (Rust.nats ((c.val.drop (1568 * (a * hd.helpers.length + h))).take 1568))).getD 0
          | none => [])
      else none) ∧ ∀ v ∈ r, v.sid = hd.sid ∧ v.run = hd.run ⦄) ∧
  (∀ (st : setup.Setup) (b : Slice U8), SetupOk st → b.length ≤ 2 ^ 20 →
    table.padded st b ⦃ r => Rust.nats r.val = Rust.nats b.val ++ List.replicate (16 + 32 * (st.f.val + 1) - b.length) 0 ⦄) ∧
  ∀ (st : setup.Setup) (hd : table.Head) (j : U16) (b : Slice U8), SetupOk st → b.length ≤ 2 ^ 20 →
    table.unpadded st hd j b ⦃ r => r.map (fun y => Rust.nats y.val) =
      let l := if j ∈ hd.dealers.val then 32 else 16 + 32 * (st.f.val + 1)
      if l ≤ b.length ∧ Rust.nats b.val = Rust.nats (b.val.take l) ++ List.replicate (16 + 32 * (st.f.val + 1) - l) 0
      then some (Rust.nats (b.val.take l)) else none ⦄

/-- The place among a table's rows of the row that a view reads. -/
def RowPlaces : Prop := ∀ (t : table.Table) (st : setup.Setup) (view : U64), PlanOk st.plan →
  table.Table.place_of t st view ⦃ r => r.map (·.val) =
    (rowOfView st.plan view.val).bind fun u => if u ≤ t.rows.length then some (u - 1) else none ⦄

end Refine.Seed
