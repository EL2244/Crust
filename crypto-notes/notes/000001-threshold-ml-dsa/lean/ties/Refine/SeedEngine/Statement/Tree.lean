import Refine.SeedEngine.Statement.Arith
import Refine.SeedEngine.Statement.Bytes
/-! # The tree of the link and the powers in its leaves

The tree in steps 6 and 7 of Algorithm 3 in specs/seed-engine.md, on any leaves. The states and parts of the tree are those of SeedEngine, in the order
that puts the new coin of a layer first. Parts are counted from 0 here, so part i enters the hash with the number i + 1. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Finset
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## Coins -/
/-- The stream after part i of dealer p, from the digest h before it. -/
def linkTape (g : Bytes) (p i : ℕ) (h : Bytes) (part : K × K) : Tape :=
  oracle "seed-engine/link" (g ++ le 1 p ++ le 2 (i + 1) ++ h ++ (kBytes part.1 ++ kBytes part.2))
/-- The digest h_i after i listed parts. -/
def linkDigest (g : Bytes) (p : ℕ) (listed : ℕ → K × K) : ℕ → Bytes
  | 0 => g
  | i + 1 => read (linkTape g p i (linkDigest g p listed i) (listed i)) 0 64
/-- The coin after part i. -/
def linkCoin (g : Bytes) (p : ℕ) (listed : ℕ → K × K) (i : ℕ) : K :=
  kOf (read (linkTape g p i (linkDigest g p listed i) (listed i)) 64 32)
/-- c is the chain of dealer p from the digest g after i parts. Only tests switch read off. -/
def Chained (c : link.tree.Coins) (g : Bytes) (p : ℕ) (listed : ℕ → K × K) (i : ℕ) : Prop :=
  bytes c.g.val = g ∧ c.owner.val = p ∧ c.parts.val = i ∧ bytes c.h.val = linkDigest g p listed i ∧ c.read = true

/-- The chain starts at g, and each call takes the next listed part. -/
def Coins : Prop :=
  (∀ g owner listed, link.tree.Coins.new g owner true ⦃ c => Chained c (bytes g.val) owner.val listed 0 ⦄) ∧
  ∀ c g p listed i (part : Slice k.K), Chained c g p listed i → i < Usize.max → 2 ≤ part.val.length →
    listed i = (elK part.val[0]!, elK part.val[1]!) →
    link.tree.Coins.next c part ⦃ z c' => elK z = linkCoin g p listed i ∧ Chained c' g p listed (i + 1) ⦄

/-! ## The tree -/
/-- The new coin of a layer comes first. -/
def first : ℕ → ℕ := fun _ => 0
/-- Part i of a list. -/
def pair (l : List K) (i : ℕ) : K × K := (l.getD (2 * i) 0, l.getD (2 * i + 1) 0)
/-- The number of the part that ends layer k. -/
def ending (k : ℕ) : ℕ := parts k + k

/-- follow returns on all values of the list and all points of them. It gives the rows A B = c, the last claim and the point u. -/
def Follows : Prop := ∀ (root : k.K) (depth : Usize) (listed points : Slice k.K) c g p, let d := depth.val
  d * (d + 1) ≤ listed.val.length → d * (d + 1) ≤ points.val.length → Chained c g p (pair (elsK listed.val)) 0 →
  let part := pair (elsK points.val)
  let t := Stage.afterAt first (elK root) part (linkCoin g p (pair (elsK listed.val)))
  link.tree.follow root depth listed points c ⦃ r c' =>
    elsK r.left.val = (List.range d).map (fun k => (part (ending k)).1) ∧
    elsK r.right.val = (List.range d).map (fun k => (part (ending k)).2) ∧
    elsK r.claims.val = (List.range d).map (fun k => (t (ending k)).c) ∧
    elK r.last = (t (parts d)).c ∧ elsK r.u.val = (t (parts d)).u ∧ Chained c' g p (pair (elsK listed.val)) (parts d) ⦄

/-- The leaves have n words, and pour hands each word once to the sink, in any order: what holds of the sink at the start, and is
kept by each new word with the leaves T, holds at the end for all words. -/
def Pours {L A B : Type} (inst : link.tree.Leaves L A B) (l : L) (a : A) (b : B) (n : ℕ) (T : ℕ → K) : Prop :=
  inst.words l a ⦃ r => r.val = n ⦄ ∧ ∀ (S : Type) (sink : link.tree.Sink S) (I : Finset ℕ → S → Prop) (s : S), I ∅ s →
    (∀ done s (w : Usize) (row : Array k.K 64#usize), w.val < n → w.val ∉ done → (∀ j < 64, elK row.val[j]! = T (64 * w.val + j)) →
      I done s → sink.word s w row ⦃ I (insert w.val done) ⦄) →
    inst.pour sink l a b s ⦃ I (range n) ⦄
/-- The leaves of n words by their bits, with ones after them. -/
def filled (n : ℕ) (T : ℕ → K) (x : List Bool) : K := if indexOf x < 64 * n then T (indexOf x) else 1
/-- The first i parts of an honest dealer with the leaves V. The coins read the parts before them, each plus its mask. -/
def honestList (g : Bytes) (p : ℕ) (V : List Bool → K) (d : ℕ) (masks : List K) : ℕ → List K
  | 0 => []
  | i + 1 =>
    let l := honestList g p V d masks i
    let part := (Stage.afterAt first 0 0 (linkCoin g p (pair l + pair masks)) i).partAt first V d
    l ++ [part.1, part.2]

/-- prove gives the honest list, for the least depth d that holds the leaves, from 7 to 48. -/
def Proves : Prop := Words64 → ∀ (L A B : Type) (inst : link.tree.Leaves L A B) l a b n T (depth : Usize) (masks : Slice k.K) c g p,
  let d := depth.val
  Pours inst l a b n T → 7 ≤ d → d ≤ 48 → 2 ^ (d - 1) < 64 * n → 64 * n ≤ 2 ^ d → d * (d + 1) ≤ masks.val.length → Chained c g p 0 0 →
  link.tree.prove inst l a b depth masks c ⦃ r c' => elsK r.val = honestList g p (filled n T) d (elsK masks.val) (parts d) ∧
    Chained c' g p (pair (elsK r.val) + pair (elsK masks.val)) (parts d) ⦄

/-- Each part of the honest list is the model's part at its stage, under the coins of the whole list and from any first claim. So the
list passes from the product of the leaves. -/
def HonestParts : Prop := ∀ g p V d masks c₀, let l := honestList g p V d masks (parts d)
  let z := linkCoin g p (pair l + pair masks)
  l.length = d * (d + 1) ∧ (∀ i < parts d, pair l i = (Stage.afterAt first c₀ (pair l) z i).partAt first V d) ∧
  AcceptsAt first V d (∏ x : List.Vector Bool d, V x.toList) (pair l) z

/-! ## Powers -/
/-- eq(u, n), where entry i of u stands for bit i of n. -/
def eqAt (u : List K) (n : ℕ) : K := ∏ i ∈ range u.length, (1 + u.getD i 0 + (n.testBit i).toNat)
/-- eq lists the factors of the multilinear extension. -/
def Eqs : Prop := (∀ u T, extendIndex u T = ∑ n ∈ range (2 ^ u.length), eqAt u n * T n) ∧
  (Words64 → ∀ u : Slice k.K, u.val.length ≤ 48 →
    link.powers.eq u ⦃ r => elsK r.val = (List.range (2 ^ u.val.length)).map (eqAt (elsK u.val)) ⦄)

/-- Row 0 has the exponent 1, each step adds the exponents of two earlier rows, and each weight but 0 has a row. -/
structure Reaches (c : link.powers.Chain) (weights : List ℕ) : Prop where
  start : (nats c.exponents.val)[0]! = 1
  count : c.exponents.val.length = c.steps.val.length + 1
  steps : ∀ i (h : i < c.steps.val.length), c.steps.val[i].1.val ≤ i ∧ c.steps.val[i].2.val ≤ i ∧
    (nats c.exponents.val)[i + 1]! = (nats c.exponents.val)[c.steps.val[i].1.val]! + (nats c.exponents.val)[c.steps.val[i].2.val]!
  length : c.rows.val.length = weights.length
  rows : ∀ i < weights.length, match c.rows.val[i]! with
    | none => weights[i]! = 0
    | some r => weights[i]! ≠ 0 ∧ r.val < c.exponents.val.length ∧ (nats c.exponents.val)[r.val]! = weights[i]!
/-- Lane a of row i. -/
def cell (rows : List (Array k.K 64#usize)) (i a : ℕ) : K := elK (rows[i]!).val[a]!
/-- After run, the row with the exponent w holds the base to the power w, plus one. -/
def Ladders : Prop := Words64 → (∀ w : Slice U32, link.powers.Chain.new w ⦃ c => Reaches c (nats w.val) ⦄) ∧
  ∀ c weights, Reaches c weights →
    link.powers.Chain.room c ⦃ r => r.val.length = c.exponents.val.length ∧ ∀ i < r.val.length, ∀ a < 64, cell r.val i a = 0 ⦄ ∧
    ∀ rows : Slice (Array k.K 64#usize), rows.val.length = c.exponents.val.length →
      link.powers.Chain.run c rows ⦃ r => r.val.length = rows.val.length ∧
        ∀ i < r.val.length, ∀ a < 64, cell r.val i a = cell rows.val 0 a ^ (nats c.exponents.val)[i]! + 1 ⦄

/-- The tables hold, for each base and each window of the bits, the powers by all values of this window. -/
structure Tabled (s : link.powers.Tables) (bases : List K) (bits : ℕ) : Prop where
  shape : (bits, s.windows.val, s.width.val) ∈ [(23, 2, 12), (23, 3, 8), (10, 1, 10), (10, 2, 5)]
  length : s.entries.val.length = bases.length * s.windows.val * 2 ^ s.width.val
  holds : ∀ t < bases.length, ∀ w < s.windows.val, ∀ v < 2 ^ s.width.val, v * 2 ^ (w * s.width.val) < 2 ^ bits →
    elK s.entries.val[(t * s.windows.val + w) * 2 ^ s.width.val + v]! = bases[t]! ^ (v * 2 ^ (w * s.width.val))
/-- apply multiplies each lane by base t to its exponent, which is 0 past the last one. At t = 0 it starts the product. -/
def Tables : Prop := Words64 →
  (∀ (bases : Slice k.K) (bits numbers : Usize), bases.val.length ≤ 2 ^ 30 → bits.val = 23 ∨ bits.val = 10 →
    link.powers.Tables.new bases bits numbers ⦃ s => Tabled s (elsK bases.val) bits.val ⦄) ∧
  ∀ s bases bits (t : Usize) (e : Slice U32) (out : Slice (Array k.K 64#usize)), Tabled s bases bits → t.val < bases.length →
    (∀ x ∈ e.val, x.val < 2 ^ bits) → 64 * (out.val.length - 1) ≤ e.val.length →
    link.powers.Tables.apply s t e out ⦃ r => r.val.length = out.val.length ∧ ∀ i < r.val.length, ∀ a < 64,
      cell r.val i a = (if t.val = 0 then 1 else cell out.val i a) * bases[t.val]! ^ (nats e.val).getD (64 * i + a) 0 ⦄

end Refine.SeedEngine
