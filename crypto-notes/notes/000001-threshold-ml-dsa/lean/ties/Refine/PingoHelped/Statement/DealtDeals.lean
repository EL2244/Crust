import Refine.PingoHelped.Statement.DealtProofs
import Refine.PingoHelped.Statement.Plans
/-! # Deals and names on dealt masks

The public side of section 5 and the names of section 9 of specs/glaze-helped-dealt.md, for 25 holders, degree 12 and lists U of 11. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open List (range)
open pingo.engine (Layout)
open dealt

/-! ## Runs and what a member of U reads -/

/-- The count of runs of size a, if c gives the values that a count lists at the size below. -/
def firstOn (c : ℕ → ℕ) (a count : ℕ) : ℕ := let w := Nat.choose 11 (a - 1)
  if a = 1 then count else if 0 < count % w ∧ Nat.choose 11 a ≤ c (count % w) then count / w + 1 else count / w
def cost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a + 1, count => let n := firstOn (cost a) (a + 1) count; n * Nat.choose 11 (a + 1) + cost a (count - n * Nat.choose 11 a)
/-- The size of each run, in order. -/
def runs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | a + 1, count => let n := firstOn (cost a) (a + 1) count; .replicate n (a + 1) ++ runs a (count - n * Nat.choose 11 a)
def listed (a count : ℕ) : ℕ := ((runs a count).map (Nat.choose 11)).sum
def coordinates (k : ℕ) : List ℕ := (range (2 ^ 11)).filter (size · = k)
/-- For member i: the sharing, the place of the listed value and whether it counts with a minus sign. -/
def reads (a count i : ℕ) : List (ℕ × ℕ × Bool) := ((runs a count).mapIdx fun r k =>
  let before := (runs a count).take r
  let (u, v) := ((before.map fun l => Nat.choose 11 (l - 1)).sum, (before.map (Nat.choose 11)).sum)
  (coordinates (k - 1)).zipIdx.filterMap fun J => if J.1.testBit i ∨ count ≤ u + J.2 then none else
    some (u + J.2, v + (coordinates k).idxOf (J.1 ||| 2 ^ i), decide (size (J.1 % 2 ^ i) % 2 = 1))).flatten

structure Deal where (label : Bytes) (dealer a residues small : ℕ)
namespace Deal
variable (D : Deal)
def member (q : ℕ) : Option ℕ := let i := (q + 24 - D.dealer) % 25; if q < 25 ∧ i < 11 then some i else none
def listingLength : ℕ := 10 * listed D.a D.residues + (5 * listed D.a D.small + 7) / 8
def partLength (q : ℕ) : ℕ :=
  (D.member q).elim 0 fun i => 10 * (reads D.a D.residues i).length + (5 * (reads D.a D.small i).length + 7) / 8 + 256
def part (listing : Bytes) (i : ℕ) : Bytes := let small := reads D.a D.small i
  (reads D.a D.residues i).flatMap (fun r => (listing.drop (10 * r.2.1)).take 10) ++ putBits (.replicate small.length 5)
    (small.map fun r => number (listing.drop (10 * listed D.a D.residues)) / 2 ^ (5 * r.2.1) % 32)
def leaf (q : ℕ) (part : Bytes) : Bytes := digest cshake "pingo/dealt-part" [D.label, two q, part]
def node (q : ℕ) (x y : Bytes) : Bytes := digest cshake "pingo/dealt-node" [D.label, le 4 q, x, y]
def top (x : Bytes) : Bytes := digest cshake "pingo/dealt-root" [D.label, x]
/-- The node of height h at position q. -/
def nodeAt (listing : Bytes) : ℕ → ℕ → Bytes
  | 0, q => if q - 16 < 11 then D.leaf ((D.dealer + 1 + (q - 16)) % 25) (D.part listing (q - 16)) else .replicate 64 0
  | h + 1, q => D.node q (nodeAt listing h (2 * q)) (nodeAt listing h (2 * q + 1))
/-- Reads residues and then values of five bits. -/
def values (n m : ℕ) : P (List Fp × List ℕ) := do
  let x ← Dealt.residues n
  pure (x, ← orElse .Malformed (getBits (.replicate m 5) (← take ((5 * m + 7) / 8))))
/-- The root of a listing, and part and path for each place. -/
def parts (listing : Bytes) : P (Bytes × List Bytes) := do
  let _ ← within listing (values (listed D.a D.residues) (listed D.a D.small))
  pure (D.top (D.nodeAt listing 4 1), (range 25).map fun q => (D.member q).elim [] fun i =>
    D.part listing i ++ (range 4).flatMap fun h => D.nodeAt listing h ((16 + i) / 2 ^ h ^^^ 1))
/-- (T1), and the points of place q from its drafts. -/
def points (q : ℕ) (drafts : List Fp × List ℕ) (root part : Bytes) : P (List Fp × List ℕ) := do
  need (drafts.1.length = D.residues ∧ drafts.2.length = D.small) .Refused
  need (part.length = D.partLength q) .Malformed
  let some i := D.member q | pure drafts
  let (cut, prime, small) := (part.length - 256, reads D.a D.residues i, reads D.a D.small i)
  let v ← within (part.take cut) (values prime.length small.length)
  need (D.top ((range 4).foldl (fun h s => let (o, k) := ((part.drop (cut + 64 * s)).take 64, (16 + i) / 2 ^ s)
    if k % 2 = 0 then D.node (k / 2) h o else D.node (k / 2) o h) (D.leaf q (part.take cut))) = root) .Test
  pure ((prime.zip v.1).foldl (fun x r => x.modify r.1.1 fun y => if r.1.2.2 then y + r.2 else y - r.2) drafts.1,
    (small.zip v.2).foldl (fun x r => x.modify r.1.1 (· ^^^ r.2)) drafts.2)
end Deal

/-! ## The group and its names -/

/-- What all know of a key and a pool: row, bits of a cell, T_0, the number a, kid, the hash of the public key and the layout. -/
structure Group where (row : Coin.Row) (cell approvers a : ℕ) (kid tr : Bytes) (blocks size : ℕ)
def leafOf (nm : Bytes) (k : ℕ) (salt : Bytes) (v : List Fp) : Bytes := digest cshake "pingo/dealt-leaf" [nm, two k, salt, v.flatMap putFp]
def blockRoot (nm leaves deal : Bytes) : Bytes := digest cshake "pingo/dealt-block" [nm, leaves, deal]
def sealed (pid : Bytes) (q : ℕ) (s : Bytes) : Bytes := digest cshake "pingo/dealt-toss" [pid, two q, s]
def turnOf (lst dig : Bytes) (coins : List ℕ) (s : Bytes) : Bytes := digest cshake "pingo/dealt-turn" [lst, dig, coins.flatMap two, s]
def linkedOf (tr : Bytes) (m : List Bytes) : Flow := stream cshake "pingo/dealt-linked" (tr :: m)
def viewOf (ct call : Bytes) (m : List Bytes) : Flow := stream cshake "pingo/dealt-view" (ct :: call :: m)
def lockOf (vw : Bytes) (q : ℕ) (x : K × L) : Flow := stream cshake "pingo/dealt-lock" [vw, two q, putK x.1 ++ putL x.2]
namespace Group
variable (G : Group)
def request : Bytes := Refine.Pingo.request (range 25) G.blocks G.size
def twins : ℕ := 13 * G.blocks
def pooled : ℕ := 288 + G.twins
def poolDeal (pid : Bytes) (q : ℕ) : Deal := ⟨pid ++ two q ++ [0] ++ two 0, q, G.a, G.pooled, 0⟩
def linkDeal (pid : Bytes) (q : ℕ) : Deal := ⟨pid ++ two q ++ [1] ++ two 0, q, G.a, sharings G.twins, 0⟩
def blockDeal (pid : Bytes) (b q : ℕ) : Deal := ⟨pid ++ two q ++ [2] ++ two b, q, G.a, if q ≤ 12 then 465 else 462, if q ≤ 12 then 51 else 0⟩
def rootedLength : ℕ := 64 * G.blocks + 64 + 10 * G.pooled + 64
def linkedLength : ℕ := 64 + 20 + 10 * sharings G.twins + 312
def proofLength : ℕ := 32 + 64 * Nat.clog 2 G.size + 64 + 2 + 4980
def cellsLength : ℕ := 192 * G.cell * G.size
def cellWidths : List ℕ := .replicate (1536 * G.size) G.cell
def pad (nm sd : Bytes) (x : ℕ) : ℕ := number (read (stream cshake "pingo/commit" [nm, sd]) 64 G.cellsLength) / 2 ^ (G.cell * x) % 2 ^ G.cell
/-- The sums of cells, once each sd has opened its cm. -/
def opened (pid : Bytes) (b : ℕ) (cms padded : Bytes) (sds : List Bytes) : Except Abort (List ℕ) := do
  let cells ← formed (getBits G.cellWidths padded)
  if ∀ q < sds.length, commitment (input pid [b, q]) sds[q]! = (cms.drop (64 * q)).take 64 then
    pure (cells.mapIdx fun x (c : ℕ) => (((c : ℤ) - ∑ q ∈ Finset.range sds.length, (G.pad (input pid [b, q]) sds[q]! x : ℤ)) % 2 ^ G.cell).toNat)
  else throw .Test
def Passes (coin : ℕ) (o : List ℕ) : Prop := let v : ℤ := (coin + o.sum - 2 ^ 12 * o.length) % 2 ^ 13; G.row.v0 ≤ v ∧ v < G.row.v1
/-- (A2). -/
def Admits (V : ℕ) : Prop := V < 2 ^ 25 ∧ Refine.PingoHelped.size V = G.approvers
def numbers : Numbers := if G.cell = 10 then ⟨280166, 13283006, 47014839⟩ else ⟨260197, 11456978, 46066040⟩
end Group

/-! ## The code holds these values -/

/-- d comes from Deal::new on the numbers of D. -/
def IsDeal (d : deal.Deal) (D : Deal) : Prop := 1 ≤ D.a ∧ D.a ≤ 6 ∧ D.dealer < 25 ∧ 0 < D.residues ∧ D.residues < 2 ^ 24 ∧ D.small ≤ 64 ∧
  ∃ a pid q use b n m, deal.Deal.new 25#usize 12#usize a pid q q use b n m = .ok d ∧
    D = ⟨bytes pid.val ++ two q.val ++ bytes [use] ++ two b.val, q.val, a.val, n.val, m.val⟩
def IsPoints (x : deal.Points) (y : List Fp × List ℕ) : Prop := AreFp x.residues.val y.1 ∧ nats x.small.val = y.2
/-- The group is on a row for dealt masks. -/
structure IsGroup (g : key.Group) (G : Group) : Prop where
  row : IsRow g.d G.row ∧ g.plan.row.base = g.d.row ∧ g.plan.row.cell.val = G.cell ∧ g.plan.row.dealt = true ∧
    ∃ l ∈ dealtLines, l.base = G.row ∧ l.cell = G.cell
  plan : g.plan.approvers.val = G.approvers ∧ g.plan.receivers.val = G.a ∧ 1 ≤ G.a ∧ G.a ≤ 6
  names : bytes g.kid.val = G.kid ∧ bytes g.public.tr.val = G.tr
  approvers : 13 ≤ G.approvers ∧ G.approvers ≤ 25
def IsLayout (ℓ : Layout) (G : Group) : Prop := ℓ.blocks.val = G.blocks ∧ ℓ.attempts.val = G.size ∧ G.blocks < 2 ^ 16 ∧ G.size < 2 ^ 16 ∧
  0 < G.blocks * G.size ∧ G.blocks * G.size ≤ 2 ^ 16

/-! ## Claims -/

/-- Deal::new returns in these ranges, and lengths, parts and points are those above, on any bytes. -/
def Deals : Prop := Words64 → (∀ (a q n m : Usize) pid use b, 1 ≤ a.val → a.val ≤ 6 → q.val < 25 → n.val < 2 ^ 24 → m.val ≤ 64 →
    deal.Deal.new 25#usize 12#usize a pid q q use b n m ⦃ _ => True ⦄) ∧
  ∀ d D, IsDeal d D → deal.Deal.listing_len d ⦃ r => r.val = D.listingLength ∧ r.val < 2 ^ 40 ⦄ ∧
    (∀ q : Usize, q.val < 25 → deal.Deal.part_len d q ⦃ r => r.val = D.partLength q.val ∧ r.val < 2 ^ 40 ⦄) ∧
    (∀ x, Runs (deal.Deal.parts d x) (D.parts (bytes x.val) []).run (Res fun r y => bytes r.1.val = y.1.1 ∧ owned r.2.val = y.1.2)) ∧
    ∀ (r : deal.Drafts) y root x, r.me.val < 25 → r.me.val ≠ D.dealer → IsPoints r.points y →
      Runs (deal.Deal.points d r root x) (D.points r.me.val y (bytes root.val) (bytes x.val) []).run (Res fun a z => IsPoints a z.1)

/-- The names that read no group. -/
def Hashes : Prop := Words64 → ∀ (x y : Digest) (s t : Slice U8) (k : Usize) (m : Slice (alloc.vec.Vec U8)), Short s → Short t →
  (∀ v ∈ m.val, v.length < 2 ^ 56) →
  (∀ salt (v : Slice fp.Fp) w, AreFp v.val w → v.length < 2 ^ 32 → dealt.names.leaf s k salt v ⦃ r => bytes r.val = leafOf (bytes s.val) k.val (bytes salt.val) w ⦄) ∧
  dealt.names.block_root s x y ⦃ r => bytes r.val = blockRoot (bytes s.val) (bytes x.val) (bytes y.val) ⦄ ∧
  dealt.names.sealed x k s ⦃ r => bytes r.val = sealed (bytes x.val) k.val (bytes s.val) ⦄ ∧
  (∀ c : pingo.engine.Coins, c.masked.length < 2 ^ 32 →
    dealt.names.turn x c s ⦃ r => bytes r.val = turnOf (bytes x.val) (bytes c.digest.val) (nats c.masked.val) (bytes s.val) ⦄) ∧
  dealt.names.linked x m ⦃ r z => let f := linkedOf (bytes x.val) (owned m.val); bytes r.val = read f 0 64 ∧ Gives z f 64 ⦄ ∧
  dealt.names.view x s m ⦃ r z => let f := viewOf (bytes x.val) (bytes s.val) (owned m.val); bytes r.val = read f 0 64 ∧ Gives z f 64 ⦄ ∧
  (∀ a b u v, IsK a u → IsL b v → dealt.names.lock x k a b ⦃ r => Gives r (lockOf (bytes x.val) k.val (u, v)) 0 ⦄) ∧
  ∀ (b : Slice U8) (n : Usize), n.val < 2 ^ 32 → Runs (dealt.names.residues b n) (within (bytes b.val) (residues n.val) []).run (Res fun r z => AreFp r.val z.1)

/-- The names, deals and lengths that read the group. -/
def Names : Prop := Words64 → ∀ g ℓ G, IsGroup g G → IsLayout ℓ G →
  dealt.names.request g ℓ ⦃ r => bytes r.val = G.request ⦄ ∧ dealt.names.rooted_len ℓ ⦃ r => r.val = G.rootedLength ⦄ ∧
  dealt.names.linked_len ℓ ⦃ r => r.val = G.linkedLength ⦄ ∧ dealt.names.proof_len ℓ ⦃ r => r.val = G.proofLength ⦄ ∧
  dealt.names.cells_len g ℓ ⦃ r => r.val = G.cellsLength ⦄ ∧ dealt.names.answer_len g ⦃ r => r.val = 62 * 13 + 3680 ⦄ ∧
  relation.Numbers.new g.d ⦃ IsNumbers G.numbers ⦄ ∧
  (∀ pid (b q : Usize), q.val < 25 → dealt.names.pool_deal g pid ℓ q ⦃ (IsDeal · (G.poolDeal (bytes pid.val) q.val)) ⦄ ∧
    dealt.names.link_deal g pid ℓ q ⦃ (IsDeal · (G.linkDeal (bytes pid.val) q.val)) ⦄ ∧
    dealt.names.block_deal g pid b q ⦃ (IsDeal · (G.blockDeal (bytes pid.val) b.val q.val)) ⦄) ∧
  (∀ (nm : Slice U8) sd, Short nm → dealt.names.commit g ℓ nm sd ⦃ cm pad => bytes cm.val = commitment (bytes nm.val) (bytes sd.val) ∧
    nats pad.val = (range (1536 * G.size)).map (G.pad (bytes nm.val) (bytes sd.val)) ⦄) ∧
  (∀ pid b (cms padded : Slice U8) (sds : Slice (Std.Array U8 48#usize)), 64 * sds.length ≤ cms.length → dealt.names.open g ℓ pid b cms padded sds ⦃ r =>
    Res (fun a y => a.val.flatMap (nats ·.val) = y) r (G.opened (bytes pid.val) b.val (bytes cms.val) (bytes padded.val) (sds.val.map (bytes ·.val))) ⦄) ∧
  ∀ (c : U16) (s : Slice U16), s.length < 2 ^ 15 → dealt.names.passes g c s ⦃ r => (r = true ↔ G.Passes c.val (nats s.val)) ⦄

end Refine.PingoHelped.Dealt
