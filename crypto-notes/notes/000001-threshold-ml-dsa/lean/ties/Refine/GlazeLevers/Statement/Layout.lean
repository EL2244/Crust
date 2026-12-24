import Rust.GlazeLeversLayout.Funs
import Refine.GlazeLasting.Statement.Program
import Refine.GlazeLevers.Statement.Class
/-! # Slots and products of a pool (section 3 of specs/glaze-lasting-levers.md)

Fits also asks one attempt or more in a block. The facts on slots hold for any list of masks, and the calls take the list of the program. -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open Glaze (Words64)

/-- The products by round, and their counts. Round 1 of the lasting key falls, since its products come from crosses. -/
def Coin.rounds (n d : ℕ) (tree : Bool) (far : ℕ) : List (List GlazeLasting.Coin.Times) := (GlazeLasting.Coin.rounds n d tree far).tail
def Coin.asked (n d : ℕ) (tree : Bool) : List ℕ := (Coin.rounds n d tree 0).map List.length
structure Layout where
  (per blocks groups chain index : ℕ) (tree : Bool) (cls : class.Class)
  asked : List ℕ
namespace Layout
variable (L : Layout)
def masks : ℕ := L.asked.sum
def rounds : ℕ := L.asked.length
def coins : ℕ := L.per * L.blocks
def sources : ℕ := L.chain + L.index
def squares : ℕ := L.sources + L.masks
/-- Values count coin by coin (sources, masks, u), then block by block (mu), then by group and lane (spare slots, u'). -/
def value (k i : ℕ) : ℕ := k * (L.squares + 1) + i
def values : ℕ := (L.coins + 5 * L.groups) * (L.squares + 1) + 4 * L.blocks
/-- The place i of the chain ends a pair. -/
def Ends (i : ℕ) : Prop := let j := if i < (L.chain + 1) / 2 then i else i - (L.chain + 1) / 2; j = 1 ∨ (L.tree ∧ j % 2 = 1)
/-- The units of a coin, each by first source and size: the high bits, the low bits and the pairs. -/
def units : List (ℕ × ℕ) := (L.chain + 3, L.index - 3) :: (L.chain, 3) :: ((List.range' 1 (L.chain - 1)).filter L.Ends).map fun i => (i - 1, 2)
def pairs : ℕ := L.units.length - 2
def fours : ℕ := (2 * L.coins + (L.coins * L.pairs + 1) / 2 + 255) / 256
def samples : ℕ := max ((L.values + 255) / 256) (4 * L.fours)
/-- All units of the pool, counted from x = 0: the high bits by coin, the low bits by coin, and then the pairs. The coin and its unit. -/
def owner (x : ℕ) : ℕ × ℕ := if x < 2 * L.coins then (x % L.coins, x / L.coins) else ((x - 2 * L.coins) / L.pairs, 2 + (x - 2 * L.coins) % L.pairs)
/-- The position, and the first sample in its four. -/
def seat (x : ℕ) : ℕ × ℕ := if x < 2 * L.coins then (x, 0) else (2 * L.coins + (x - 2 * L.coins) / 2, 2 * ((x - 2 * L.coins) % 2))
def size (x : ℕ) : ℕ := L.units[(L.owner x).2]!.2
/-- The sample that holds source a of unit x. -/
def sample (x a : ℕ) : ℕ := 4 * ((L.seat x).1 / 256) + (L.seat x).2 + a
/-- The sources of units, each with its slot. -/
def placed : List (ℕ × ℕ) := (List.range (L.coins * L.units.length)).flatMap fun x => (List.range (L.size x)).map fun a =>
  (L.value (L.owner x).1 (L.units[(L.owner x).2]!.1 + a), 256 * L.sample x a + (L.seat x).1 % 256)
def empty : List ℕ := (List.range (256 * L.samples)).filter (· ∉ L.placed.map (·.2))
/-- All u by coin, and then all mu by block. -/
def late : List ℕ := (List.range L.coins).map (L.value · L.squares) ++ (List.range (4 * L.blocks)).map (L.value L.coins)
def rest : List ℕ := (List.range L.values).filter fun v => v ∉ L.placed.map (·.1) ∧ v ∉ L.late
def tail : List ℕ := L.empty.drop (L.empty.length - L.late.length)
/-- The late values take the last empty slots, and all others the first ones. -/
def slot (v : ℕ) : ℕ := ((L.placed ++ L.late.zip L.tail ++ L.rest.zip L.empty).lookup v).getD 0
def last : ℕ := L.tail[0]! / 256
/-- A unit has two sources on these samples. -/
def Crossed (y : ℕ × ℕ) : Prop := ∃ x < L.coins * L.units.length, ∃ a b, a < b ∧ b < L.size x ∧ y = (L.sample x a, L.sample x b)
/-- The pairs of samples of one four, rising. -/
def within (x : ℕ) : ℕ × ℕ := (x / 4, x / 16 * 4 + x % 4)
def products : List (ℕ × ℕ) := (List.range L.samples).map (fun j => (j, j)) ++ ((List.range (16 * L.fours)).map within).filter L.Crossed
def source (k i : ℕ) : ℕ := L.slot (L.value k i)
def mu (b j : ℕ) : ℕ := L.source L.coins (4 * b + j)
/-- Spare slot i of a lane. The slot u' has the number i = n_q. -/
def spare (group lane i : ℕ) : ℕ := L.source (L.coins + 5 * group + lane) (4 * L.blocks + i)
/-- The sources s < t lie in one unit. -/
def Joined (s t : ℕ) : Prop := ∃ u ∈ L.units, u.1 ≤ s ∧ s < t ∧ t < u.1 + u.2
/-- A cross lies in the product of its two samples, at its slot number. -/
def cross (k s t : ℕ) : ℕ := 256 * L.products.idxOf (L.source k s / 256, L.source k t / 256) + L.source k s % 256
def openings (r : ℕ) : ℕ := L.per * if r < L.rounds then L.asked[r]! else 1
def Fits : Prop := 1 ≤ L.per ∧ 1 ≤ L.blocks ∧ 1 ≤ L.groups ∧ L.groups ≤ 64 ∧ 4 ≤ L.chain ∧ L.chain ≤ 23 ∧ (L.index = 6 ∨ L.index = 7) ∧
  256 * L.samples ≤ cap L.cls ∧ L.masks / 2 ≤ L.sources
/-- The masks of each round are those of the program. -/
def Real : Prop := L.asked = Coin.asked L.chain L.index L.tree
/-- The layout for a comb of so many points, if it keeps the caps. -/
def of (per blocks groups chain comb : ℕ) (tree : Bool) (cls : class.Class) : Option Layout :=
  let L : Layout := ⟨per, blocks, groups, chain, comb.log2, tree, cls, Coin.asked chain comb.log2 tree⟩
  if (comb = 128 ∨ comb = 64) ∧ L.Fits then some L else none
/-- **Each value has a slot of its own, and no product stands twice.** Late values lie on the last samples. Two sources of a unit have one slot number, and their
samples have a product. -/
def Apart : Prop := ∀ L : Layout, L.Fits → (∀ v < L.values, L.slot v < 256 * L.samples ∧ ∀ w < L.values, L.slot v = L.slot w → v = w) ∧
  (∀ v ∈ L.late, L.last ≤ L.slot v / 256) ∧ L.products.Nodup ∧ (∀ y ∈ L.products, y.1 ≤ y.2 ∧ y.2 < L.samples) ∧
  ∀ k < L.coins, ∀ s t, L.Joined s t → L.source k s % 256 = L.source k t % 256 ∧ (L.source k s / 256, L.source k t / 256) ∈ L.products
end Layout

def twos (x : List (Std.Array Usize 2#usize)) : List (ℕ × ℕ) := x.map fun y => (y.val[0]!.val, y.val[1]!.val)
structure LayoutIs (l : layout.Layout) (L : Layout) : Prop where
  shape : L = ⟨l.per_block.val, l.blocks.val, l.groups.val, l.chain.val, l.index.val, l.tree, l.class, nats l.asked.val⟩
  counts : l.masks.val = L.masks ∧ l.samples.val = L.samples ∧ l.last.val = L.last
  slots : nats l.slots.val = (List.range L.values).map L.slot
  crosses : nats l.crosses.val = (List.range (16 * L.fours)).map fun x =>
    if L.Crossed (Layout.within x) then L.products.idxOf (Layout.within x) else Usize.max
  fits : L.Fits ∧ L.rounds ≤ 16 ∧ ∀ x ∈ L.asked, x ≤ 64
  real : L.Real

section
variable [glaze_lasting_levers.Ext]
class Layout.Laws : Prop where
  new : ∀ per blocks groups chain comb tree cls, layout.Layout.new per blocks groups chain comb tree cls ⦃ r =>
    Option.Rel LayoutIs r (Layout.of per.val blocks.val groups.val chain.val comb.val tree cls) ⦄
  counts : ∀ {l L}, LayoutIs l L → l.coins ⦃ r => r.val = L.coins ⦄ ∧ l.sources ⦃ r => r.val = L.sources ⦄ ∧ layout.Layout.impl.masks l ⦃ r => r.val = L.masks ⦄ ∧
    l.squares ⦃ r => r.val = L.squares ⦄ ∧ l.sevens ⦃ r => r.val = L.masks / 2 ⦄ ∧ l.rounds ⦃ r => r.val = L.rounds ⦄ ∧ l.units ⦃ r => twos r.val = L.units ⦄ ∧
    layout.Layout.Insts.CoreCloneClone.clone l = .ok l
  source : ∀ {l L}, LayoutIs l L → ∀ k i : Usize, L.value k.val i.val < L.values → l.source k i ⦃ r => r.val = L.source k.val i.val ⦄
  mask : ∀ {l L}, LayoutIs l L → ∀ k m : Usize, k.val < L.coins → m.val < L.masks → l.mask k m ⦃ r => r.val = L.source k.val (L.sources + m.val) ⦄
  plain : ∀ {l L}, LayoutIs l L → ∀ k : Usize, k.val < L.coins → l.plain k ⦃ r => r.val = L.source k.val L.squares ⦄
  mu : ∀ {l L}, LayoutIs l L → ∀ b j : Usize, b.val < L.blocks → j.val < 4 → l.mu b j ⦃ r => r.val = L.mu b.val j.val ⦄
  spare : ∀ {l L}, LayoutIs l L → ∀ g lane : Usize, g.val < L.groups → lane.val < 5 →
    (∀ i : Usize, i.val ≤ L.squares → l.spare g lane i ⦃ r => r.val = L.spare g.val lane.val i.val ⦄) ∧ l.spare_plain g lane ⦃ r => r.val = L.spare g.val lane.val L.squares ⦄
  cross : ∀ {l L}, LayoutIs l L → ∀ k s t : Usize, k.val < L.coins → L.Joined s.val t.val → l.cross k s t ⦃ r => r.val = L.cross k.val s.val t.val ⦄
  plan : ∀ {l L}, LayoutIs l L → l.plan ⦃ r =>
    r.class = L.cls ∧ r.samples.val = L.samples ∧ twos r.products.val = L.products ∧ r.last.val = L.last ∧ r.groups.val = L.groups ⦄
  openings : ∀ {l L}, LayoutIs l L → ∀ r : Usize, l.openings r ⦃ x => x.val = L.openings r.val ⦄
end
def Layout.Claim : Prop := ∀ [glaze_lasting_levers.Ext], Words64 → ∀ [Class.Laws], Layout.Laws

end Refine.GlazeLevers
