import Refine.GlazeLevers.Statement.Layout
/-! # The chain of a session from Multiply on (section 5 of specs/glaze-lasting-levers.md)

The tests on the word and on R lie in pool and coordinator (Statement/Pool and Hub). So a word opens a block here even if none waits, and a chain may wait
for ever. Only the count of the values of a round is bound. -/
noncomputable section
namespace Refine.GlazeLevers
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical
open Common (Bytes)
open Glaze (Words64 cshake digest)

/-- For each opened block its step: 0 for the squares, 1 + r for round r of its program, and ready = R + 2 at the end. -/
structure Chain where
  steps : List ℕ
  (blocks ready round : ℕ)
namespace Chain
def fold (before x : Bytes) : Bytes := digest cshake "glaze-levers/fold" [before, x]
/-- At Multiply blocks 0 and 1 open, or all blocks without one block ahead. -/
def start (L : Layout) (ahead : Bool) : Chain := ⟨.replicate (if ahead then min 2 L.blocks else L.blocks) 0, L.blocks, L.rounds + 2, 0⟩
variable (c : Chain)
def squared : List ℕ := (List.range c.steps.length).filter (c.steps[·]! = 0)
def running : List (ℕ × ℕ) := ((List.range c.steps.length).filter fun b => 0 < c.steps[b]! ∧ c.steps[b]! < c.ready).map fun b => (b, c.steps[b]! - 1)
/-- The squares of blocks that open, the openings of blocks in their programs, and the spare sums in the round after Multiply. -/
def values (L : Layout) : ℕ := c.squared.length * (L.per * L.sources) + (c.running.map (L.openings ·.2)).sum + if c.round = 1 then 5 * L.groups else 0
def Waits : Prop := c.steps.length < c.blocks
def Empty : Prop := ∀ s ∈ c.steps, 0 < s ∧ c.ready ≤ s
/-- After a reply each block in its steps moves on, and the word opens the next block. -/
def advance (word : Bool) : Chain :=
  { c with steps := c.steps.map (fun s => if s < c.ready then s + 1 else s) ++ if word then [0] else [], round := c.round + 1 }
/-- **An opened block is ready after R + 2 rounds**, whatever words come, and each word opens one more block. -/
def Ends : Prop := ∀ (c : Chain) (words : List Bool), let d := words.foldl advance c
  d.steps.length = c.steps.length + words.count true ∧ ∀ b < c.steps.length, c.steps[b]! ≤ c.ready → d.steps[b]! = min (c.steps[b]! + words.length) c.ready
end Chain

def ChainIs (x : chain.Chain) (c : Chain) : Prop := c = ⟨nats x.steps.val, x.blocks.val, x.end.val, x.round.val⟩
section
variable [glaze_lasting_levers.Ext]
class Chain.Laws : Prop where
  fold : ∀ before (x : Slice U8), x.length < 2 ^ 61 → chain.fold before x ⦃ r => bytes r.val = Chain.fold (bytes before.val) (bytes x.val) ⦄
  new : ∀ {l L}, LayoutIs l L → ∀ ahead, chain.Chain.new l ahead ⦃ r => ChainIs r (.start L ahead) ⦄
  tests : ∀ {x c}, ChainIs x c → x.first ⦃ r => r ↔ c.round = 0 ⦄ ∧ x.spare ⦃ r => r ↔ c.round = 1 ⦄ ∧ x.waits ⦃ r => r ↔ c.Waits ⦄ ∧
    x.empty ⦃ r => r ↔ c.Empty ⦄ ∧ x.over ⦃ r => r ↔ c.Empty ∧ ¬ c.Waits ⦄
  lists : ∀ {x c}, ChainIs x c → x.squared ⦃ r => nats r.val = c.squared ⦄ ∧ x.running ⦃ r => twos r.val = c.running ⦄
  values : ∀ {x c l L}, ChainIs x c → LayoutIs l L → c.steps.length ≤ 2 ^ 20 → x.values l ⦃ r => r.val = c.values L ⦄
  advance : ∀ {x c}, ChainIs x c → c.steps.length < 2 ^ 20 → c.round < 2 ^ 32 → ∀ word, x.advance word ⦃ r => ChainIs r (c.advance word) ⦄
end
def Chain.Claim : Prop := ∀ [glaze_lasting_levers.Ext], Words64 → ∀ [Layout.Laws], Chain.Laws

end Refine.GlazeLevers
