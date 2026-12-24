import Refine.NunatakCores.Statement.Layout
/-! # The parts of a layout that another protocol calls

Slot::new, fresh for blocks and top, on all profiles with chains and slots, for any order of dealers and any origins. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Program Wire)
open Refine.SeedEngine.Batch.Build (word vec)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Slot)

/-- Slot s with no wire. -/
def bare (p : Profile) (s : ℕ) : Slot :=
  let runs (side : ℕ) := vec ((runs p (size p side) s).map fun x => (word x.1, word x.2))
  ⟨.make 2#usize [runs 0, runs 1], .make 2#usize [word (placesIn p 0 s), word (placesIn p 1 s)], none, none,
    .make 2#usize [vec [], vec []], vec [], none, none, vec [], vec []⟩
/-- The order lists enough holders for the dealers of each slot. -/
def Deals (p : Profile) (r : Roles) : Prop := (∀ s, firstDealer p s + dealers p ≤ r.order.val.length) ∧ ∀ j ∈ r.order.val, j.val < p.n.val
/-- The number of an item among those of its kind. -/
def numberOf : Origin → ℕ
  | .New x | .Carried x _ => x.val
/-- The lists of origins are short, and their numbers are small. -/
def Numbered (parts : List (List Origin)) : Prop := parts.length < 2 ^ 12 ∧ ∀ a ∈ parts, 1 ≤ a.length ∧ a.length ≤ 7 ∧ ∀ x ∈ a, numberOf x < 2 ^ 16

namespace Build
/-- Kept vector number i of a side, for all attempts. On the origins of an order it is ofAttempts. -/
def ofParts (parts : List (List Origin)) (l : Slot) (side i : ℕ) : Build Wire := do
  let n := (nats l.counts.val)[side]!
  concat (← (parts.flatMap fun a => if side = 0 then a.take 1 else a.drop 1).mapM fun
    | .New x => do pure (← item ((if side = 0 then l.nonces else l.blocks).elim [] (·.kept.val)) i, x.val * n, n)
    | .Carried x _ => do pure (← item (lists l.carried.val)[side]! i, x.val * n, n))
/-- Steps 6 and 7 of Algorithm 3, as in upper. -/
def top (p : Profile) (parts : List (List Origin)) (known : ℕ) (l : Slot) : Build Slot := do
  let n ← look (Program.count · (← item l.dithers.val 0))
  let j ← times p.middle.val (call (Program.given_public · (word n) (word known)))
  let core ← (List.range (keeps p)).mapM (ofParts parts l 1)
  let carry ← Gate.carry gates ((core.drop 4).take p.middle.val) (core.drop (4 + p.middle.val)) j
  let columns ← (List.range 4).mapM fun e => do
    pure ((← item core e) :: (← (List.range (T p)).mapM fun i => item l.dithers.val (4 * i + e)) ++ if e = 0 then [carry] else [])
  pure { l with j := vec j, w := vec (← Gate.add gates columns) }
end Build

/-- **The parts run their scripts**, wherever a script returns. -/
def RunsParts : Prop := Words64 → ∀ p, Cores p →
  (∀ s : Usize, s.val < p.slots.val → layout.Slot.new p s ⦃ l => l = bare p s.val ⦄) ∧
  (∀ r (count s : Usize) c x c', Deals p r → s.val < p.slots.val → count.val < 2 ^ 16 → Build.fresh p r count.val 1 s.val c = .ok (x, c') →
    layout.fresh c p r count false s ⦃ y d => y = x ∧ d = c' ⦄) ∧
  ∀ («from» : Slice (alloc.vec.Vec Origin)) (l : Slot) (known : Usize) c x c', Numbered (lists «from».val) → (∀ k ∈ l.counts.val, k.val ≤ 1536) →
    l.j.val = [] → Build.top p (lists «from».val) known.val l c = .ok (x, c') → layout.top c p «from» l known ⦃ d y => d = c' ∧ y = x ⦄

end Refine.NunatakCores
