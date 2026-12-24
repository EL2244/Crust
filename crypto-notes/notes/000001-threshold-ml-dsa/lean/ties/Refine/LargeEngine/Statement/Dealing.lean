import Refine.LargeEngine.Statement.Wedge
/-! # Deal

The words of a pool at a party and at the coordinator, by code. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)

/-- x with zeros in the planes of holder j. -/
def Grid.without (ρ : Ring) (x : Grid) (j : ℕ) : Grid := ⟨x.planes, x.count, fun k i => if k / coords ρ = j then 0 else x.val k i⟩

namespace Pool
variable (p : Pool) (me : ℕ)
/-- The values that the points of the others give to the cover of a gate. -/
def covered (cover : Grid) : Grid := (reader p.t p.ρ (allWeights p.t p.ρ)).times (cover.without p.ρ me)
/-- The zero cover over bits of a lifted bit, on the parities of its values. -/
def zeroCover (values : Grid) (s : Taps) : Option (Vector × Bits × Taps) := do
  let bits : Pool := { p with ρ := .Bit }
  let x ← bits.read me s
  let y := bits.list me x.1 x.2.1 (.Zero false) (some (parity p.ρ values))
  pure (some (.Bit, y.1), y.2.2, x.2.2)
/-- On pair keys. -/
def onPairs (code : Code) (s : Taps) : Option (List Vector × Bits × Taps) := do
  let x ← p.read me s
  match code with
  | .Gate _ =>
    let c ← p.read me x.2.2
    let sent : Grid := ⟨x.1.planes, x.1.count, fun k => if k / coords p.ρ = me then c.1.val k else x.1.val k⟩
    let y := p.list me sent x.2.1 .Gate (some (p.covered me c.1))
    pure ([some (p.ρ, y.1), some (p.ρ, p.mix (if p.Deals me then p.add c.2.1 me y.2.1 else c.2.1))], y.2.2, c.2.2)
  | .Lift _ =>
    let y := p.list me x.1 x.2.1 (.Wire .Lanes) none
    let z ← p.zeroCover me y.2.1 x.2.2
    pure ([some (p.ρ, y.1), z.1], y.2.2 ++ z.2.1, z.2.2)
  | code =>
    let y := p.list me x.1 x.2.1 (kindOf code) none
    pure ([some (p.ρ, y.1)], y.2.2, x.2.2)
/-- On keys of three. -/
def onGroups (code : Code) (s : Taps) : Option (List Vector × Bits × Taps) := do
  let x ← p.wedge (kindOf code) me (p.empty (coords p.ρ)) s.trio
  let (s, wire) : Taps × Vector := ({ s with trio := x.2.2.2 }, some (p.ρ, p.mix x.1))
  let aim (cover : Option (Grid × Grid)) : Grid × Bits :=
    (x.2.1.map fun slots => aimed p.t p.ρ (kindOf code) me slots cover).getD (.zero (p.t.slots.val * lanes p.ρ) p.words, [])
  match code with
  | .Gate _ =>
    let c ← p.read me s
    let y := aim (some (p.covered me c.1, c.1.rows (me * coords p.ρ) (coords p.ρ)))
    pure ([wire, some (p.ρ, p.mix (if p.Deals me then p.add c.2.1 me y.1 else c.2.1))], x.2.2.1 ++ y.2, c.2.2)
  | .Lift _ =>
    let z ← p.zeroCover me (aim none).1 s
    pure ([wire, z.1], x.2.2.1 ++ (aim none).2 ++ z.2.1, z.2.2)
  | _ => pure ([wire], x.2.2.1 ++ (aim none).2, s)
end Pool
/-- **A party deals the words of a pool.** It gives its drafts of each part, its lists and the streams. -/
def deal (t : Terms) (me : ℕ) (code : Code) (count first : ℕ) (s : Taps) : Option (List Vector × Bits × Taps) :=
  let p : Pool := ⟨t, ringOf code, count, first⟩
  if s.trio ≠ [] ∧ p.ρ ≠ .Huge ∧ Serves t (kindOf code) p.words then p.onGroups me code s else p.onPairs me code s

/-- The coordinator's work on one part of a pool. -/
structure Merging where
  p : Pool
  κ : Kind
  groups : Bool

namespace Merging
variable (M : Merging)
/-- Of a cover it keeps the values, or the slots if it is whole. -/
def read : Option Mat := match M.κ with
  | .Zero true => some (expand M.p.ρ (allWeights M.p.t M.p.ρ) M.p.t.n.val)
  | .Zero false => some (reader M.p.t M.p.ρ (allWeights M.p.t M.p.ρ))
  | _ => none
def OnGroups : Prop := M.groups ∧ M.p.ρ ≠ .Huge ∧ Serves M.p.t M.κ M.p.words
def columns : ℕ := (M.read.map (·.rows)).getD ((M.p.t.n.val + if M.OnGroups then slotsOf M.p.t M.κ else 0) * coords M.p.ρ)
/-- **It reads the list of holder j** into the pile g. -/
def take (g : Grid) (j : ℕ) (l : Bits) : Except Abort (Grid × Bits) :=
  let (p, ρ) := (M.p, M.p.ρ)
  if ¬ p.Deals j then pure (g, l)
  else if M.OnGroups then (fun x => (p.add g j x.1, x.2)) <$> takeWedge p.t ρ M.κ j p.words l
  else
    let F : Frame := ⟨p.t, M.κ, (j + 1) % p.t.n.val⟩
    let cols := (F.listed ρ).map (F.plane ρ)
    (fun x => (p.add g j (match M.read with
      | some m => Mat.times ⟨m.rows, cols.length, fun r k => m.val r (cols.getD k 0)⟩ x.1
      | none => scatter M.columns cols x.1), x.2)) <$> takeGrid ρ (bitsOf ρ) cols.length p.words l
/-- The mix. On groups the corrections of the slots move to the holders from f on. -/
def finish (g : Grid) : Grid :=
  let (t, ρ, all) := (M.p.t, M.p.ρ, M.p.mix g)
  let F : Frame := ⟨t, .Aimed (if slotsOf t M.κ = 1 then .OneWhole else .Whole), 0⟩
  let n := t.n.val * coords ρ
  if M.OnGroups then (all.rows 0 n).addRows (t.f.val * coords ρ) 0 ((F.onColumns ρ (F.given ρ)).times (all.rows n (all.planes - n))) else all
end Merging

structure IsMerge {Self : Type} {ty : UScalarTy} (m : supply.Merge Self (UScalar ty)) (M : Merging) (g : Grid) : Prop where
  kind : m.kind = M.κ ∧ (m.wedge = true ↔ M.OnGroups)
  read : match m.read, M.read with
    | some a, some b => IsMat M.p.ρ a b
    | none, none => True
    | _, _ => False
  dealt : IsDealt m.dealt M.p M.columns g

/-! ## Claims -/
/-- **Deal at a party.** The keys of three are all there or missing. -/
def Dealing : Prop := Words64 → ∀ t (me count first : Usize) code st s out l without y, Sound t → Pool.Ok ⟨t, ringOf code, count.val, first.val⟩ →
  CodeOk t.slots.val code → me.val < t.n.val → IsStreams st s → s.Fit t → (s.trio = [] ∨ s.trio.length = (groupsOf t.n.val me.val).length) →
  Wrote out l → l.length < 2 ^ 59 → deal t me.val code count.val first.val s = some y →
  supply.deal t me st (code, count, first) out without ⦃ r st' out' => AreData r.val y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄
/-- **Deal at the coordinator** returns on all texts. -/
def Merged : Prop := EachHeld fun H ρ => ∀ t κ (count first : Usize) groups, let M : Merging := ⟨⟨t, ρ, count.val, first.val⟩, κ, groups⟩
  M.p.Ok → Sound t → InUse t ρ κ → supply.Merge.new H t κ (count, first) groups ⦃ r => IsMerge r M (M.p.empty M.columns) ⦄ ∧
  ∀ m g, IsMerge m M g → (∀ a, supply.Merge.end H m t a ⦃ r => IsData r (some (ρ, M.finish g)) ⦄) ∧
    ∀ (j : Usize) src l, j.val < t.n.val → Reads src l → supply.Merge.take H m t j src ⦃ r m' src' => Took r src' (M.take g j.val l) (IsMerge m' M) ⦄

end Refine.LargeEngine
