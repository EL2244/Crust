import Refine.SeedEngine.Statement.Levels
/-! # Checks that fold on slots

Section 1 of specs/moulin-on-coverings.md, as far as check.rs computes it: one claim for slot 0 and for each slot that has lines, weights drawn slot by
slot, one coin for all claims, and kept values for the first claim alone. The sums over the slots belong to the run. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
variable (P : Plan) (f : Folds) (x : Mem)

/-- The check of one slot has its lines, its mask, its place of Open and its two blinds. -/
def ofSlot (a : Alone) : Folds :=
  { f with
    small := a.small, whole := a.whole, last := some (a.mask, a.opens), tested := 1#usize, blinds := a.blinds,
    further := .from [a.common] (by have := Usize.cMax_bound; scalar_tac), by_slot := .new _, alone := true }
/-- A slot with no group of products keeps no two parts apart. -/
def held (a : Alone) : Folds := { ofSlot f a with split := f.split && decide (0 < groups checkK P (ofSlot f a)) }
/-- The slot is that of the place of Open. -/
def slotAt (a : Alone) : ℕ := (step P a.opens.val).slot.val
def nothing {R : Type} [Zero R] : Parts R := ⟨[], [], [], [], 0⟩

/-! ## The steps -/
/-- Steps 1 and 2 of Algorithm 4 on the lines of one slot. -/
def first {R : Type} [CommRing R] (C : Checks R) (a : Alone) (t : Tape) (i : ℕ) : Option (Side R × ℕ) :=
  (C.draw t ((order (ofSlot f a)).map (takes C P)).sum i).map fun w => (⟨claimIn C P (ofSlot f a) x w.1 (slotAt P a), [nothing]⟩, w.2)
def one (a : Alone) (t : Tape) (i : ℕ) : Option (Claimed × ℕ) := match f.ring with
  | .K => (first P f x checkK a t i).map fun c => (.k c.1, c.2)
  | .L n => let count := Wide.Side.weights P (ofSlot f a)
    some (.two ⟨n.val, Wide.claimIn P (ofSlot f a) (seenOf P x n.val) (Wide.drawL n.val t count i) (slotAt P a), [nothing]⟩, i + 32 * n.val * count)
  | _ => (first P f x checkF a t i).map fun c => (.f c.1, c.2)
/-- The claims of these slots, one after another on the stream. -/
def batch (t : Tape) : List Alone → ℕ → Option (List Claimed × ℕ)
  | [], i => some ([], i)
  | a :: l, i => (one P f x a t i).bind fun c => (batch t l c.2).map fun r => (c.1 :: r.1, r.2)
/-- The kept values of level l for claim number k. Only the first claim takes them, and the others take zeros. -/
def keptFor {R : Type} [Zero R] (k : ℕ) (kept : List R) : List R := if k = 0 then kept else kept.map fun _ => 0
/-- A claim after level l at the coin z. -/
def after {R : Type} [CommRing R] (C : Checks R) (a : Alone) (l : ℕ) (kept : List R) (z : R) (σ : Side R) : Side R :=
  let apart := (held P f a).split && l == 0
  ⟨fun now => (σ.main (if apart then now else x.points)).next C (blocks f l) apart kept z, σ.others⟩
/-- Step 4: one coin, and all claims after level l unless the coin is a node. -/
def fold (l : ℕ) (t : Tape) (i : ℕ) (all : List Claimed) : Option (Option (List Claimed) × ℕ) :=
  let kept := keptAt P x (nats f.levels.val)[l]!
  let each (g : ℕ → Alone → Claimed → Claimed) := (f.by_slot.val.zip all).mapIdx fun k c => g k c.1 c.2
  match f.ring with
  | .K => (checkK.draw t 1 i).map fun d => let z := d.1.getD 0 0
    (if Meets nodeK z then none else some (each fun k a c => match c with
      | .k σ => .k (after P f x checkK a l (keptFor k kept.ks) z σ) | c => c), d.2)
  | .L n => let z := (Wide.drawL n.val t 1 i).getD 0 0
    some (if Meets (nodeL n.val) z then none else some (each fun k _ c => match c with
      | .two ⟨m, σ⟩ => .two ⟨m, σ.fold (seenOf P x m) (blocks f l) (keptFor k (kept.ls m)) ((Wide.drawL m t 1 i).getD 0 0)⟩ | c => c), i + 32 * n.val)
  | _ => (checkF.draw t 1 i).map fun d => let z := d.1.getD 0 0
    (if Meets nodeF z then none else some (each fun k a c => match c with
      | .f σ => .f (after P f x checkF a l (keptFor k kept.fs) z σ) | c => c), d.2)
/-- X - x and x Y - Z, slot by slot. -/
def tested (all : List Claimed) : Vec :=
  let each := (f.by_slot.val.zip all).map fun c => Check.tested P (ofSlot f c.1) x c.2
  match f.ring with
  | .K => .k (each.flatMap (·.ks))
  | .L n => .two n.val (each.flatMap (·.ls n.val))
  | _ => .f (each.flatMap (·.fs))

/-! ## Rules on the plan -/
/-- All lines of the claim lie in its slot and have no parts. The mask and the reply of Open are one element. -/
structure Placed (a : Alone) : Prop where
  lines : ∀ i ∈ order (ofSlot f a), i < P.lines.val.length ∧ (line P i).slot.map (·.val) = some (slotAt P a) ∧ (line P i).parts.val = []
  size : ((order (ofSlot f a)).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + starLanes P i + joined P i).sum < cap ∧
    a.small.val.length < cap ∧ a.whole.val.length < cap
  last : IsWire P a.mask.val f.ring 1 ∧ a.opens.val < P.steps.val.length ∧ ∃ u ∈ (step P a.opens.val).public, IsShown P u.val f.ring 1
/-- In K and F the lines keep the rules of a check. -/
def OverField {R : Type} [CommRing R] (C : Checks R) (a : Alone) : Prop :=
  (∀ i ∈ nats a.small.val, (line P i).ring = C.small) ∧ (∀ i ∈ nats a.whole.val, (line P i).ring = C.whole) ∧
  (∀ i ∈ order (ofSlot f a), LineOk C P i) ∧ (0 < groups C P (ofSlot f a) → blocks f 0 = 8)
/-- Over 2^n they are lines modulo a power of two, as in Wide.LineOk. -/
def OverTwo (n : ℕ) (a : Alone) : Prop := a.whole.val = [] ∧ (0 < Wide.groups P (ofSlot f a) → blocks f 0 = 8) ∧ ∀ i ∈ nats a.small.val,
  let L := line P i
  (∃ k, L.ring = .Z k ∧ 1 ≤ k.val ∧ k.val ≤ n) ∧ 0 < L.count.val ∧ (∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val) ∧
  (∀ w ∈ L.wire, IsWire P w.val L.ring L.count.val) ∧ (∀ u ∈ L.public, IsShown P u.val L.ring L.count.val) ∧
  ∀ s ∈ L.form.star, ∃ G p, (0 < p ∧ 256 * (p * G) < cap) ∧ L.count.val = 256 * G ∧ IsWire P s.1.val L.ring (256 * (p * G)) ∧
    IsWire P s.2.val L.ring (256 * p)
/-- The rules on a ring that folds on slots. Statement/Spreads shows them of the plans that finish gives after the calls of Build, on_covering and in_parts. -/
structure SpreadOk : Prop where
  plan : Valid P.terms ∧ ∀ w < P.nodes.val.length, (node P w).count.val < cap
  slots : f.by_slot.val ≠ [] ∧ f.by_slot.val.length < 32
  counts : f.blocks.val ≠ [] ∧ (∀ b ∈ nats f.blocks.val, 2 ≤ b ∧ b ≤ 8) ∧
    (f.split = true → f.ring = .K ∧ 2 ≤ f.blocks.val.length ∧ blocks f 1 = 8)
  levels : f.levels.val.length = f.blocks.val.length ∧ ∀ l < f.blocks.val.length, (nats f.levels.val)[l]! < P.steps.val.length ∧
    ∃ o ∈ (step P (nats f.levels.val)[l]!).out, IsWire P o.val f.ring (2 * blocks f l - 2)
  each : ∀ a ∈ f.by_slot.val, Placed P f a ∧ match f.ring with
    | .K => OverField P f checkK a
    | .F => OverField P f checkF a
    | .L n => 1 ≤ n.val ∧ n.val ≤ 41 ∧ OverTwo P f n.val a
    | _ => False

/-! ## How the code holds the claims -/
def asClaim : check.One → check.Claim
  | .K c => .K c
  | .F c => .F c
  | .Narrow c => .Narrow c
  | .Wide c => .Wide c
/-- c holds one claim for each entry of by_slot, after l levels. -/
def Holds (l : ℕ) (c : check.Claim) (all : List Claimed) : Prop := ∃ v, c = .BySlot v ∧ v.val.length = f.by_slot.val.length ∧
  all.length = f.by_slot.val.length ∧ ∀ (k : ℕ) a o σ, f.by_slot.val[k]? = some a → v.val[k]? = some o → all[k]? = some σ →
    Claims P (held P f a) l (asClaim o) σ

/-- **The calls on claims by slot.** A draw in F returns if the stream holds enough good strings. At a coin that is a node all claims stay as
they were. A claim that is not by slot gives no vector for a slot. -/
def Spread : Prop := Words64 →
  (∀ f (k : Usize) a, f.by_slot.val[k.val]? = some a → spread.Folds.of_slot f k = .ok (ofSlot f a)) ∧
  (∀ c k P f s l, (∀ v, c ≠ .BySlot v) → check.Claim.values_in c k P f s l = .ok .None ∧ check.Claim.left_in c k = .ok .None) ∧
  ∀ P f, SpreadOk P f → ∀ s x, Stands P s x →
  (∀ st t i without all j, (∀ a ∈ f.by_slot.val, RowsThere P (ofSlot f a) x) → Gives st t i → batch P f x t f.by_slot.val i = some (all, j) →
    check.Claim.batch P f s st without ⦃ c st' => Holds P f 0 c all ∧ Gives st' t j ⦄) ∧
  (∀ (l : Usize) c all, l.val < f.blocks.val.length → Holds P f l.val c all → (∀ a ∈ f.by_slot.val, GroupsThere P (held P f a) x l.val) →
    check.Claim.values c P f s l = .ok (.None, c) ∧
    (∀ (k : Usize) σ, all[k.val]? = some σ → check.Claim.values_in c k P f s l ⦃ d =>
      IsVec (deg P) 1 f.ring (2 * blocks f l.val - 2) d (values P f x l.val σ) ⦄) ∧
    ∀ st t i r j, KeptThere P f x l.val → Gives st t i → fold P f x l.val t i all = some (r, j) →
      check.Claim.fold c P f s l st ⦃ b c' st' => Gives st' t j ∧ match r with
        | some all' => b = true ∧ Holds P f (l.val + 1) c' all'
        | none => b = false ∧ c' = c ⦄) ∧
  ∀ c all, Holds P f f.blocks.val.length c all → check.Claim.left c = .ok .None ∧
    (∀ (k : Usize) σ, all[k.val]? = some σ → check.Claim.left_in c k ⦃ d => IsVec (deg P) 1 f.ring 1 d (left P x σ) ⦄) ∧
    ((∀ a ∈ f.by_slot.val, OpenThere P (ofSlot f a) x) →
      check.Claim.tested c P f s ⦃ d => IsVec (deg P) 1 f.ring (2 * f.by_slot.val.length) d (tested P f x all) ⦄)
/-- **The first claim of a slot weighs the rows of its lines.** -/
def Weighs : Prop := ∀ P f, SpreadOk P f → ∀ a ∈ f.by_slot.val, ∀ s x, Stands P s x → RowsThere P (ofSlot f a) x → match f.ring with
  | .K => WeighsIn checkK P (ofSlot f a) x
  | .L n => WeighsL P (ofSlot f a) (seenOf P x n.val)
  | _ => WeighsIn checkF P (ofSlot f a) x
/-- The rules can be met, in K and over 2^17, on plans written by hand with two slots and a product in slot 1. -/
def Met : Prop := ∀ ring, ring = .K ∨ ring = .L 17#usize → ∃ P f, SpreadOk P f ∧ f.ring = ring ∧ f.by_slot.val.map (slotAt P) = [0, 1] ∧
  ∃ a ∈ f.by_slot.val, ∃ i ∈ nats a.small.val, slotAt P a = 1 ∧ (line P i).form.products.val ≠ []

end Refine.SeedEngine.Batch.Check.Slots
