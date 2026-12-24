import Refine.Serac.Statement.Programs
import Rust.Serac.Funs.Kits
/-! # A pool of kits

Algorithm 3 of specs/serac.md, with the sources of the first kind. -/
noncomputable section
namespace Refine.Serac.Kits
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open seed_engine (Abort keys.Terms keys.Keys name.Salt name.Request run.Run)
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch.Build (word vec)
open Refine.NunatakCores (Build Build.call Build.act Build.times Build.source Build.given Build.open deg Serves)
open serac.kits (Slot Layout)
open Turn

/-! ## The program -/
/-- The calls for the kits of one slot, among the preparers A. The difference opens from the panel U. -/
def slot (k A U lanes : ℕ) : Build Slot := do
  let mask ← Build.call (Program.source_down · (word lanes))
  let fair ← Build.times 557 (Build.source .All .Bit lanes)
  let lifted ← (List.range 41).mapM fun i => do
    let x ← square A (41 - i) lanes
    pure (x, ← Build.call (Program.low · x.1))
  let covered ← Build.given (.Z 41#usize) lanes 1 0
  let e ← Build.open ⟨vec [], some covered, none⟩ U
  let bits ← Build.times 41 (Build.call (Program.given_public · (word lanes) 2#usize))
  let products ← Draw.cells sums bits (lifted.map (·.2)) (← Draw.coin sums k fair)
  products.tail.forM fun w => Build.act (Program.output · w)
  pure ⟨mask, vec (lifted.map (·.1)), (covered, e, vec bits), vec products⟩
/-- In the first kind the blinds, the screens of all kits and the factors, each in ℙ and over K. -/
def first (p : profile.Profile) (count : ℕ) : Build (List (Wire × Wire)) :=
  (if p.kind = .First then [1, count, count * T p] else []).mapM fun n => do
    pure (← Build.source .All .P (6 * n), ← Build.source .All .K n)
def program (p : profile.Profile) (t : keys.Terms) (S A : U32) (count : Usize) : Result (Answer (Layout × Plan)) :=
  if Takes p t S.val A.val count.val 1024 then planned p t S A do
    let all ← bySlot p count.val (slot p.scale.val A.val (if slots p = 1 then narrow p S.val A.val else A.val))
    pure ⟨(S, A), count, vec all, vec (← first p count.val)⟩
  else .ok (.Err .Order)

/-! ## The turns -/
section
variable (m h : ℕ) (l : Slot)
/-- ϱ less the sum of 2^i times the lifted bits. -/
def cover : Turn Unit := do
  let ϱ ← ring m h (← point l.mask.2)
  let x ← l.lifted.val.zipIdx.foldlM (init := ϱ) fun x y => do pure (plusTimes x (-2 ^ y.2) (← lifted m h ϱ.length y.1 none))
  giveRing m h l.covered.1 41#usize x
/-- The bits of e. -/
def digits : Turn Unit := do
  let e ← numbers (← told l.covered.2.1)
  l.covered.2.2.val.zipIdx.forM fun u => reveal u.1 (e.map (·.testBit u.2))
end
/-- The turn of a preparer, slot by slot. -/
def turn (p : profile.Profile) (L : Layout) : Turn Unit := do
  let (r, h) := (← done, held (← plan) 41)
  L.slots.val.forM fun l => if r = 1 then cover (deg p.cores) h l else if r = 2 then digits l else pure ()

/-! ## Pass -/
/-- The sets, the slot, the point of r̂, the points of the empty product and the 63 others, the screens and the factors. -/
structure Kit where
  (signers preparers slot : ℕ)
  mask : Fp
  products : List K
  screens : Twin
  factors : List (Twin)
/-- The values of a pair of vectors of the first kind. -/
def pairs (count : ℕ) (x : Wire × Wire) : Turn (List (Twin)) := do
  let (a, b) := (← primes (← point x.1), ← overK (← point x.2))
  need (a.length = 6 * count ∧ b.length = count)
  pure ((List.range count).map fun i => (sixFrom ((a.drop (6 * i)).map ZMod.val), b[i]!))
/-- The kits, in the order of their indexes, and the blinds, which are zeros in the second kind. -/
def made (p : profile.Profile) (L : Layout) : Turn (List Kit × Twin) := do
  let (t, n) := ((← plan).terms, L.count.val)
  need (Valid t ∧ Serves t p.cores)
  let all ← L.slots.val.zipIdx.mapM fun x => do
    let mask ← primes (← point x.1.mask.1)
    let products ← x.1.products.val.tail.mapM fun w => do planes (deg p.cores) (← point w)
    need (mask.length = inSlot p n x.2 ∧ ∀ y ∈ products, y.length = inSlot p n x.2)
    pure (mask, products)
  let more ← (L.first.val.zip [1, n, n * T p]).mapM fun x => pairs x.2 x.1
  pure ((List.range n).map fun y => let (s, i) := seat p y
    ⟨L.sets.1.val, L.sets.2.val, s, all[s]!.1[i]!, 1 :: all[s]!.2.map (·[i]!), (more[1]!)[y]?.getD 0, (more[2]!.drop (T p * y)).take (T p)⟩,
    (more[0]!)[0]?.getD 0)

/-! ## Claims -/
/-- The layout has the shape that the script gives. -/
structure Shaped (p : profile.Profile) (L : Layout) : Prop where
  sets : Chosen p L.sets.1.val ∧ L.sets.2.val = everyone p ∧ L.count.val ≤ 1024 ∧ L.first.val.length = if p.kind = .First then 3 else 0
  slots : L.slots.val.length = (filled p L.count.val).length ∧
    ∀ l ∈ L.slots.val, l.lifted.val.length = 41 ∧ l.covered.2.2.val.length = 41 ∧ l.products.val.length = 64
def IsTwin (x : seed_engine.prime.Six × seed_engine.k.K) (y : Twin) : Prop := RedP x.1.val ∧ twin x = y
def IsKit (m : ℕ) (x : items.Kit) (y : Kit) : Prop :=
  x.signers.val = y.signers ∧ x.preparers.val = y.preparers ∧ x.slot.val = y.slot ∧ IsP x.mask y.mask ∧
    List.Forall₂ (IsE m) x.products.val y.products ∧ IsTwin x.screens y.screens ∧ List.Forall₂ IsTwin x.factors.val y.factors

variable [X : serac.Ext]
/-- **The program and Join.** new refuses what is not admitted, and else runs the script. -/
def Starts : Prop := Words64 → ∀ p (S : U32) (count : Usize), Row p →
  (∀ t A r, Valid t → program p t S A count = .ok r → Layout.new p t S A count ⦃ x => x = r ∧ ∀ a, x = .Ok a → A.val = everyone p → Shaped p a.1 ⦄ ∧
    kits.plan p t S A count ⦃ x => match r with
      | .Ok a => x = .Ok a.2
      | .Err e => x = .Err e ⦄) ∧
  ∀ sh k salt q l r, sh.group.profile = p → Valid k.terms → program p k.terms S q.preparers count = .ok l → joins sh k salt q l = .ok r →
    kits.Batch.start sh k salt q S count ⦃ x => match r with
      | .Ok a => x = .Ok (⟨a.1.1, a.1.2⟩, a.2)
      | .Err e => x = .Err e ⦄

/-- **Steps and Pass.** They read all bytes as the machine does. -/
def Steps : Prop := Words64 → ∀ sh (b : kits.Batch) (reply : Slice U8), let p := sh.group.profile
  Row p → Shaped p b.layout → kits.Batch.waits_for_verdict b ⦃ r => (r = true ↔ b.run.stage = .Verdict) ⦄ ∧
  (∀ k a, round (turn p b.layout) b.run k reply = .ok (some a) → kits.Batch.step b sh k reply ⦃ r b' => r = a.1 ∧ b' = ⟨a.2, b.layout⟩ ⦄) ∧
  ∀ a, pass (made p b.layout) b.run reply = .ok (some a) → kits.Batch.finish b sh reply ⦃ r => Matches
    (fun x y => x.1 = y.1 ∧ List.Forall₂ (IsKit (deg p.cores)) x.2.1.val y.2.1 ∧ IsTwin x.2.2 y.2.2 ∧ ∀ κ ∈ x.2.1.val, FitKit p κ) r a ⦄

end Refine.Serac.Kits
