import Refine.LargeEngine.Statement.Side
import Rust.LargeEngineCheck.Funs
/-! # A party's side of the check

The calls of Prover in check.rs, as functions of the plan, the points and the digests. Each ring with rows has one role, in the order of the
tests. A function has no value if a stream holds too few strings under q. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open seed_engine (Abort)
open Common (Bytes)

/-- The state for test number test, in its ring. -/
structure Role where
  ring : Ring
  test : ℕ
  state : Sided ring
abbrev Proving := List Role
/-- The numbers of the tests with rows, and the roles that have level l. -/
def withRows (P : Plan) : List ℕ := (List.range P.tests.val.length).filter fun i => (testAt P i).rows.isSome
def HasLevel (P : Plan) (l : ℕ) (r : Role) : Prop := l < (layout P.steps.val r.ring).blocks.length

section
variable (P : Plan) (pts : List Vector) (me : ℕ)
def Proving.start (g : Bytes) : Option Proving :=
  (withRows P).mapM fun i => (⟨_, i, ·⟩) <$> Sided.start P pts me (testAt P i).ring i g
/-- The terms of level l, for each ring that has it. -/
def Proving.level (c : Proving) (l : ℕ) : List Vector × Proving :=
  ((c.filter (HasLevel P l)).map fun r => some (r.ring, (r.state.level P pts me r.test l).1),
    c.map fun r => if HasLevel P l r then { r with state := (r.state.level P pts me r.test l).2 } else r)
/-- The sums come in the order of the terms. The first part says whether all coins miss the nodes. -/
def Proving.takeLevel (l : ℕ) (g : Bytes) : Proving → List Vector → Option (Bool × Proving)
  | [], _ => some (true, [])
  | r :: c, sums =>
    if HasLevel P l r then do
      let x ← r.state.takeLevel P pts me l (sums.headD none).grid g
      let y ← takeLevel l g c sums.tail
      pure (x.1 && y.1, { r with state := x.2 } :: y.2)
    else (fun y => (y.1, r :: y.2)) <$> takeLevel l g c sums
/-- The test of form in a ring with no row: 32 sums, each with one byte of the stream as the weight of a wire. -/
def sumsOf (ρ : Ring) (test : ℕ) (g : Bytes) : Grid :=
  let blind := (testAt P test).form; let t := (coinsOf ρ "large-engine/sums" g).1
  let wires := ((List.range P.nodes.val.length).filter (Tested P ρ blind)).flatMap fun i =>
    (List.range (gridAt pts i).count).map ((gridAt pts i).point ρ 0)
  (Grid.ofPoints ρ 32 fun k => ∑ j ∈ range wires.length, digits (zed ρ) (t (32 * j + k)).val * wires.getD j 0).addScaled (gridAt pts blind.val) 1
/-- The points of the test of form, one vector for each test. -/
def formPoints (g : Bytes) : Option (List Vector) := (List.range P.tests.val.length).mapM fun i => let ρ := (testAt P i).ring
  (fun x => some (ρ, x)) <$> if (testAt P i).rows.isSome then formOf P pts me ρ i g else some (sumsOf P pts ρ i g)
def Proving.opened (c : Proving) : List Vector := c.map fun r => some (r.ring, r.state.opened)
def Proving.blind (c : Proving) (slots : List Vector) : List Vector :=
  c.mapIdx fun i r => some (r.ring, r.state.blind P pts me r.test (gridAt slots i))
def Proving.Passes (c : Proving) (values e : List Vector) : Prop :=
  ∀ x ∈ c.zipIdx, LargeEngine.Passes x.1.ring (gridAt values x.2) (gridAt e x.2)
end

/-- The part of the code for one role. -/
def IsRole (P : Plan) (me : ℕ) : check.One → Role → Prop
  | .Bit x, ⟨.Bit, t, S⟩ => IsSide readBit P me t x S
  | .Small x, ⟨.Small, t, S⟩ => IsSide (readPower .Small .U32) P me t x S
  | .Wide x, ⟨.Wide, t, S⟩ => IsSide (readPower .Wide .U64) P me t x S
  | .Q x, ⟨.Q, t, S⟩ => IsSide readQ P me t x S
  | _, _ => False
/-- The code holds the state c, in which l levels are folded. If sent holds, the terms of level l are formed. -/
structure Proves (P : Plan) (me : ℕ) (x : check.Prover) (c : Proving) (l : ℕ) (sent : Prop) : Prop where
  roles : List.Forall₂ (IsRole P me) x.sides.val c
  tests : c.map (·.test) = withRows P ∧ ∀ r ∈ c, r.ring = (testAt P r.test).ring
  staged : ∀ r ∈ c, Staged P r.state l sent
/-- One vector for each role, in its ring and with these sizes. -/
def FitsRoles (c : List Role) (v : List Vector) (planes count : Ring → ℕ) : Prop :=
  List.Forall₂ (fun r x => Sized x r.ring (planes r.ring) (count r.ring)) c v

/-- What a side computes in one ring, for each instance that meets the laws. -/
def OnSide : Prop := EachCheck fun C ρ I => ∀ (P : Plan) (d : Slice base.Data) pts (me test : Usize), Formed P → AreData d.val pts → Stands P pts →
  me.val < P.terms.n.val → test.val ∈ withRows P → (testAt P test.val).ring = ρ →
  (∀ g without S, Sided.start P pts me.val ρ test.val (bytes g.val) = some S →
    check.side.Side.new C P d test me g without ⦃ r => IsSide I P me.val test.val r S ∧ Staged P S 0 False ⦄) ∧
  ∀ x S (l : Usize) sent, IsSide I P me.val test.val x S → Staged P S l.val sent → let b := (layout P.steps.val ρ).blocks
    (l.val < b.length → check.side.Side.level C x P d l ⦃ r x' => let y := S.level P pts me.val test.val l.val
      IsData r (some (ρ, y.1)) ∧ IsSide I P me.val test.val x' y.2 ∧ Staged P y.2 l.val True ⦄) ∧
    (l.val < b.length → sent → ∀ a v g y, IsData a v → Sized v ρ 1 (degreeOf ρ * (2 * b[l.val]! - 2)) →
      S.takeLevel P pts me.val l.val v.grid (bytes g.val) = some y → check.side.Side.take_level C x P d l a g ⦃ r x' =>
        r = y.1 ∧ IsSide I P me.val test.val x' y.2 ∧ Staged P y.2 (l.val + 1) False ⦄) ∧
    (∀ g y, formOf P pts me.val ρ test.val (bytes g.val) = some y →
      check.side.Side.form C x P d g ⦃ r x' => IsData r (some (ρ, y)) ∧ IsSide I P me.val test.val x' S ⦄) ∧
    check.side.Side.open C x ⦃ r => IsData r (some (ρ, S.opened)) ⦄ ∧
    (∀ a v, IsData a v → Sized v ρ (P.terms.slots.val * coords ρ) (degreeOf ρ) → check.side.Side.blind C x P d a ⦃ r x' =>
      IsData r (some (ρ, S.blind P pts me.val test.val v.grid)) ∧ IsSide I P me.val test.val x' S ⦄) ∧
    ∀ a v b w, IsData a v → Sized v ρ (coords ρ) (degreeOf ρ / coords ρ) → IsData b w → Sized w ρ 1 (degreeOf ρ) →
      check.side.Side.passes C x a b ⦃ r => (r = true ↔ Passes ρ v.grid w.grid) ⦄

/-- **The calls of the check.** On a finished plan whose points all stand, each call returns the value of the specification and keeps the
state in step. The sums, slots and values come from the coordinator, and the claim holds for all values in the sizes that a reader admits. -/
def OnCheck : Prop := Words64 → ∀ (P : Plan) (d : Slice base.Data) pts (me : Usize), Formed P → AreData d.val pts → Stands P pts →
  me.val < P.terms.n.val →
  (∀ g without c, Proving.start P pts me.val (bytes g.val) = some c →
    check.Prover.new P d me g without ⦃ r => Proves P me.val r c 0 False ⦄) ∧
  ∀ x c (l : Usize) sent, Proves P me.val x c l.val sent →
    check.Prover.level x P d l ⦃ r x' => let y := c.level P pts me.val l.val; AreData r.val y.1 ∧ Proves P me.val x' y.2 l.val True ⦄ ∧
    (sent → ∀ (a : Slice base.Data) v g y, AreData a.val v →
      FitsRoles (c.filter (HasLevel P l.val)) v (fun _ => 1) (fun ρ => degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2)) →
      c.takeLevel P pts me.val l.val (bytes g.val) v = some y → check.Prover.take_level x P d l a g ⦃ r x' =>
        r = (if y.1 then .Ok () else .Err .Test) ∧ Proves P me.val x' y.2 (l.val + 1) False ⦄) ∧
    (∀ g y, formPoints P pts me.val (bytes g.val) = some y →
      check.Prover.form x P d g ⦃ r x' => AreData r.val y ∧ Proves P me.val x' c l.val sent ⦄) ∧
    check.Prover.open x P ⦃ r => AreData r.val c.opened ⦄ ∧
    (∀ (a : Slice base.Data) v, AreData a.val v → FitsRoles c v (P.terms.slots.val * coords ·) degreeOf →
      check.Prover.blind x P d a ⦃ r x' => AreData r.val (c.blind P pts me.val v) ∧ Proves P me.val x' c l.val sent ⦄) ∧
    ∀ (a b : Slice base.Data) v w, AreData a.val v → FitsRoles c v coords (fun ρ => degreeOf ρ / coords ρ) → AreData b.val w →
      FitsRoles c w (fun _ => 1) degreeOf → check.Prover.passes x P a b ⦃ r => (r = true ↔ c.Passes v w) ⦄

end Refine.LargeEngine
