import Refine.LargeEngine.Statement.Run
import Rust.LargeEngineRun.Funs.Relay
/-! # The coordinator's part of a batch

Sections 2 to 5 of specs/large-engine.md at the coordinator: how it reads the messages of a round, which slices and sums it sends back, and what
it keeps. It draws nothing, so each round has a value. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Request)
open large_engine.program (Plan Step Words Node To Shape)
open large_engine.places (Stage)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Reading the texts of all holders -/
/-- Planes, and what is left of the text of each holder. -/
abbrev Summing := Grid × List Bits
/-- Adds the next count values of holder j to plane c, from lane a on. -/
def addFrom (ρ : Ring) (bits a count : ℕ) (z : Summing) (x : ℕ × ℕ) : Except Abort Summing :=
  (fun y => (z.1.setPlane x.2 fun i => z.1.val x.2 i + if a ≤ i ∧ i < a + count then (y.1.getD (i - a) 0 : ℕ) else 0, z.2.set x.1 y.2)) <$>
    takeValues ρ bits count (z.2.getD x.1 [])
/-- The points of all holders, each on its own planes, and the sums of the terms of all holders. -/
def addPoints (ρ : Ring) (bits a count : ℕ) (z : Summing) : Except Abort Summing :=
  ((List.range z.1.planes).map fun k => (k / coords ρ, k)).foldlM (addFrom ρ bits a count) z
def addTerms (ρ : Ring) (bits a count : ℕ) (z : Summing) : Except Abort Summing :=
  ((List.range (z.2.length * z.1.planes)).map fun k => (k / z.1.planes, k % z.1.planes)).foldlM (addFrom ρ bits a count) z
/-- Each holder in turn reads on in its own text. -/
def byHolder {α : Type} (n : ℕ) (f : α → ℕ → Bits → Except Abort (α × Bits)) (z : α × List Bits) : Except Abort (α × List Bits) :=
  (List.range n).foldlM (init := z) fun z j => (fun y => (y.1, z.2.set j y.2)) <$> f z.1 j (z.2.getD j [])

/-! ## Roots -/
/-- The digits of y from 1 to m - 1, one after another, so that y² + y - θ loses this digit. -/
def liftRoot (θ e : ℤ) (m : ℕ) : ℤ :=
  (List.range' 1 (m - 1)).foldl (fun y i => y + (y * y + y - θ) % 2 ^ (i + 1) / 2 ^ i * 2 ^ i) (e % 2)
/-- **For an even θ this is the root under 2^m with the parity of e.** -/
def Rooted : Prop := ∀ (θ e : ℤ) (m : ℕ), 1 ≤ m → 0 ≤ liftRoot θ e m ∧ liftRoot θ e m < 2 ^ m ∧ liftRoot θ e m % 2 = e % 2 ∧
  (Even θ → (2 ^ m : ℤ) ∣ liftRoot θ e m ^ 2 + liftRoot θ e m - θ)
/-- The roots, and then each 1 / (-1 - 2 y), where lane i has m i digits. -/
def rootsOf (θ e : Grid) (m : List ℕ) : Grid := ⟨θ.planes, 2 * θ.count, fun v i =>
  let y := liftRoot (θ.val v (i % θ.count)) (e.val v (i % θ.count)) (m.getD (i % θ.count) 0)
  if i < θ.count then y else ((Ring.inverse (-1 - 2 * y : ZMod (2 ^ 64))).val : ℕ)⟩

/-- What the coordinator holds between two rounds: the digest, the rounds that it has answered and the corrections of each pool. -/
structure Desk where
  plan : Plan
  view : Bytes
  round : ℕ
  held : List (List Vector)
/-- Within a round: the texts that are left, the slices for each holder and the corrections. -/
structure Table where
  (texts replies : List Bits)
  held : List (List Vector)
/-- What the lifts of a class have sent: points by elements, values, and the digits of each lane. -/
structure Lifting where
  (bits squares e θ : Grid)
  sizes : List ℕ
  texts : List Bits

namespace Desk
variable (d : Desk)
/-- The map from all points to all values. -/
def values (ρ : Ring) : Mat := reader d.plan.terms ρ (allWeights d.plan.terms ρ)
/-- Appends the slices of count new wires with these corrections and values. -/
def handed (z : Table) (ρ : Ring) (κ : supply.Kind) (count shift : ℕ) (x v : Option Grid) : Table :=
  { z with replies := z.replies.zipIdx.map fun y => y.1 ++ (hand d.plan.terms ρ κ count shift x v).1 y.2 }

/-! ### Deal -/
/-- The corrections of one part of pool k. -/
def merged (k : ℕ) (z : List Vector × List Bits) (part : Ring × Option supply.Kind) : Except Abort (List Vector × List Bits) :=
  match part.2 with
  | none => pure (z.1 ++ [none], z.2)
  | some κ =>
    let M : Merging := ⟨⟨d.plan.terms, part.1, (poolAt d.plan k).2.val, firstOf d.plan.terms d.view d.plan.pools.val k⟩, κ, d.plan.groups⟩
    (fun y => (z.1 ++ [some (part.1, M.finish y.1)], y.2)) <$> byHolder d.plan.terms.n.val M.take (M.p.empty M.columns, z.2)
/-- The slices of the drawn wires of pool k. The cover of a lift takes the parities of the shifts, and a part with no other word is dropped. -/
def pool (z : Table) (k : ℕ) : Except Abort Table := do
  let (P, code, lanes) := (d.plan, (poolAt d.plan k).1, drawnLanes d.plan k); let ρ := ringOf code
  let x ← (partsOf code).foldlM (d.merged k) ([], z.texts)
  if lanes = 0 then pure { z with texts := x.2, held := z.held ++ [x.1] } else
  let words := gathered P k (P.terms.n.val * coords ρ) (gridAt x.1 0)
  let shifts := (hand P.terms ρ (kindOf code) lanes k (some words) none).2
  let held := x.1.mapIdx fun i v => if i = 0 then (if lanes = (poolAt P k).2.val then none else v) else match v with
    | some (.Bit, g) => some (.Bit, g.addScaled (parity ρ shifts) 1)
    | v => v
  pure (d.handed { z with texts := x.2, held := z.held ++ [held] } ρ (kindOf code) lanes k (some words) none)
def chosen (z : Table) (i : ℕ) : Except Abort Table := let (t, n) := (d.plan.terms, nodeAt d.plan i)
  (fun x => d.handed { z with texts := x.2 } n.ring (.Aimed n.shape) n.count.val i (some x.1) none) <$>
    byHolder t.n.val (fun x j => LargeEngine.chosen t n.ring j (dealtBy d.plan i j) x) (.zero (t.n.val * coords n.ring) n.count.val, z.texts)

/-! ### Places -/
/-- The gates of a class. x gathers the corrections of their new wires. -/
def gates (z : Table) (c : Class) (k : ℕ) : Except Abort Table := do
  let (ρ, read) := (c.ring, d.values c.ring); let zero := Grid.zero read.cols c.lanes; let none := Grid.zero read.rows c.lanes
  let y ← (c.steps.map (stepAt d.plan)).foldlM (init := ((if d.plan.values then none else zero, z.texts), zero, 0))
    fun (y : Summing × Grid × ℕ) st => match st.kind with
      | .Gate w => (fun a => (a, gather y.2.1 y.2.2 (gridAt (z.held.getD w.pool.val []) 0) w.at.val st.count.val, y.2.2 + st.count.val)) <$>
          (if d.plan.values then addTerms else addPoints) ρ (bitsOf ρ) y.2.2 st.count.val y.1
      | _ => pure (y.1, y.2.1, y.2.2 + st.count.val)
  pure (d.handed { z with texts := y.1.2 } ρ (.Aimed .Lanes) c.lanes (d.round + k) (some y.2.1)
    (some (if d.plan.values then read.apply y.2.1 y.1.1 else read.apply y.1.1 none)))
/-- The form and the square of one lift. -/
def lift (held : List (List Vector)) (x : Lifting) (st : Step) : Except Abort Lifting := match st.kind with
  | .Lift m _ formed w zero _ => do
    let (ρ, a, n) := (st.ring, x.sizes.length, st.count.val)
    let x ← if ¬ formed then pure x else if zero = none then (fun y => { x with e := y.1, texts := y.2 }) <$> addTerms .Bit 1 a n (x.e, x.texts)
      else (fun y => { x with bits := y.1, texts := y.2, e := x.e.addAt a (wordsIn held w 1 n) }) <$> addPoints .Bit 1 a n (x.bits, x.texts)
    let x ← match zero with
      | none => (fun y => { x with θ := y.1, texts := y.2 }) <$> addTerms ρ m.val a n (x.θ, x.texts)
      | some w => (fun y => { x with squares := y.1, texts := y.2, θ := x.θ.addAt a (wordsIn held w 0 n) }) <$>
          addPoints ρ m.val a n (x.squares, x.texts)
    pure { x with sizes := x.sizes ++ List.replicate n m.val }
  | _ => pure x
def lifts (z : Table) (c : Class) (k : ℕ) : Except Abort Table := do
  let (t, ρ) := (d.plan.terms, c.ring)
  let (points, values) := (Grid.zero (if d.plan.values then 0 else 8 * t.n.val) c.lanes, Grid.zero (t.slots.val * lanes ρ) c.lanes)
  let x ← (c.steps.map (stepAt d.plan)).foldlM (lift z.held) ⟨points, points, values, values, [], z.texts⟩
  let (e, θ) := if d.plan.values then (x.e, x.θ) else ((d.values .Bit).apply x.bits x.e, (d.values ρ).apply x.squares x.θ)
  pure (d.handed { z with texts := x.texts } ρ (.Aimed .Lanes) (2 * c.lanes) (d.round + k) none (some (rootsOf θ e x.sizes)))
/-- The values of new wires over W that keep the sums in their slots, from the corrections x of their masks. -/
def seated (ρ W : Ring) (aim : To) (sum x : Grid) : Grid :=
  let t := d.plan.terms
  let read := if Widens aim then interp W (pointsOf t W) (slotsAt W (if aim = .Level then 1 else t.slots.val)) else seats t W aim (allWeights t W)
  let more : ℕ → ℕ → ℤ := fun c k => ∑ v ∈ range sum.planes, ∑ i ∈ range sum.count,
    if seat aim sum.count v i = (c, k) then (low ρ (bitsOf ρ) (sum.val v i) : ℤ) else 0
  (read.times x).addScaled ⟨read.rows, x.count, fun c k =>
    if Widens aim then ∑ e ∈ range 8, duals.val (c % 8) e * more (8 * (c / 8) + e) k else more c k⟩ 1
def byValues (z : Table) (st : Step) (aim : To) (w : Words) (k : ℕ) : Except Abort Table := do
  let (ρ, n) := (st.ring, nodeAt d.plan st.out.val); let x := wordsIn z.held w 0 n.count.val
  let y ← addTerms ρ (bitsOf ρ) 0 st.count.val (.zero (sentPlanes d.plan st) st.count.val, z.texts)
  pure (d.handed { z with texts := y.2 } n.ring (.Aimed n.shape) n.count.val (d.round + k) (some x) (some (
    if aim = .Packed ∨ Widens aim then d.seated ρ n.ring aim y.1 x else toWires ρ aim y.1 (((d.values ρ).keep (heldPlanes st)).times x) 1)))
def place (z : Table) (c : Class × ℕ) : Except Abort Table := let st := stepAt d.plan (c.1.steps.headD 0)
  match st.kind with
  | .Values aim w => d.byValues z st aim w c.2
  | _ => if c.1.kind = 1 then d.lifts z c.1 c.2 else d.gates z c.1 c.2

/-! ### Rounds -/
/-- The sums of a level or of Blind, or the slots of each Y, which all holders are shown. -/
def shownBy (σ : Stage) (z : Table) : Except Abort (Bits × List Bits) :=
  ((shown d.plan σ).zip (rowsIn d.plan)).foldlM (init := ([], z.texts)) fun x y =>
    let (t, ρ, count) := (d.plan.terms, y.1.1, y.1.2.2)
    if σ = .Form then (fun a => (x.1 ++ ((expand ρ (allWeights t ρ) t.n.val).apply a.1 (wordsIn z.held y.2.2.cover 0 count)).text ρ (bitsOf ρ), a.2)) <$>
      addPoints ρ (bitsOf ρ) 0 count (.zero (t.n.val * coords ρ) count, x.2)
    else (fun a => (x.1 ++ a.1.text ρ (bitsOf ρ), a.2)) <$> addTerms ρ (bitsOf ρ) 0 count (.zero y.1.2.1 count, x.2)
def read (σ : Stage) (z : Table) : Except Abort (Table × Bits) :=
  if σ = .Deal then do
    let z ← (List.range d.plan.pools.val.length).foldlM d.pool z
    (·, []) <$> (chosenAt d.plan).foldlM d.chosen z
  else if σ = .Places then (·, []) <$> (classes d.plan d.round).zipIdx.foldlM d.place z
  else (fun x => ({ z with texts := x.2 }, x.1)) <$> d.shownBy σ z
/-- The starts of the replies, and the bytes of a message that they answer. -/
def heads (σ : Stage) (m : List Bytes) : Except Abort (List Bytes × ℕ) :=
  let (t, parts) := (d.plan.terms, partsAt d.plan σ); let head := ownBytes parts + 32 * (t.n.val - 1)
  if d.round ≤ 2 ∨ σ = .Echo then (·, 32 * (t.n.val - 1)) <$> macSums m
  else if σ = .Form ∨ σ = .Last then (fun y => (y.1, head)) <$> listRelayed t parts (m.map (·.take head))
  else pure (List.replicate t.n.val [], if σ = .Notes then 32 else 0)
/-- **The replies of round d.round.** -/
def answer (m : List Bytes) : Except Abort (List Bytes × Desk) := do
  let σ := stage d.plan d.round
  let x ← d.heads σ m
  if ∃ b ∈ m, b.length < x.2 then throw .Malformed
  let y ← d.read σ ⟨m.map fun b => textOf (b.drop x.2), List.replicate d.plan.terms.n.val [], d.held⟩
  if ∃ l ∈ y.1.texts, ¬ Spent l then throw .Malformed
  let tail := textBytes y.2 ++ if σ = .Notes then m.flatten else []
  let first := x.1.headD []
  let shown := (if σ = .Form ∨ σ = .Last then first.take (first.length - 32) else []) ++ tail
  pure (List.zipWith (fun a l => a ++ textBytes l ++ tail) x.1 y.1.replies,
    { d with view := if σ = .Last then d.view else chained d.round d.view shown, held := if d.round = rounds d.plan then [] else y.1.held })
def Ended : Prop := d.round = rounds d.plan
/-- The planes of the corrections of a part. -/
def keptPlanes (t : Terms) (ρ : Ring) : supply.Kind → ℕ
  | .Zero true => t.slots.val * coords ρ
  | .Zero false => t.slots.val * lanes ρ
  | _ => t.n.val * coords ρ
/-- Part number i of pool k has its size, or is missing if it has no frame or all its words are drawn. -/
def Keeps (P : Plan) (k i : ℕ) (v : Vector) : Ring × Option supply.Kind → Prop
  | (_, none) => v = none
  | (ρ, some κ) => if i = 0 ∧ drawnLanes P k = (poolAt P k).2.val then v = none else Sized v ρ (keptPlanes P.terms ρ κ) (poolAt P k).2.val
/-- **The sizes of what the coordinator holds.** -/
structure Ready : Prop where
  plan : Formed d.plan ∧ d.round ≤ rounds d.plan ∧ d.view.length = 64
  held : if d.round = 0 ∨ d.Ended then d.held = [] else d.held.length = d.plan.pools.val.length ∧ ∀ k < d.held.length,
    List.Forall₂ (fun v x => Keeps d.plan k x.2 v x.1) (d.held.getD k []) (partsOf (poolAt d.plan k).1).zipIdx
end Desk

/-! ## Readings and claims -/
/-- The code holds the state d. -/
structure IsDesk (r : relay.Relay) (d : Desk) : Prop where
  names : r.plan = d.plan ∧ bytes r.view.val = d.view ∧ r.round.val = d.round ∧ r.stopped = false
  held : List.Forall₂ (fun a b => AreData a.val b) r.held.val d.held
  fits : FitsOk d.plan.terms r.fits ∧ r.fits.val.length ≤ 17 * callsBefore d.plan (d.round + 1)
  readers : List.Forall₂ (fun a ρ => IsMat ρ a (d.values ρ)) r.readers.val [.Bit, .Small, .Wide, .Q]
/-- A relay that a refusal has stopped. -/
def Halted (r : relay.Relay) : Prop := r.stopped = true ∧ Formed r.plan ∧ r.held.val = []

/-- **The coordinator** returns on all messages. A refusal of a message stops it, and a call out of turn or with another number of messages
changes nothing. -/
def Relays : Prop := Words64 →
  (∀ P (q : Request), Formed P → q.body.val.length < 2 ^ 56 → relay.Relay.new P q ⦃ o => Matches (fun a d => IsDesk a d ∧ d.Ready) o
    (if q.salts.val.length = P.terms.n.val then .ok ⟨P, ridOf q P, 0, []⟩ else .error .Order) ⦄) ∧
  ∀ r (m : Slice (alloc.vec.Vec U8)), (∀ b ∈ m.val, b.val.length < 2 ^ 48) →
    (Halted r → relay.Relay.impl.round r m = .ok (.Err .Order, r) ∧ relay.Relay.ended r = .ok false ∧ relay.Relay.digest r = .ok r.view) ∧
    ∀ d, IsDesk r d → d.Ready → relay.Relay.ended r ⦃ b => (b = true ↔ d.Ended) ⦄ ∧ relay.Relay.digest r ⦃ g => bytes g.val = d.view ⦄ ∧
      (d.Ended ∨ m.val.length ≠ d.plan.terms.n.val → relay.Relay.impl.round r m = .ok (.Err .Order, r)) ∧
      (¬ d.Ended → m.val.length = d.plan.terms.n.val → relay.Relay.impl.round r m ⦃ o r' =>
        match Desk.answer { d with round := d.round + 1 } (owned m.val) with
        | .ok y => (∃ out, o = .Ok out ∧ owned out.val = y.1) ∧ IsDesk r' y.2 ∧ y.2.Ready
        | .error e => o = .Err e ∧ Halted r' ∧ r'.view = r.view ⦄)

/-- **Both sides chain one digest.** If they hold one digest before a round, and the party takes the reply that the coordinator gives to it, then
they hold one digest after the round. -/
def Agree : Prop := Words64 → ∀ (s x : Party) (d : Desk) k m y, s.Ready → d.Ready → s.plan = d.plan → s.round = d.round + 1 → s.view = d.view →
  m.length = d.plan.terms.n.val → Desk.answer { d with round := d.round + 1 } m = .ok y →
  (s.take k (y.1.getD s.me [])).run = some (.ok x) → x.view = y.2.view

end Refine.LargeEngine
