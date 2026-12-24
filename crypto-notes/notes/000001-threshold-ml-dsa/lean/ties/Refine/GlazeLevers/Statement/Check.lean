import Refine.GlazeLevers.Statement.Session
import Refine.GlazeSamples.Statement.Check
/-! # Check (section 4 of specs/glaze-lasting-levers.md, over section 6 of specs/glaze-lasting-samples.md)

A call spends a group and hands a message to each partner. The load, tags and ranges come first. The digit tests run in one act with those of the caller, and they mark
each partner that failed. The verdicts open after the write of marks (Statement/Hidden).
Calls and verdicts name no session, group or load: the signer ties them. Calls and their sums have the words of Refine.GlazeSamples, and b_W is 2^111. -/
noncomputable section
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_levers Classical Finset
open glaze_lasting (error.Abort)
open Common (Bytes)
open Glaze (F Runs Words64)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (ZQ AreZ Alike Write Go due need outcome packZ)
open GlazeLasting.Check (Claim ClaimsAre Few context lanes weights target timesX joined inner)
open GlazeSamples (Loaded IsLoaded IsWrite hashed)
open GlazeSamples.Check (Call Read Tested)

variable (σ : Sess) (L : Loaded)
def ofGroup (group : ℕ) (v : List ZQ) : List ZQ := (v.drop (σ.plan.first group)).take 10
/-- The call, with the values Lin(ax). -/
def call (group : ℕ) (cx : Bytes) (x : List Claim) : Option (Call × List ZQ) := do
  let lane := List.range 5
  let (psi, beta) ← lanes cx x.length 5
  let w l := weights x psi[l]! σ.plan.n
  let phi l : List ZQ := (GlazeLasting.Ring.functional (w l)).map Int.cast
  pure (⟨cx, beta, lane.map fun l => (GlazeLasting.Ring.text.adjoint 32 σ.a (phi l)).map (-·), lane.map fun l => joined beta (σ.toward σ.pairs.place group) l + inner (phi l) σ.rest,
    lane.map fun l => target x psi[l]! - inner (w l) σ.slots, σ.keys.flatMap (ofGroup σ group ·.joined)⟩, lane.map fun l => inner (phi l) σ.keyed)
/-- The message to partner number k: omega, and the hash on it and on the five sums of tags. -/
def hand (c : Call) (keyed : List ZQ) (group k : ℕ) : Bytes :=
  let j := σ.partners[k]!; let m := packZ ((List.range 5).map fun l => joined c.beta (ofGroup σ group σ.held[k]!) l - keyed[l]!)
  σ.pairs.hand σ.others[k]! 12 c.cx (m ++ hashed c.cx σ.pairs.party j m
    (c.sums (ofGroup σ group σ.tags[k]!.joined) σ.weights[σ.pairs.place]! (L.partner j).tags.joined))
/-- Check on a group, claims and a digest vw. It erases values, tags, keys and pads of the group. -/
def run (group : ℕ) (x : List Claim) (vw : Bytes) : Go ((Call × Bytes) × Sess) := do
  (need (σ.stage = 8 ∧ group < σ.plan.groups ∧ ¬ σ.spent.testBit group) .State : Except _ _)
  (σ.admitted L : Except _ _)
  let cx ← (due (context vw group σ.plan.n x) : Except _ _)
  let (c, keyed) ← (call σ group cx x : Option _)
  pure ((c, (List.range σ.others.length).flatMap (hand σ L c keyed group)),
    { σ.erase (σ.plan.first group) (σ.plan.first (group + 1)) (6 + 10 * group) (16 + 10 * group) with spent := σ.spent ||| 2 ^ group })
/-- The messages of the other members: tags and ranges. -/
def read (c : Call) (y : Bytes) : Except error.Abort Read := do σ.admitted L; pure ⟨c, ← σ.read 12 c.cx y 5⟩
/-- Whether the message of partner number k fails the digit test. -/
def Fails (r : Read) (k : ℕ) : Prop := let j := σ.partners[k]!; let p := L.partner j; let m := r.messages[k]!
  hashed r.call.cx j σ.pairs.party m.2.1
    ((r.call.sums ((r.call.keys.drop (10 * k)).take 10) σ.weights[σ.others[k]!]! p.keys.joined).mapIdx fun l x => x - p.digit * m.1[l]!) ≠ m.2.2
/-- All digit tests, joined with the caller's verdicts, the sums lw and the marks. -/
def test (r : Read) (more : List Bool) : Except error.Abort (Tested × Write × Loaded) := do
  σ.admitted L
  need (more.length = σ.partners.length) .State
  let failed := more.mapIdx fun k x => x || decide (Fails σ L r k)
  pure (⟨r.call.own.mapIdx fun l x => x + (r.messages.map (·.1[l]!)).sum, r.call.due, true ∈ failed⟩, L.mark σ.partners failed)
/-- K9, once the marks are written. -/
def accept (t : Tested) : Except error.Abort Unit := do
  σ.passed L t.failed
  need (∀ x ∈ t.sums, |x.valMinAbs| ≤ (σ.size - 1 : ℕ) * 2 ^ 111) .LaneBound
  need (t.sums.map (fun x => (x.valMinAbs : F)) = t.due) .LaneClass

structure Fns where
  check : Sess → Loaded → ℕ → List Claim → Bytes → Step (Call × Bytes)
  read : Sess → Loaded → Call → Bytes → Except error.Abort Read
  test : Sess → Loaded → Read → List Bool → Except error.Abort (Tested × Write × Loaded)
  accept : Sess → Loaded → Tested → Except error.Abort Unit
def text : Fns := ⟨run, read, test, accept⟩

/-! ## Rust's values as those of the text -/

/-- The call has one entry for each lane, and keys of the s - 1 partners. -/
structure CallIs (s : ℕ) (c : check.Call) (C : Call) : Prop where
  (cx : bytes c.context.val = C.cx) (beta : List.Forall₂ (AreZ ·.val ·) c.beta.val ((List.range 5).map (timesX^[·] C.beta)) ∧ C.beta.length = 5)
  (lasting : List.Forall₂ (AreZ ·.val ·) c.lasting.val C.lasting ∧ C.lasting.map List.length = .replicate 5 8192)
  (own : AreZ c.own.val C.own ∧ C.own.length = 5) (due : Holding c.class.val C.due ∧ C.due.length = 5) (keys : AreZ c.keys.val C.keys ∧ C.keys.length = 10 * (s - 1))
def ReadIs (s : ℕ) (r : check.Read) (x : Read) : Prop := CallIs s r.call x.call ∧ MessagesAre r.messages.val x.messages ∧ x.messages.length = s - 1 ∧
  ∀ m ∈ x.messages, m.1.length = 5 ∧ m.2.1.length = 83
def TestedIs (t : check.Tested) (T : Tested) : Prop := AreZ t.sums.val T.sums ∧ Holding t.class.val T.due ∧
  (T.sums.length = 5 ∧ T.due.length = 5) ∧ (t.failed.val[0]!.val = 0 ↔ T.failed = false)
/-- A call keeps members, plan, load, slots, products and stage. -/
def Keeps (σ σ' : Sess) : Prop := σ'.pairs = σ.pairs ∧ σ'.plan = σ.plan ∧ σ'.load = σ.load ∧ σ'.slots = σ.slots ∧ σ'.products = σ.products ∧ σ'.stage = σ.stage

class Sized : Prop where
  size : check.BYTES ⦃ r => r.val = 179 ⦄
/-- **The four calls of Check**, on all groups, claims and messages. A refusal changes nothing here, and read, test and accept read no stage: the signer
ends the pool. On an ended session check refuses. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  check : ∀ {s σ L l} (g : Usize) (x : Slice glaze_lasting.check.Claim) {X} (vw : Std.Array U8 64#usize), SessionIs s σ → IsLoaded L l → σ.On l →
    ClaimsAre x.val X → Few X → Runs (glaze_lasting_levers.check.Session.check s L g x vw) (O.check σ l g.val X (bytes vw.val)).run fun r y =>
      Alike (fun a b => CallIs σ.size a.1 b.1.1 ∧ bytes a.2.val = b.1.2 ∧ b.1.2.length = (σ.size - 1) * 179 ∧ SessionIs r.2 b.2 ∧ Keeps σ b.2) r.1 y ∧
        ∀ e, y = .error e → r.2 = s
  read : ∀ {s σ L l c C} (m : Slice U8), SessionIs s σ → IsLoaded L l → CallIs σ.size c C →
    glaze_lasting_levers.check.Session.read_check s L c m ⦃ r => Alike (fun a b => ReadIs σ.size a b ∧ b.call = C) r (O.read σ l C (bytes m.val)) ⦄
  test : ∀ {s σ L l r x} (more : Slice U64), SessionIs s σ → IsLoaded L l → σ.On l → ReadIs σ.size r x →
    glaze_lasting_levers.check.Session.test s L r more ⦃ a => let y := O.test σ l x (more.val.map (·.val ≠ 0))
      Alike (fun u b => TestedIs u.1 b.1 ∧ IsWrite u.2 b.2.1 ∧ IsLoaded a.2 b.2.2 ∧ ∃ failed, b.2 = l.mark σ.partners failed) a.1 y ∧ ∀ e, y = .error e → a.2 = L ⦄
  accept : ∀ {s σ L l t T}, SessionIs s σ → IsLoaded L l → TestedIs t T → glaze_lasting_levers.check.Session.accept s L t ⦃ r => outcome id r = O.accept σ l T ⦄
  ended : ∀ (s : session.Session) L g x vw, s.stage.val = 255 → glaze_lasting_levers.check.Session.check s L g x vw = .ok (.Err .State, s)

/-- **Check computes its text**, on the laws of the layers below. -/
def Computes : Prop := ∀ [Ext], Words64 → ∀ [GlazeLasting.Arith.Laws] [GlazeLasting.Streams.Laws] [Class.Laws] [Ring.Laws]
  [GlazeSamples.Packed.Laws] [GlazeSamples.Tags.Joins] [GlazeSamples.Load.Laws] [Session.Base], Sized ∧ Laws text
/-- **Check spends its group, and a failed test marks its prover.** A test owes a write, whose list has the bit of each partner that failed its digit test or
the caller's. While a write is owed or a member of the set is marked on this load, no call passes. That a call is tested once and a verdict read once is no
claim here: it rests on the moves of Rust and on the signer. -/
def Once : Prop := (∀ σ L g x vw y σ', (run σ L g x vw).run = some (.ok (y, σ')) → ∀ j, σ'.spent.testBit j ↔ σ.spent.testBit j ∨ j = g) ∧
  (∀ σ L g x vw, σ.spent.testBit g → (run σ L g x vw).run = some (.error .State)) ∧
  (∀ σ L r more y, test σ L r more = .ok y → y.2.2.owed ∧ y.2.1.bytes = L.store.record y.2.2.marks ∧ let bad k := more[k]! = true ∨ Fails σ L r k
    (y.1.failed ↔ ∃ k < σ.partners.length, bad k) ∧ ∀ k < σ.partners.length, bad k → y.2.2.marks.testBit σ.partners[k]!) ∧
  (∀ σ (L : Loaded), (L.owed ∨ ∃ j ∈ σ.pairs.set, L.marks.testBit j) → (∀ g x vw y, (run σ L g x vw).run ≠ some (.ok y)) ∧
    (∀ c x y, read σ L c x ≠ .ok y) ∧ (∀ r more y, test σ L r more ≠ .ok y) ∧ ∀ t, accept σ L t ≠ .ok ()) ∧
  ∀ σ L t, t.failed → accept σ L t ≠ .ok ()

end Refine.GlazeLevers.Check
