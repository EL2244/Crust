import Refine.GlazeLasting.Statement.Session
import Refine.GlazeLasting.Statement.Weights
/-! # Check (section 6 of specs/glaze-lasting.md)

A call spends a group and hands a message to each partner. The test reads the messages of all partners and marks each prover that failed. The verdicts
open after the write of marks. -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting Classical Finset
open Common (Bytes)
open Glaze (F Runs Words64)
open MoulinUnaided.Wire (Holding)
open Trees (Fresh)

/-- A call whose messages have left. For each lane: the rows of weights on lasting rows and on the fresh rows from row first on, what the party adds
to the sum of all omega, and the value t less the own part of the claims. -/
structure Call where
  group : ℕ
  cx : Bytes
  (lasting fresh : List (List Cols))
  first : ℕ
  own : List ZQ
  due : List F
/-- A call whose columns are tested: the sums lw, the same values, and whether a test failed. -/
structure Tested where
  sums : List ZQ
  due : List F
  failed : Bool

def inner {R : Type} [CommRing R] [Inhabited R] (a b : List R) : R := ∑ i ∈ range a.length, a[i]! * b[i]!
/-- The given cover, plus the sum over the lanes of xi times the opening on the fresh rows V and, under the weight w, on the lasting rows T. -/
def Call.opening (c : Call) (xi : List ZQ) (w : ZQ) (T V : List Cols) (cover : Cols) : Cols :=
  cover + ∑ l ∈ range c.lasting.length, xi[l]! • (w • Code.dot c.lasting[l]! T 0 + Code.dot c.fresh[l]! V c.first)
/-- The two covers of a group are erased. -/
def erased (p : Plan) (group : ℕ) (V : List Cols) : List Cols := (V.set (p.cover group 0) 0).set (p.cover group 1) 0

variable (R : Ring.Fns) (σ : Sess) (L : Loaded)
/-- The call, with beta and the values Lin(ax). -/
def call (group : ℕ) (cx : Bytes) (x : List Claim) : Option (Call × List ZQ × List ZQ) := do
  let lane := List.range σ.plan.lanes; let a := σ.plan.first group
  let (psi, beta) ← lanes cx x.length σ.plan.lanes
  let w l := weights x psi[l]! σ.plan.n
  let phi l : List ZQ := (Ring.functional (w l)).map Int.cast
  pure (⟨group, cx, lane.map fun l => Code.encode ((R.adjoint 32 σ.a (phi l)).map (-·)),
    lane.map fun l => Code.encode (.replicate (a % 12) 0 ++ lane.map (if · = l then 1 else 0) ++ lane.map fun m => (timesX^[m] beta)[l]!),
    a / 12, lane.map fun l => joined beta (σ.toward σ.pairs.place group) l + inner (phi l) σ.rest,
    lane.map fun l => target x psi[l]! - inner (w l) σ.slots⟩, beta, lane.map fun l => inner (phi l) σ.keyed)
/-- The message to the member at a place: omega, the differences of two covers with the sum 0, both openings at 22 columns and the hash of both sums of tags. -/
def hand (c : Call) (omega : List ZQ) (place : ℕ) (V : Fresh) : Option (Fresh × Bytes) := do
  let j := σ.pairs.set[place]!; let p := σ.plan.cover c.group
  let one := V.putCover (p 0) 0; let two := one.1.putCover (p 1) 0
  let sent := omega ++ one.2 ++ two.2
  let xi ← second c.cx σ.pairs.party j σ.plan.lanes sent
  let sum T V e := c.opening (xi.drop (σ.plan.lanes * e)) σ.weights[σ.pairs.place]! T V V[p e]!
  let r e := (List.ofFn (sum L.rows two.1.values e)).take 22
  let t e := sum (L.prover j).tags two.1.tags e
  pure (⟨erased σ.plan c.group two.1.values, erased σ.plan c.group two.1.tags⟩,
    σ.pairs.hand place 12 c.cx (packZ (sent ++ r 0 ++ r 1) ++ Trees.sums c.cx σ.pairs.party j [t 0, t 1]))
/-- Check on a group, claims and a digest vw. -/
def run (group : ℕ) (x : List Claim) (vw : Bytes) : Go ((Call × Bytes) × Sess) := do
  (need (σ.stage = 8 ∧ group < σ.plan.groups ∧ ¬ σ.spent.testBit group) .State : Except _ _)
  (σ.admitted L : Except _ _)
  let cx ← (due (context vw group σ.plan.n x) : Except _ _)
  let (c, beta, keyed) ← (call R σ group cx x : Option _)
  let made ← ((σ.others.zip σ.fresh).mapM fun (place, V) =>
    hand σ L c ((List.range σ.plan.lanes).map fun l => joined beta (σ.held place group) l - keyed[l]!) place V : Option _)
  pure ((c, made.flatMap (·.2)), { σ with spent := σ.spent ||| 2 ^ group, fresh := made.map (·.1) })

/-- Whether the openings of the member at a place fail the column test, on the keys K of the session. Opening e has the sum of xi_e times omega. -/
def fails (c : Call) (place : ℕ) (K : List Cols) (sent : List ZQ) (hash : Bytes) : Option Bool := do
  let j := σ.pairs.set[place]!; let V := L.verifier j; let n := σ.plan.lanes; let p := σ.plan.cover c.group
  let xi ← second c.cx j σ.pairs.party n (sent.take (n + 18))
  let t e := let f := xi.drop (n * e)
    V.expected (Code.complete (sent.drop (n + 18 + 22 * e)) (∑ l ∈ range n, f[l]! * sent[l]!))
      (c.opening f σ.weights[place]! V.keys K (V.takeCover K (p e) (sent.drop (n + 9 * e)))[p e]!)
  pure (decide (Trees.sums c.cx j σ.pairs.party [t 0, t 1] ≠ hash))
/-- The messages of the other members: tags and ranges, all column tests, the sums lw and the marks. -/
def test (c : Call) (y : Bytes) : Go ((Tested × Write × Loaded) × Sess) := do
  (σ.admitted L : Except _ _)
  let m ← (σ.read 12 c.cx y (size σ.plan.lanes) (σ.plan.lanes + 62) : Except _ _)
  let failed ← ((List.range m.length).mapM fun k => fails σ L c σ.others[k]! σ.keys[k]! m[k]!.1 m[k]!.2 : Option _)
  pure ((⟨c.own.mapIdx fun l x => x + (m.map (·.1[l]!)).sum, c.due, true ∈ failed⟩, L.mark σ.partners failed),
    { σ with keys := σ.keys.map (erased σ.plan c.group) })
/-- K9, once the marks are written. -/
def accept (t : Tested) : Except error.Abort Unit := do
  σ.passed L t.failed
  need (∀ x ∈ t.sums, |x.valMinAbs| ≤ (σ.size - 1 : ℕ) * 2 ^ 114) .LaneBound
  need (t.sums.map (fun x => (x.valMinAbs : F)) = t.due) .LaneClass

structure Fns where
  check : Sess → Loaded → ℕ → List Claim → Bytes → Step (Call × Bytes)
  test : Sess → Loaded → Call → Bytes → Step (Tested × Write × Loaded)
  accept : Sess → Loaded → Tested → Except error.Abort Unit
def text : Fns := ⟨run R, test, accept⟩

/-! ## Rust's values as those of the text -/

/-- The call lies in the plan p, with one entry for each lane. -/
structure CallIs (p : Plan) (c : check.Call) (C : Call) : Prop where
  (numbers : c.group.val = C.group ∧ C.group < p.groups ∧ c.first.val = C.first) (cx : bytes c.context.val = C.cx)
  (lasting : List.Forall₂ IsGrouped c.lasting.val C.lasting ∧ C.lasting.length = p.lanes ∧ ∀ W ∈ C.lasting, W.length = 683)
  (fresh : List.Forall₂ IsTable c.fresh.val C.fresh ∧ C.fresh.length = p.lanes ∧ ∀ W ∈ C.fresh, C.first + W.length ≤ p.rows)
  (own : AreZ c.own.val C.own ∧ C.own.length = p.lanes) (due : Holding c.class.val C.due ∧ C.due.length = p.lanes)
def TestedIs (p : Plan) (t : check.Tested) (T : Tested) : Prop := AreZ t.sums.val T.sums ∧ Holding t.class.val T.due ∧
  (T.sums.length = p.lanes ∧ T.due.length = p.lanes) ∧ (t.failed.val[0]!.val = 0 ↔ T.failed = false)
/-- A call keeps members, plan, load, slots and stage. -/
def Keeps (σ σ' : Sess) : Prop := σ'.pairs = σ.pairs ∧ σ'.plan = σ.plan ∧ σ'.load = σ.load ∧ σ'.slots = σ.slots ∧ σ'.stage = σ.stage

class Sized : Prop where
  size : ∀ l : Usize, l.val ≤ 5 → check.bytes l ⦃ r => r.val = size l.val ⦄
/-- **The three calls of Check**, on all groups, claims and messages. A refusal changes nothing here, and test and accept read no stage: the signer ends the
pool. On an ended session check refuses. -/
class Laws [Ext] (O : outParam Fns) : Prop where
  check : ∀ {s σ L l} (g : Usize) (x : Slice check.Claim) {X} (vw : Std.Array U8 64#usize), SessionIs s σ → IsLoaded L l → σ.On l →
    ClaimsAre x.val X → Few X → Runs (check.Session.check s L g x vw) (O.check σ l g.val X (bytes vw.val)).run fun r y =>
      Alike (fun a b => CallIs σ.plan a.1 b.1.1 ∧ bytes a.2.val = b.1.2 ∧ b.1.2.length = (σ.size - 1) * size σ.plan.lanes ∧
        SessionIs r.2 b.2 ∧ Keeps σ b.2) r.1 y ∧ ∀ e, y = .error e → r.2 = s
  test : ∀ {s σ L l} {c : glaze_lasting.check.Call} {C} (m : Slice U8), SessionIs s σ → 2 ≤ σ.stage → IsLoaded L l → σ.On l → CallIs σ.plan c C →
    Runs (glaze_lasting.check.Session.test s L c m) (O.test σ l C (bytes m.val)).run fun r y =>
      Alike (fun a b => TestedIs σ.plan a.1 b.1.1 ∧ IsWrite a.2 b.1.2.1 ∧ IsLoaded r.2.2 b.1.2.2 ∧ (∃ failed, b.1.2 = l.mark σ.partners failed) ∧
        SessionIs r.2.1 b.2 ∧ Keeps σ b.2) r.1 y ∧
        ∀ e, y = .error e → r.2 = (s, L)
  accept : ∀ {s σ L l p t T}, SessionIs s σ → IsLoaded L l → TestedIs p t T → glaze_lasting.check.Session.accept s L t ⦃ r => outcome id r = O.accept σ l T ⦄
  ended : ∀ (s : session.Session) L g x vw, s.stage.val = 255 → glaze_lasting.check.Session.check s L g x vw = .ok (.Err .State, s)

/-- **Check computes its text**, on the laws of the layers below. -/
def Computes : Prop := ∀ [Ext], Words64 → ∀ R [Arith.Laws] [Streams.Laws] [Code.Laws] [Ring.Slots] [Ring.Laws R] [Trees.Laws] [Store.Laws] [Session.Base],
  Sized ∧ Laws (text R)
/-- **Check spends its group, and a failed test marks its prover.** No call and no test frees a group. A test owes a write, whose list has the bit of each
partner that failed. While a write is owed or a member of the set is marked on this load, no call passes, and the write keeps the marks. That a call is tested once and a verdict
read once is no claim here: it rests on the moves of Rust and on the signer. -/
def Once : Prop := (∀ R σ L g x vw y σ', (run R σ L g x vw).run = some (.ok (y, σ')) → ∀ j, σ'.spent.testBit j ↔ σ.spent.testBit j ∨ j = g) ∧
  (∀ R σ L g x vw, σ.spent.testBit g → (run R σ L g x vw).run = some (.error .State)) ∧
  (∀ σ L c x y σ', (test σ L c x).run = some (.ok (y, σ')) → σ'.spent = σ.spent ∧ y.2.2.owed ∧ y.2.1.bytes = L.store.record y.2.2.marks ∧
    ∃ m, σ.read 12 c.cx x (size σ.plan.lanes) (σ.plan.lanes + 62) = .ok m ∧ let bad k := fails σ L c σ.others[k]! σ.keys[k]! m[k]!.1 m[k]!.2 = some true
      (y.1.failed ↔ ∃ k < m.length, bad k) ∧ ∀ k < m.length, bad k → σ.partners[k]! ∈ σ.pairs.set ∧ y.2.2.marks.testBit σ.partners[k]!) ∧
  (∀ R σ (L : Loaded), (L.owed ∨ ∃ j ∈ σ.pairs.set, L.marks.testBit j) →
    (∀ g x vw y, (run R σ L g x vw).run ≠ some (.ok y)) ∧ (∀ c x y, (test σ L c x).run ≠ some (.ok y)) ∧ ∀ t, accept σ L t ≠ .ok ()) ∧
  (∀ (L : Loaded) w, (L.written w).2.marks = L.marks) ∧ ∀ σ L t, t.failed → accept σ L t ≠ .ok ()

end Refine.GlazeLasting.Check
