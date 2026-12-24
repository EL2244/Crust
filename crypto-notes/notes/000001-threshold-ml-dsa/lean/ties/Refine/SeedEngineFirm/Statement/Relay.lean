import Refine.SeedEngineFirm.Statement.Run
/-! # The coordinator of a firm batch or run

Section 3 of specs/exact-robust.md, as relay/firm.rs runs it. Messages and replies are listed by the ranks of the senders. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- Why a step fails: these senders are named, or the call is out of turn, has another number of messages or lacks public bytes of the planned length. -/
inductive Blame
  | named (U : ℕ)
  | order
/-- The state of the engine's coordinator, with the digests and messages so far, the commits of the open tally, the verdict of the last step if it held reveals, and the
public bytes for a reply. -/
structure Desk extends Coordinator where
  views : List Bytes
  log : List (List Bytes)
  commits : List Bytes
  passed : Option Bool
  more : Bytes

namespace Desk
abbrev Move := Except Blame (List Bytes) × Desk
variable (P : Plan) (x : Desk) (m : List Bytes)
/-- Names the senders with a bad rank, or goes on if there are none. -/
def naming (bad : ℕ → Prop) (next : Move) : Move :=
  if ∃ j ∈ ranks P, bad j then (.error (.named (((ranks P).filter bad).map (2 ^ holder P ·)).sum), x) else next
/-- For each rank the parts of all others. -/
def others : List Bytes := (List.range m.length).map fun v => (m.eraseIdx v).flatten
/-- The test of the reveals m against the commits, the verdict, and the replies f gives from the lists. -/
def listed (label view : Bytes) (rings : List Ring) (f : List Bytes → List Bytes) : Move :=
  naming P x (fun j => commitOf label view (holder P j) m[j]! ≠ x.commits[j]! ∨ entryOf rings m[j]! = none)
    (.ok (f (others m)), { x with passed := some (decide (∃ v ∈ m.mapM (entryOf rings), Cancel rings v)) })
/-- The commits of Join, and then its reveals. -/
def join : Move := let label := tallyName x.g 0 joinNo
  naming P x (m[·]!.length ≠ 64) <| if x.commits = [] then (.ok (m.map fun _ => rootOf label x.g m), { x with commits := m })
    else listed P { x with log := x.log.set 0 m } m label x.g [.K] id
/-- The preimages of the lock. -/
def unlock : Move := naming P x (m[·]!.length ≠ 32) <| naming P x (fun j =>
  encode (deg P) .Bit ((step P (locks P)[j]!).public.elim .none fun u => x.publics u.val) ≠ lockOf x.views[0]! (holder P j) m[j]!) (.ok (others m), x)

/-! ## The places of a round -/
variable (r : ℕ)
/-- The place of a vector that is summed, and what rank j sends for vector i, unless it is malformed. -/
def sole (l : Load) : ℕ := ((l.places P).headD default).1
def partAt (i j : ℕ) : Option Vec := let l := (loads P r)[i]!; let b := piece m[j]! (loadAt (loads P r) i (holder P j)) l.bytes
  if InPoints P l then takeBundle (deg P) l b else decode l.ring (step P (sole P l)).count.val b
def sendersAt (i : ℕ) : List ℕ := (ranks P).filter fun j => (loads P r)[i]!.senders.testBit (holder P j)
/-- The replies to the places of vector i, and the reply to place p. -/
def repliesAt (i : ℕ) : List (ℕ × Bytes) := let l := (loads P r)[i]!; let parts := (sendersAt P r i).filterMap (partAt P m r i)
  if InPoints P l then openedOf P l parts
  else [(sole P l, encode (deg P) l.ring (parts.foldl Vec.add (.zero l.ring (step P (sole P l)).count.val)))]
def shownAt (p : ℕ) : Bytes := (((List.range (loads P r).length).flatMap (repliesAt P m r)).find? (·.1 = p)).elim [] (·.2)
/-- A round: its replies, the public bytes, and the root or the lists of a tally. -/
def round : Move :=
  let n := appended P r; let all := loads P r; let l := places P r
  if 0 < n ∧ n ≠ x.more.length then (.error .order, x) else
  naming P x (fun j => m[j]!.length ≠ sentFirm P r (holder P j)) <|
  naming P x (fun j => ∃ i < all.length, j ∈ sendersAt P r i ∧ partAt P m r i j = none) <|
  let tails := (ranks P).map fun j => m[j]!.drop (loadAt all all.length (holder P j))
  let label (c : ℕ) := tallyName x.views[0]! (tallies P)[c]!.«name».val c
  let g := digest "seed-engine/chain" (le 2 r ++ x.g ++ l.flatMap (shownAt P m r) ++ x.more.take n)
  let y : Desk := { x with
    g, views := x.views ++ [g], log := x.log ++ [m], commits := if (commitIn P r).isSome then tails else x.commits
    publics := l.foldl (init := x.publics) fun v p => let s := step P p
      (decode s.ring s.count.val (shownAt P m r p)).elim v (put s.public · v) }
  let replies := (ranks P).map fun v => (l.flatMap fun p => if Gets (step P p) (holder P v) then shownAt P m r p else []) ++
    x.more.take n ++ (commitIn P r).elim [] fun c => rootOf (label c) x.g tails
  (revealIn P r).elim (.ok replies, y) fun c => listed P y tails (label c) x.views[r - 2]! (ringsOf P c) fun lists =>
    if IsAudit P then replies else List.zipWith (· ++ ·) replies lists
end Desk

/-- One step. A call out of turn or with another number of messages changes nothing, and else a fault or a failed tally ends the work. -/
def coordinateFirm (P : Plan) (x : Desk) (m : List Bytes) : Desk.Move := match x.next with
  | none => (.error .order, x)
  | some r =>
    if m.length ≠ (ranks P).length ∨ rounds P + (if P.run then 0 else 1) < r then (.error .order, x) else
    let y : Desk := if x.views = [] then { x with views := [x.g], log := x.log ++ [[]], passed := none } else { x with passed := none }
    let a := if r = 0 then y.join P m else if r ≤ rounds P then y.round P m r else y.unlock P m
    (a.1, { a.2 with next := if a.1.toBool ∧ a.2.passed ≠ some false then some (if r = 0 ∧ x.commits = [] then 0 else r + 1) else none })
/-- The step whose reply holds these public bytes. -/
def coordinateWith (P : Plan) (x : Desk) (m : List Bytes) (b : Bytes) : Desk.Move :=
  if b = [] ∨ b.length ≠ appended P (x.next.getD Usize.max) then (.error .order, x) else coordinateFirm P { x with more := b } m

/-! ## Readings -/
/-- The state of the code holds x. Before each step the digests, the commits and the notes that it reads are there. -/
structure Keeps (P : Plan) (c : relay.Relay) (x : Desk) : Prop where
  engine : Coordinates P c x.toCoordinator
  desk : c.desk.views.val.map (bytes ·.val) = x.views ∧ c.desk.log.val.map (·.val.map (bytes ·.val)) = x.log ∧
    c.desk.commits.val.map (bytes ·.val) = x.commits ∧ c.desk.passed = x.passed ∧ bytes c.desk.appended.val = x.more
  logs : x.log.length = x.views.length ∧ x.views.length < cap ∧ (x.commits = [] ∨ x.commits.length = (ranks P).length)
  turn : ∀ r ∈ x.next, r ≤ rounds P + 1 → (x.views = [] ∧ r ≤ 1 ∨ x.views.length = max r 1) ∧ ((revealIn P r).isSome → x.commits ≠ []) ∧
    (2 ≤ r → ∀ p ∈ locks P, ∀ u ∈ (step P p).public, (x.publics u.val).There)
def Answers : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) firm.Fault → Except Blame (List Bytes) → Prop
  | .Ok a, .ok b => a.val.map (bytes ·.val) = b
  | .Err (.Named U), .error (.named V) => U.val = V
  | .Err .Order, .error .order => True
  | _, _ => False

/-! ## Claims -/
/-- new and open start with an empty desk, and grow takes a plan as in the engine. -/
def DesksStart : Prop := Words64 → ∀ P, FirmOk P → (∀ id : Array U8 64#usize,
    relay.Relay.new P id ⦃ c => Keeps P c ⟨⟨bytes id.val, some 0, fun _ => .none⟩, [], [], [], none, []⟩ ⦄ ∧
    (P.run → relay.Relay.open P id ⦃ c => Keeps P c ⟨⟨bytes id.val, some 1, fun _ => .none⟩, [], [], [], none, []⟩ ⦄)) ∧
  ∀ c x P', FirmOk P' → Keeps P c x → relay.Relay.grow c P' ⦃ e c' =>
    if ∃ r ∈ x.next, 1 ≤ r ∧ r ≤ rounds P + 1 ∧ Extends P' P (r - 1) then
      e = .Ok () ∧ Keeps P' c' { x with publics := fun p => if p < P.publics.val.length then x.publics p else .none }
    else e = .Err .Order ∧ c' = c ⦄

/-- **round_firm and round_with return on all messages,** with the replies or the named senders of the machine. round refuses. -/
def RelaysFirm : Prop := Words64 → ∀ P c x (m : Slice (alloc.vec.Vec U8)), FirmOk P → Keeps P c x → let y := m.val.map (bytes ·.val)
  relay.firm.Relay.round_firm c m ⦃ e c' => Answers e (coordinateFirm P x y).1 ∧ Keeps P c' (coordinateFirm P x y).2 ⦄ ∧
  (∀ b : Slice U8, relay.firm.Relay.round_with c m b ⦃ e c' =>
    Answers e (coordinateWith P x y (bytes b.val)).1 ∧ Keeps P c' (coordinateWith P x y (bytes b.val)).2 ⦄) ∧
  relay.Relay.round c m ⦃ e c' => e = .Err .Order ∧ c' = c ⦄

/-- The calls that give public vectors, and those that read the desk. -/
def DesksServe : Prop := Words64 → ∀ P c x, FirmOk P → Keeps P c x →
  (∀ (i : Usize) n, (∀ l : alloc.vec.Vec U64, IsShown P i.val .Bit n → (shown P i.val).given → l.val.length = (n + 63) / 64 →
      relay.firm.Relay.give_public c i l ⦃ c' =>
        Keeps P c' { x with publics := Function.update x.publics i.val (.k (lanesOf (deg P) 1 n l.val)) } ⦄) ∧
    ∀ l : alloc.vec.Vec U32, i.val < P.publics.val.length → IsPicks (shown P i.val) → (shown P i.val).count.val = l.val.length →
      relay.firm.Relay.give_picks c i l ⦃ c' => Keeps P c' { x with publics := Function.update x.publics i.val (.lanes (nats l.val)) } ⦄) ∧
  relay.firm.Relay.passed c ⦃ b => b = x.passed ⦄ ∧ relay.firm.Relay.views c ⦃ l => l.val.map (bytes ·.val) = x.views ⦄ ∧
  relay.firm.Relay.appended c ⦃ b => bytes b.val = x.more ⦄ ∧
  relay.firm.Relay.into_parts c ⦃ a => a = (P, c.publics, c.desk.views, c.desk.log) ⦄ ∧
  (∀ i : Usize, i.val < P.publics.val.length → relay.firm.Relay.public c i ⦃ d => IsPublic (deg P) (shown P i.val) d (x.publics i.val) ⦄) ∧
  ∀ r j : Usize, relay.firm.Relay.message c r j ⦃ b => bytes b.val =
    if j.val ∈ listed (preparers P) then (x.log.getD r.val []).getD ((listed (preparers P)).idxOf j.val) [] else [] ⦄

/-- **One chain.** If the coordinator answers a round, each reply has the length that its party expects, and the party rebuilds from it
and its own lists the bytes that entered the chain. -/
def OneChainFirm : Prop := ∀ P x m r out y, FirmOk P → 1 ≤ r → r ≤ rounds P → m.length = (ranks P).length → Desk.round P x m r = (.ok out, y) →
  ∀ v ∈ ranks P, let j := holder P v; let all := loads P r
    let own := (List.range all.length).flatMap fun i =>
      if (∃ p, all[i]!.carry = .list p) ∧ all[i]!.senders.testBit j then piece m[v]! (loadAt all i j) all[i]!.bytes else []
    out[v]!.length = repliedFirm P r j ∧
      y.g = digest "seed-engine/chain" (le 2 r ++ x.g ++ rebuilt P r j out[v]! own ++ piece out[v]! (repliedTo P r j) (appended P r))

end Refine.SeedEngineFirm
