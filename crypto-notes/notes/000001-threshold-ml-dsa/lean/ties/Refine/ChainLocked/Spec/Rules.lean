import Refine.ChainLocked.Spec.Wire
import Refine.ChainLocked.Spec.Record
/-! # The rules of the actor that prepares sessions: who coordinates, which pieces it takes, what it stores and erases -/
noncomputable section
namespace Refine.ChainLocked.Spec
open Common Rust Classical
open _root_.Consensus (Suite Committee Digest ascii)
open Refine.Chain (SignedBy)
open Refine.Freshet.Spec
open Refine.Freshet.Prepare (Group Checking)
open Refine.RangeKeys.Spec (cut numbers)
variable (S : Suite) (O : Oracles)

def coordinator (epoch attempt n : ℕ) : ℕ := (epoch % n + attempt) % n
/-- The name of the file of a session. -/
def fileName (epoch : ℕ) (tab : Bytes) : Bytes := be 8 epoch ++ tab

/-- The epoch for which the node prepares, the tries that are past, the members whose card was tested, and the recorded table. -/
structure Plan where
  (me : ℕ) (term : Bytes) (epoch : ℕ) (group : Group) (shape : Refine.Freshet.Prepare.Shape) (began tried : ℕ) (carded : Set ℕ)
  (recorded : Option Bytes)
namespace Plan
variable (x : Plan)
/-- One more try is due after each patience, up to try f. -/
def due (now patience : ℕ) : ℕ := min ((now - x.began) / max patience 1) x.group.s.f
def Keeps (tab : Bytes) : Prop := ∀ r ∈ x.recorded, r = tab
/-- A card with the terms of this session and a quorum of vouches, and nothing behind them. -/
def Takes (K : Committee) (d : Digest) (card : Bytes) : Prop :=
  ∃ k ∈ (readCard x.group.s card).toOption, (x.shape.terms k.1.terms.keys).bytes = k.1.terms.bytes ∧
    Signs S K d (vouchBody x.group.m k.1.tab k.1.terms) x.group.s.t (card.drop k.2)
end Plan

/-- The running try: the whole messages that came and those that were asked for, by sender, kind and member. -/
structure Gate where (head : Head) (coordinator : ℕ) (seen asked : Set (ℕ × ℕ × ℕ))
namespace Gate
variable (x : Gate)
/-- A request asks each receiver for its reply. A fetch asks the dealer, and a report of lacks the coordinator, for the parcels named. -/
def ask (receivers : List ℕ) (kind : ℕ) (body : Bytes) : Gate :=
  { x with asked := x.asked ∪
      if kind = 11 then {y | ∃ l ∈ numbers body, y = (receivers[0]!, 27, l)}
      else if kind < 11 then {y | ∃ i ∈ receivers, y = (i, 16 + kind, 0)}
      else if kind = 19 then {y | ∃ l ∈ numbers body, y = (receivers[0]!, 12, l)} else ∅ }
def see (sender : ℕ) (h : Head) : Gate := { x with seen := insert (sender, h.kind, h.about) x.seen }
/-- Each message counts once. Replies and repairs count if they were asked for, and requests from the coordinator alone. -/
def Wants (sender : ℕ) (h : Head) : Prop :=
  (sender, h.kind, h.about) ∉ x.seen ∧
    if h.kind = 12 ∨ 16 ≤ h.kind ∧ h.kind < 32 then (sender, h.kind, h.about) ∈ x.asked
    else h.about = 0 ∧ (h.kind = 32 ∨ h.kind = 33 ∨ h.kind < 16 ∧ sender = x.coordinator)
end Gate

inductive Route | drop | early | call | begin | take
/-- The route of a piece of total bytes. An invitation (kind 0) begins a try if it comes from that try's coordinator in its
time and no card is ready, a call to retire has kind 35 and a card kind 34. Kinds 0 and 35 of up to 3,309 bytes wait if the sender is no member. All else must fit its kind and be wanted. -/
def route (plan : Option Plan) (gate : Option Gate) (sender : Option ℕ) (peers : ℕ) (h : Head) (total : ℕ) (carded : Bool)
    (now patience : ℕ) : Route :=
  match sender with
  | none => if (h.kind = 0 ∨ h.kind = 35) ∧ total ≤ 3309 then .early else .drop
  | some i =>
    let plan := plan.filter fun x => x.term = h.term ∧ x.epoch = h.epoch
    let gate := gate.filter fun x => x.head = { h with kind := 0, about := 0 }
    if h.kind = 35 ∧ total = 3309 then .call
    else if h.kind = 0 ∧ gate = none ∧ total = 0 then
      plan.elim .early fun x =>
        if h.attempt < x.tried ∨ i ≠ coordinator h.epoch h.attempt peers ∨ carded = true then .drop
        else if h.attempt ≤ x.due now patience then .begin else .early
    else if ∃ x ∈ plan, total ≤ longest x.group x.shape h.kind ∧
        if h.kind = 34 then h.about = 0 ∧ i ∉ x.carded else ∃ y ∈ gate, y.Wants i h then .take else .drop

/-- Each call of a member to retire the session of tab is tested until one passes, and that one is kept. -/
def call (K : Committee) (d : Digest) (tab : Bytes) (calls : ℕ → Option Bytes) (i : ℕ) (σ : Bytes) : Option Bool × (ℕ → Option Bytes) :=
  if (calls i).isSome then (none, calls)
  else if SignedBy S K d (14 :: tab) i σ ∧ σ.length = 3309 then (some true, Function.update calls i (some σ)) else (some false, calls)

/-! ## Files -/

/-- The file of a session: the length of the table, the table, the holding, and the digest D of these. -/
def file (D : Bytes → Bytes) (table holding : Bytes) : Bytes :=
  let body := be 4 table.length ++ table ++ holding
  body ++ D body
/-- The epoch in the name of a file. -/
def epochIn (title : Bytes) : Option ℕ := if title.length < 8 then none else some (numberAt title 0 8)
def loadFile (D : Bytes → Bytes) (n : ℕ) (title x : Bytes) : Option (ℕ × Table × Bytes) :=
  let stop := x.length - 48; let a := 4 + numberAt x 0 4
  if x.length < 52 ∨ D (x.take stop) ≠ x.drop stop ∨ stop < a ∨ ¬ (⟨n⟩ : Setting).Ok then none else do
    let T ← (readTable O ⟨n⟩ (cut x 4 (a - 4))).toOption
    pure (← epochIn title, T, cut x a (stop - a))
/-- Beside two sessions of an epoch, the oldest that the ready card does not name gives way. -/
def surplus (tabs : List Bytes) (card : Option Bytes) : Option ℕ :=
  (tabs.findIdx? fun tab => ∀ c ∈ card, c.take 64 ≠ tab).filter fun _ => 2 < tabs.length
/-- A rule of erasure takes each name with no epoch, and those of its set. -/
def Takes (set : ℕ → Bytes → Prop) (title : Bytes) : Prop := ∀ e ∈ epochIn title, set e title

/-! ## The repair of parcels -/

/-- An honest coordinator asks for f different parcels at most. -/
def Fair (named : Bytes) (f : ℕ) : Prop := named.length ≤ f ∧ named.Pairwise (· < ·)
/-- The receivers, by their places, that joined and report dealer i among at most f lacks. -/
def missed (x : Checking) (f : ℕ) (lacks : List Bytes) (i : ℕ) : List ℕ :=
  (List.range lacks.length).filter fun l => lacks[l]!.length ≤ f ∧ x.Joined (l + 1) ∧ l ≠ i ∧ i ∈ numbers lacks[l]!
/-- A dealer that more than f receivers miss, or that has no front, is left out, and nothing is fetched from it. -/
def fetches (x : Checking) (s : Setting) (lacks : List Bytes) : List (List ℕ) × Checking :=
  let Out (i : ℕ) : Prop := s.f < (missed x s.f lacks i).length ∨ x.fronts[i]! = []
  ((List.range s.n).map fun i => if Out i then [] else missed x s.f lacks i,
    ((List.range s.n).filter Out).foldl (fun y i => y.leaveOut (i + 1)) x)

end Refine.ChainLocked.Spec
