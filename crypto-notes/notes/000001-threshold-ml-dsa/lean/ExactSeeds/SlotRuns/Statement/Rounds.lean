import ExactSeeds.SlotRuns.Statement.Forms
/-! # Runs on slots: rounds

A step of `Statement.Schedule` takes one or more rounds, as in `Shares`. This file says which places a round has, who sends them, how
packed places stand in bundles, and how a party's view moves when it takes a reply. All of it reads the request and the replies only. `fast` fixes the form for `3f + 1`
parties in all runs, also in those of several attempts.

| step | with folds | for `3f + 1` parties (`fast`) |
|-|-|-|
| Top | one round | one round |
| Shift on a side | Fetch, then Shift | Shift of degree three; on the nonce beside Fetch for the low part |
| Mark on a side | one round; with one attempt the last may hold the first level modulo `p` | one round; the last beside Verdict of check 1 (one attempt) or Fetch for the nonce (several) |
| levels | the levels, then Open | no round |
| Verdict, Low, Band, Release | one round each | the same; with one attempt Low stands beside Fetch for the nonce | -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open SeedEngine (Meets)

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- The view of a party in a run: the request with its slots, the replies as the schedule reads them, the round inside the present step, the number
of replies, the newest digest and weights, and what it holds on each attempt. -/
structure Sight where
  (req : RunReq Γ.N) (plan : G.Plan) (view : List Reply) (sub round : ℕ) (g : G.Dg) (last : (c : Rg) → G.Wt c) (seen : ℕ → G.Seen)
variable {G}

namespace Sight
variable (t : Vec 6 Fq) (u : G.Sight)
/-- The run has one attempt. -/
def one : Bool := u.req.attempts.length == 1
/-- The present step. -/
def step : Step := ExactSeeds.step Γ u.req (fun a => scale (u.seen a).c (low t)) u.view
/-- The attempt has no mark on its low part so far. -/
def Active (a : ℕ) : Prop := a < u.req.attempts.length ∧ ∀ φ, u.view[2]? = some (.marks φ) → φ a = 0
/-- The attempt whose check 1 folds, and the round inside it: 0 beside the last Mark, 1 to `levels` for levels, and `levels + 1` for
Open. -/
def clock : Option (ℕ × ℕ) :=
  match u.step t with
  | .mark true => if u.one ∧ !Γ.fast then some (0, 0) else none
  | .levels a _ => some (a, u.sub + 1)
  | _ => none
/-- The attempt and the level that this round holds in a ring. All levels end in the round before Open. -/
def level (c : Rg) : Option (ℕ × ℕ) := (u.clock t).bind fun (a, n) =>
  if c ≠ .long ∧ G.levels u.one + 1 ≤ n + (G.blocks u.one c).length ∧ n ≤ G.levels u.one then
    some (a, n + (G.blocks u.one c).length - (G.levels u.one + 1)) else none
/-- The places of this round, for the attempt at position `a`. -/
def Holds (a : ℕ) : G.Spot → Prop
  | .plain .two (.top ..) => u.step t = .top ∧ u.Active a
  | .plain .short (.fetch x _) => u.Active a ∧
    match u.step t with
    | .shift side => if Γ.fast then side ∧ x.1 = .low else u.sub = 0 ∧ OnSide side x.1
    | .mark side => side ∧ Γ.fast ∧ !u.one ∧ x.1 ≠ .low
    | .low .. => Γ.fast ∧ u.one ∧ x.1 ≠ .low
    | _ => False
  | .plain .short (.shift x) => u.Active a ∧ (Γ.fast ∨ u.sub = 1) ∧ ∃ side, u.step t = .shift side ∧ OnSide side x.1
  | .plain .two (.mark x) => u.Active a ∧ ∃ side, u.step t = .mark side ∧ OnSide side x.1
  | .plain .long (.low _) => ∃ g, u.step t = .low a g
  | .plain .long (.band k) => ∃ g D, u.step t = .band a g D ∧ k ∈ D
  | .plain .long (.release _) => u.step t = .release a
  | .level c n m => u.level t c = some (a, n.val) ∧ m.val + 2 < 2 * (G.blocks u.one c).getD n 0
  | .opened c s => c ≠ .long ∧ u.clock t = some (a, G.levels u.one + 1) ∧ (u.seen a).lay.1.Busy Γ.σ c s
/-- The senders of a place of this round. All of `O` send, but at places of Top, Low, Band and Release that are not packed. -/
def senders (a : ℕ) (x : G.Spot) : Finset G.H :=
  if u.Holds t a x then
    if x.Packed then u.req.O else
    match x with
    | .plain .two (.top k _) => G.tops u.req.O u.req.S k
    | .plain .long (.low k) => G.lows u.req.O k
    | .plain .long (.band k) => G.bands u.req.O (u.seen a).doubt k
    | .plain .long (.release i) => G.releases u.req.O i
    | _ => u.req.O
  else ∅
/-- The packed places of a ring in this round, over all attempts of the run. -/
def packed (c : Rg) : Finset (Fin G.most × Place Γ.σ c) := {y | u.Holds t y.1 (.plain c y.2) ∧ G.packs c y.2}
/-- The slot of a place, and its bundle and coordinate. -/
def home (c : Rg) (y : Fin G.most × Place Γ.σ c) : G.Sl := (u.seen y.1).home c y.2
def pos (c : Rg) (y : Fin G.most × Place Γ.σ c) : Fin G.room × ℕ := G.pos c (u.packed t c) (u.home c) y
/-- The places of a bundle. A bundle with no place is not sent. -/
def bundle (c : Rg) (n : Fin G.room) : Finset (Fin G.most × Place Γ.σ c) := {y ∈ u.packed t c | (u.pos t c y).1 = n}
/-- `Σ_b θ_b y_{s,b}` over the places `(s, b)` of a bundle in the slot `s`. Positions with no place count as zero. -/
def joined (c : Rg) (n : Fin G.room) (y : Fin G.most → Place Γ.σ c → G.P c) (s : G.Sl) : G.P c :=
  ∑ x ∈ u.bundle t c n with u.home c x = s, G.theta c (u.pos t c x).2 * y x.1 x.2
/-- The check and attempt whose Verdict ends the message of this round. -/
def check : Option (Check × ℕ) :=
  match u.step t with
  | .verdict k a _ => some (k, a)
  | .mark true => if Γ.short u.req then some (.early, 0) else none
  | _ => none
/-- A reply holds the places of its round only. -/
def keep (e : G.Msg) : G.Msg := fun a x => if u.Holds t a x then e a x else 0
/-- The part of a message on the attempt at position `a`. -/
def _root_.ExactSeeds.SlotRuns.Engine.Msg.on (e : G.Msg) (a : ℕ) : G.One := if h : a < G.most then e ⟨a, h⟩ else 0
/-- The reply to this round ends the step. -/
def Ends : Prop :=
  match u.step t with
  | .shift _ => Γ.fast ∨ u.sub = 1
  | .levels .. => u.sub = G.levels u.one
  | _ => True
/-- The reply as the schedule reads it. -/
def said (e : G.Msg) : Reply :=
  let slots {α : Type} [Zero α] (g : Seat Γ.σ → α) : PerSlot α := fun P j => if h : j < Γ.σ.count P then g ⟨P, j, h⟩ else 0
  match u.step t with
  | .top => .tops fun a => Seen.tops { u.seen a with got := e.on a }
  | .shift _ => .shifts fun a => slots fun x => e.on a (.plain .short (.shift x))
  | .mark _ => .marks fun a => slots fun x => e.on a (.plain .two (.mark x))
  | .verdict .. => .pass
  | .low a _ => .low fun k => e.on a (.plain .long (.low k))
  | .band a .. => .band fun k => e.on a (.plain .long (.band k))
  | _ => .tick
/-- The view with the reply `e` and the challenges `ch`, before steps that take no round. -/
def took (e : G.Msg) (ch : ℕ → Bytes × Chal) : G.Sight :=
  { u with
    view := if u.Ends t then u.view ++ [u.said t e] else u.view
    sub := if u.Ends t then 0 else u.sub + 1
    seen := fun a => { u.seen a with got := (u.seen a).got + e.on a, ct := (ch a).1, c := (ch a).2 } }
/-- The steps that take no round: levels with no fold, and the wait for a Verdict that was sent beside Mark. -/
def skips : List Reply :=
  match u.step t with
  | .levels .. => if Γ.fast then [.tick] else []
  | .verdict .early .. => [.pass]
  | _ => []
/-- The replies that the schedule gets in this act. -/
def replies (e : G.Msg) (ch : ℕ → Bytes × Chal) : List Reply :=
  (if u.Ends t then [u.said t e] else []) ++ (u.took t e ch).skips t
/-- The view after the reply `e`, with the digest and the coins that the chain gives. A level takes the coin of its round, and a
ring takes its weights from the newest coins as it sends its first level. A party notes the gate at Low with its slots, and the places in doubt. -/
def next (e : G.Msg) (ch : ℕ → Bytes × Chal) (y : G.Dg × G.Coins) : G.Sight :=
  let v := u.took t e ch
  let v := { v with view := v.view ++ v.skips t, round := u.round + 1, g := y.1, last := fun c => (y.2 c).1 }
  { v with seen := fun a => { v.seen a with
      z := fun c n => if u.level t c = some (a, n) then (y.2 c).2 else (v.seen a).z c n
      wt := fun c => if v.level t c = some (a, 0) then (y.2 c).1 else (v.seen a).wt c
      gate := match v.step t with
        | .low a' g => if a = a' then u.req.gates.getD g default else (v.seen a).gate
        | _ => (v.seen a).gate
      gateAt := match v.step t with
        | .low a' g => if a = a' then u.plan.gates.getD g fun _ => G.base else (v.seen a).gateAt
        | _ => (v.seen a).gateAt
      doubt := match v.step t with
        | .band a' _ D => if a = a' then D else (v.seen a).doubt
        | _ => (v.seen a).doubt } }
/-- The coin of a level of this round meets a node. -/
def Stops (y : G.Coins) : Prop := ∃ c, u.level t c ≠ none ∧ Meets (G.node c) (y c).2
/-- The run goes on after the message of this round. -/
def Goes : Prop := u.step t ≠ .stop ∧ ∀ a, u.step t ≠ .release a
/-- The sharings that some round of the run may read: a wire of a place of one of its attempts, under one of its gates, in the slot
in which this place reads it. A party that holds these sharings as the run starts never stops under (L2). The set may hold more than a
run reads: it takes each gate under each attempt, and the whole key modulo `p` for each part. -/
def Needs (c : Rg) (w : Wire c) (s : G.Sl) : Prop := ∃ a < u.req.attempts.length, ∃ g < u.req.gates.length, ∃ x,
  let y : G.Seen := { u.seen a with gate := u.req.gates.getD g default, gateAt := u.plan.gates.getD g fun _ => G.base }
  y.Touches c x w ∧ y.slot c x c w = s
end Sight
end Engine
end ExactSeeds.SlotRuns
