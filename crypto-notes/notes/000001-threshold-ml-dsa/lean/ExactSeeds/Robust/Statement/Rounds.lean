import ExactSeeds.Robust.Statement.Forms
/-! # The robust form on points: rounds, messages and statements

A step of `Statement.Schedule` takes one or more rounds. This file says which places a round has, how they stand in the elements of a
message, what a party sends, and how its view moves when it takes a reply. All of it reads the request and the replies only. An audit
has the steps of a check: levels and Open if it folds, commit, and reveal.

| step | among `3f` or fewer, with folds | among `3f + 1` |
|-|-|-|
| Top | packed | packed |
| Shift on a side | Fetch, packed, then Shift | Shift of degree three beside Fetch |
| Mark on a side | with one attempt the last may hold the first level modulo `p` | with one attempt the last holds the commit of check 1 |
| levels | the levels, then Open | no round |
| commit, reveal | one round each | the same |
| Low, Band, Release | bare points | the same | -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common
open SeedEngine (Meets)
open RobustTools (Quad Claim basis)
open Shares (Rg Seat Place Product Wire)

/-- Top and Fetch are packed, Shift and Mark are not, and the places modulo `q` are bare. -/
def Packs {σ : Slots} : (c : Rg) → Place σ c → Prop | .two, .top .. | .short, .fetch .. => True | _, _ => False
def Sums {σ : Slots} : (c : Rg) → Place σ c → Prop | .two, .mark _ | .short, .shift _ => True | _, _ => False
/-- The position of the blinds of a check. -/
def position : Check → Fin 4 | .first | .early => 0 | .second => 1 | .third => 2

namespace Engine
variable {Γ : Profile} (G : Engine Γ)
/-- A run with the layouts of its attempts, or an audit. -/
inductive Task | run (r : Request Γ) (l : List G.Lay) | audit (l : List (Refusal Γ))
/-- The view of a party: its task, the replies as the schedule reads them, the round inside the present step, the number of replies, the
newest digest and the one before, the newest weights, and what it holds on each attempt. -/
structure Sight where
  (task : G.Task) (view : List Reply) (sub round : ℕ) (g prev : G.Dg) (last : (c : Rg) → G.Wt c) (seen : ℕ → G.Seen)
variable {G}

namespace Sight
variable (A : Mat) (t : Vec 6 Fq) (u : G.Sight)
/-- The online set. -/
def O : Finset G.H := match u.task with | .run r _ => r.O | .audit l => (l.head?.map (·.req.O)).getD ∅
def full : Bool := 3 * Γ.f + 1 ≤ #u.O
def mode : Mode := match u.task with | .run r _ => if r.attempts.length = 1 then .one else .several | .audit _ => .audit
def au : Bool := u.mode = .audit
/-- `c t₀` for each attempt. -/
def hints (a : ℕ) : Vec 6 ℤ := scale (u.seen a).c (low t)
/-- The present step. -/
def step : Step :=
  match u.task, u.view with
  | .run r _, v => r.step (u.hints t) v
  | .audit _, [] => .levels 0 0
  | .audit _, [_] => .commit .first 0 0
  | .audit _, [_, _] => .reveal .first 0 0
  | .audit _, _ => .stop
/-- The check `k` on the attempt at position `a`, or the audit. -/
def test (k : Check) (a : ℕ) : G.Test :=
  match u.task with
  | .run r _ => ⟨#u.O, u.mode, position k, !u.full ∧ k = .first, fun _ => u.seen a, fun i c x => i = 0 ∧ Covers r.short k c x⟩
  | .audit l => ⟨#u.O, .audit, 3, !u.full, (u.seen ·), fun i c x => ∃ y ∈ l[i.val]?, y.Left c x⟩
/-- The attempt belongs to a run and has no mark on its low part so far. -/
def Active (a : ℕ) : Prop := ∃ r l, u.task = .run r l ∧ a < r.attempts.length ∧ ∀ φ, u.view[2]? = some (.marks φ) → φ a = 0
def levels : ℕ := G.levels #u.O u.mode
/-- The attempt on whose masks a test folds, and the round inside it: 0 beside the last Mark, 1 to `levels` for levels, and `levels + 1` for
Open. -/
def clock : Option (ℕ × ℕ) :=
  match u.step t with
  | .mark true => if u.mode = .one then some (0, 0) else none
  | .levels a _ => some (a, u.sub + 1)
  | _ => none
/-- The test that folds in this round. -/
def folding : G.Test := u.test .first (((u.clock t).map (·.1)).getD 0)
/-- The attempt and the level that this round holds in a ring. All levels end in the round before Open. -/
def level (c : Rg) : Option (ℕ × ℕ) := (u.clock t).bind fun (a, n) =>
  let b := ((u.folding t).blocks c).length
  if (u.folding t).Folds c ∧ u.levels + 1 ≤ n + b ∧ n ≤ u.levels then some (a, n + b - (u.levels + 1)) else none
/-- The places of this round, for the attempt at position `a`. -/
def Holds (a : ℕ) : G.Spot → Prop
  | .plain .two (.top ..) => u.step t = .top ∧ u.Active a
  | .plain .short (.fetch x _) => u.Active a ∧ (u.full ∨ u.sub = 0) ∧ ∃ side, u.step t = .shift side ∧ OnSide side x.1
  | .plain .short (.shift x) => u.Active a ∧ (u.full ∨ u.sub = 1) ∧ ∃ side, u.step t = .shift side ∧ OnSide side x.1
  | .plain .two (.mark x) => u.Active a ∧ ∃ side, u.step t = .mark side ∧ OnSide side x.1
  | .plain .long (.low _) => ∃ g, u.step t = .low a g
  | .plain .long (.band k) => ∃ g D, u.step t = .band a g D ∧ k ∈ D
  | .plain .long (.release _) => u.step t = .release a
  | .level au c n m => au = u.au ∧ u.level t c = some (a, n.val) ∧ m.val + 2 < 2 * ((u.folding t).blocks c).getD n 0
  | .opened au c s => au = u.au ∧ u.clock t = some (a, u.levels + 1) ∧ (u.folding t).Folds c ∧ (u.folding t).Busy c s
/-- The test whose commit ends the message of this round. -/
def check : Option G.Test :=
  match u.step t with
  | .commit k a _ => some (u.test k a)
  | .mark true => if u.full ∧ u.mode = .one then some (u.test .early 0) else none
  | _ => none
def Reveals : Prop := ∃ k a g, u.step t = .reveal k a g

/-! ## Elements -/

/-- The places of a ring in this round that meet a test, over all attempts of the run. -/
def among (c : Rg) (p : Place Γ.σ c → Prop) : Finset (Fin G.most × Place Γ.σ c) := {y | u.Holds t y.1 (.plain c y.2) ∧ p y.2}
def home (c : Rg) (y : Fin G.most × Place Γ.σ c) : G.Sl := (u.seen y.1).home c y.2
/-- The bundle and coordinate of a packed place, on at most `T - 2f` slots, and of an unpacked one. -/
def pos (c : Rg) (y : Fin G.most × Place Γ.σ c) : Fin G.room × ℕ := G.pos c (#u.O - 2 * Γ.f) (u.among t c (Packs c)) (u.home c) y
def line (c : Rg) (y : Fin G.most × Place Γ.σ c) : Fin G.room × ℕ := G.line c (u.among t c (Sums c)) y
/-- The places that an element carries, and the factor of each. Positions with no place count as zero. -/
def places {c : Rg} : G.Elem c → Finset (Fin G.most × Place Γ.σ c)
  | .packed n => {y ∈ u.among t c (Packs c) | (u.pos t c y).1 = n}
  | .summed n => {y ∈ u.among t c (Sums c) | (u.line t c y).1 = n}
  | .bare x => if c = .long then u.among t c (· = x) else ∅
  | _ => ∅
def factor {c : Rg} (y : Fin G.most × Place Γ.σ c) : G.Elem c → G.P c
  | .packed _ => G.theta c (u.pos t c y).2
  | .summed _ => G.theta c (u.line t c y).2
  | _ => 1
/-- The element is sent in this round. -/
def Sends {c : Rg} : G.Elem c → Prop
  | .level n m => ∃ a, u.Holds t a (.level u.au c n m)
  | .opened s => ∃ a, u.Holds t a (.opened u.au c s)
  | e => (u.places t e).Nonempty
/-- The zeros of its word. -/
def zone {c : Rg} : G.Elem c → Finset G.Sl
  | .packed n => G.zone c (#u.O - 2 * Γ.f) (u.among t c (Packs c)) (u.home c) n
  | _ => {0}
/-- The weight of sender `j` on the part of the slot `s`: `I_s(p_j)` if packed, 1 if bare, and else `L_{j,s}`. -/
def weight {c : Rg} (j : G.H) (s : G.Sl) : (e : G.Elem c) → e.P
  | .packed n => basis (G.slots c) (u.zone t (.packed n : G.Elem c)) s ((G.pts c).x j)
  | .bare _ => 1
  | .summed _ => (G.pts c).weight ((G.slots c).a s) u.O j
  | .level .. | .opened _ => (G.ptsK c).weight ((G.slotsK c).a s) u.O j
/-- The word of sender `j` on the store `h`: `w_j` if packed, none if bare, and else `L_{j,1} w_j`. -/
def cover {c : Rg} (j : G.H) (h : G.Store) (e : G.Elem c) : e.P :=
  (match e with | .packed _ => 1 | .bare _ => 0 | e => u.weight t j 0 e) * h.word (u.round + 1 : ℕ) u.g c e u.O (u.zone t e) j
/-- The weighted term of sender `j` on the store `h`. -/
def term {c : Rg} (j : G.H) (h : G.Store) : (e : G.Elem c) → e.P :=
  let x := u.folding t
  let sum (e : G.Elem c) (ω : G.Sl → G.P c) := ∑ y ∈ u.places t e, u.factor t y e * ∑ s, ω s * (u.seen y.1).part A h u.full c y.2 s
  fun
  | .packed n => sum (.packed n) (u.weight t j · (.packed n))
  | .summed n => sum (.summed n) (u.weight t j · (.summed n))
  | .bare y => sum (.bare y) (u.weight t j · (.bare y))
  | .level n m => ∑ s, u.weight t j s (.level n m) * ∑ k ∈ range ((x.blocks c).drop (n + 1)).prod,
      (x.atNode A h c n m s k).1 * (x.atNode A h c n m s k).2 - u.weight t j 0 (.level n m) * h.mask (x.seen 0).tag (.level x.au c n m) 0
  | .opened s => u.weight t j s (.opened s) * (x.folded A h c (x.blocks c).length).X s 0
/-- The message of `j`, on its own store. -/
def message (j : G.H) (h : G.Store) : G.Packet := fun _ e => if u.Sends t e then u.term A t j h e + u.cover t j h e else 0
/-- Its entry `m_j = Σ_s L_{j,s} Σ_i b_i(j) Δ_i(j) + L_{j,1} w_j` in the tally on the test `x`. -/
def entry (x : G.Test) (j : G.H) (h : G.Store) : G.tallies.Entry := fun c =>
  let L (s : G.Sl) := (G.ptsK c).weight ((G.slotsK c).a s) u.O j
  if x.Uses c then
    ∑ s, L s * ∑ i, h.blind ((x.seen 0).tag, x.use) c i s * x.tested A h u.last c i s + L 0 * h.tally u.g c u.O j else 0
/-- The senders, the rings and the blinds of this tally. -/
def frame (x : G.Test) : G.tallies.Frame := ⟨u.O, {c | x.Uses c}, ((x.seen 0).tag, x.use)⟩

/-! ## The next view -/

/-- A reply holds the places of its round only. -/
def keep (e : G.Msg) : G.Msg := fun a x => if u.Holds t a x then e a x else 0
/-- The part of a reply on the attempt at position `a`. -/
def _root_.ExactSeeds.Robust.Engine.Msg.on (e : G.Msg) (a : ℕ) : G.One := if h : a < G.most then e ⟨a, h⟩ else 0
/-- The reply to this round ends the step. -/
def Ends : Prop :=
  match u.step t with
  | .shift _ => u.full ∨ u.sub = 1
  | .levels .. => u.sub = u.levels
  | _ => True
/-- The reply as the schedule reads it. -/
def said (e : G.Msg) : Reply :=
  let slots {α : Type} [Zero α] (g : Seat Γ.σ → α) : PerSlot α := fun P j => if h : j < Γ.σ.count P then g ⟨P, j, h⟩ else 0
  match u.step t with
  | .top => .tops fun a => Seen.tops { u.seen a with got := e.on a }
  | .shift _ => .shifts fun a => slots fun x => e.on a (.plain .short (.shift x))
  | .mark _ => .marks fun a => slots fun x => e.on a (.plain .two (.mark x))
  | .reveal .. => .pass
  | .low a _ => .low fun k => e.on a (.plain .long (.low k))
  | .band a .. => .band fun k => e.on a (.plain .long (.band k))
  | _ => .tick
/-- The view with the reply `e` and, in a run, the challenges `ch`, before a step that takes no round. -/
def took (e : G.Msg) (ch : ℕ → Bytes × Chal) : G.Sight :=
  { u with
    view := if u.Ends t then u.view ++ [u.said t e] else u.view
    sub := if u.Ends t then 0 else u.sub + 1
    seen := fun a => let s := u.seen a; let c := if u.au then (s.ct, s.c) else ch a
      { s with got := s.got + e.on a, ct := c.1, c := c.2 } }
/-- Levels with no fold take no round. -/
def skips : List Reply := if (∃ a g, u.step t = .levels a g) ∧ ∀ c, ¬ (u.folding t).Folds c then [.tick] else []
/-- The replies that the schedule gets in this act. -/
def replies (e : G.Msg) (ch : ℕ → Bytes × Chal) : List Reply := (if u.Ends t then [u.said t e] else []) ++ (u.took t e ch).skips t
/-- The view with the digest and the weights `y`. A ring takes its weights as it sends its first level. A party notes the gate at Low, and
the places in doubt. -/
def arm (y : G.Dg × G.Coins) : G.Sight :=
  let v := { u with view := u.view ++ u.skips t, prev := u.g, g := y.1, last := fun c => (y.2 c).1 }
  { v with seen := fun a => { v.seen a with
      wt := fun c => if v.level t c = some (a, 0) then (y.2 c).1 else (v.seen a).wt c
      gate := match v.step t, v.task with
        | .low a' g, .run r _ => if a = a' then r.gates.getD g default else (v.seen a).gate
        | _, _ => (v.seen a).gate
      doubt := match v.step t with
        | .band a' _ D => if a = a' then D else (v.seen a).doubt
        | _ => (v.seen a).doubt } }
/-- The view after the reply `e`, with the answer `y` of the chain. A level takes the coin of its round. -/
def next (e : G.Msg) (ch : ℕ → Bytes × Chal) (y : G.Dg × G.Coins) : G.Sight :=
  let v := u.took t e ch
  arm t { v with
    round := u.round + 1
    seen := fun a => { v.seen a with z := fun c n => if u.level t c = some (a, n) then (y.2 c).2 else (v.seen a).z c n } } y
/-- The coin of a level of this round meets a node. -/
def Stops (y : G.Coins) : Prop := ∃ c, u.level t c ≠ none ∧ Meets (G.node c) (y c).2
/-- The task stays open after this round. -/
def Goes : Prop := u.step t ≠ .stop ∧ ∀ a, u.step t ≠ .release a

/-! ## Rows of an account -/

/-- The inner forms that the row of an element or, at `none`, of the entry takes as inputs: `ψ_h` in a Shift of degree three, and the parts
of a tested wire of degree two. -/
def needs (c : Rg) : Option (G.Elem c) → List ((Fin G.most × Place Γ.σ c) ⊕ G.Sl)
  | some e => if u.full then (u.places t e).toList.flatMap fun y =>
      (List.range (Seen.count c y.2)).filterMap fun n => (Seen.inner c y.2 n).map fun x => .inl (y.1, x) else []
  | none => if c ≠ .long ∧ ∃ x ∈ u.check t, x.Uses c ∧ ¬ x.Folds c then univ.toList.map .inr else []
def innerForm (c : Rg) : (Fin G.most × Place Γ.σ c) ⊕ G.Sl → Quad G.Store (G.K c)
  | .inl y => ⟨(u.seen y.1).prods id c y.2 1 fun _ => none, 0⟩
  | .inr s => ((u.check t).map fun x => x.summed A u.last c s).getD ⟨[], 0⟩
variable {η : Type} (get : η → G.Store) {c : Rg} (wire : (Fin G.most × Place Γ.σ c) ⊕ G.Sl → η → G.K c) (j : G.H)
/-- The row of an element: the form on the points of `j`, plus its word, less the message `m`. -/
def row (m : G.Packet) (e : G.Elem c) : Quad η (G.K c) :=
  let x := u.folding t
  let sum (ω : G.Sl → G.P c) : Quad η (G.K c) :=
    ⟨(u.places t e).toList.flatMap fun y => (u.seen y.1).prods get c y.2 (G.emb c (u.factor t y e * ω (u.home c y)))
        fun z => if u.full then some (wire (.inl (y.1, z))) else none,
      fun v => G.emb c (∑ y ∈ u.places t e, u.factor t y e * ∑ s, ω s * (u.seen y.1).less A (get v) c y.2 0 s)⟩
  let q : Quad η (G.K c) := match e with
    | .packed n => sum (u.weight t j · (.packed n))
    | .summed n => sum (u.weight t j · (.summed n))
    | .bare y => sum (u.weight t j · (.bare y))
    | .level n m => ⟨univ.toList.flatMap fun s => (List.range ((x.blocks c).drop (n + 1)).prod).map fun k =>
          (fun v => u.weight t j s (.level n m) * (x.atNode A (get v) c n m s k).1, fun v => (x.atNode A (get v) c n m s k).2),
        fun v => -u.weight t j 0 (.level n m) * (get v).mask (x.seen 0).tag (.level x.au c n m) 0⟩
    | .opened s => ⟨[], fun v => u.term A t j (get v) (.opened s)⟩
  ⟨q.prods, fun v => q.rest v + e.emb (u.cover t j (get v) e - m c e)⟩
/-- The row of the entry `m` in the tally on the test `x`. -/
def entryRow (x : G.Test) (m : G.tallies.Entry) : Quad η (G.K c) :=
  let L (s : G.Sl) := (G.ptsK c).weight ((G.slotsK c).a s) u.O j
  ⟨univ.toList.map fun p : Option G.Sl × G.Sl => (fun v => L p.2 * (get v).blind ((x.seen 0).tag, x.use) c p.1 p.2,
      if p.1 = none ∧ .inr p.2 ∈ u.needs t c none then wire (.inr p.2) else fun v => x.tested A (get v) u.last c p.1 p.2),
    fun v => L 0 * (get v).tally u.g c u.O j - m c⟩
end Sight
end Engine
end ExactSeeds.Robust
