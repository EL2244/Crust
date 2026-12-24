import MoulinUnaided.Whole.CrsGame
import MoulinUnaided.Whole.Parts.Marks
import MoulinUnaided.Whole.Parts.Place
import MoulinUnaided.Whole.Parts.Rules
/-! # Splitting the flat game by the place of the first honest party

This module splits the game `flat` into lines. A key belongs to line x if the first honest party (i_0) of its first
committee stands at place x. In the strict game, key generation starts only on committees whose first honest party stands at a place in a
given set. The set holds at most 127 places, all below 127, so these lines hold all keys. For each line, the module
builds an adversary against that line from an adversary against `flat`. It then states a claim, with no proof here,
for unforgeability and for secrecy of shares. The claim says that the chance of a win in the strict game `flat` is at
most the sum over the lines of the chances of a win in each line. The claim needs a valid setup and a given idle start
in each line. -/
open Moulin.Engine MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Marking MoulinUnaided.Whole.Parts MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Act Move)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.CrsLayer (upper marks)
open MoulinUnaided.Whole.Marking (Whole Marks rank onClaim onLeak)
open MoulinUnaided.Whole.Committees.OneWorld (spot)
open _root_.Common (Layer Game Nothing onBelow)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α : Type}

/-- All places except `x`, as a set of places below 256. -/
def but (x : Fin 128) : Finset (Fin 256) := univ.erase (x.castLE (by decide))
/-- The places at which the first honest party of a key generation may stand: `val + 1` of them, and none past 126. -/
structure _root_.MoulinUnaided.Whole.Places where
  (val : ℕ) (isLt : val < 127) (set : Finset (Fin 128)) (card : #set = val + 1) (low : ∀ x ∈ set, x.val < 127)
/-- The places 0 to `l`, which serve each committee with at most `l` corrupt parties. -/
def _root_.MoulinUnaided.Whole.Places.upTo (l : Fin 127) : Places := ⟨l, l.2, {x | x.val ≤ l}, by
  have := l.2
  rw [← card_range (l.val + 1)]
  refine card_bij (fun x _ => x.val) (fun x hx => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)) (fun _ _ _ _ e => Fin.ext e)
    fun n hn => ⟨⟨n, by have := mem_range.1 hn; omega⟩, mem_filter.2 ⟨mem_univ _, Nat.le_of_lt_succ (mem_range.1 hn)⟩, rfl⟩,
  fun x hx => (mem_filter.1 hx).2.trans_lt l.2⟩
theorem _root_.MoulinUnaided.Whole.Places.some (l : Places) : l.set.Nonempty := card_pos.1 (l.card ▸ Nat.succ_pos _)
theorem _root_.MoulinUnaided.Whole.Places.any_mem (l : Places) : l.some.choose ∈ l.set := l.some.choose_spec
variable (l : Places) (nb : ℕ) (last : α → State G → X Bool)
/-- The first honest party of the committee `ρ` stands at one of the places. -/
def Early (G : Box.Setup) (ρ : ℕ) : Prop := Committees.OneWorld.spot G ρ ∈ l.set
/-- The whole game, in which key generation starts only on committees whose first honest party stands at a place in `l`.
This holds if `strict` is set, which also asks `Marking.Whole` of the number of a stored share. With `strict` unset, neither test is made. -/
abbrev flat (strict : Bool) := CrsLayer.Any.entire strict DigestLayer.sidOf (fun no => (recOf no).run) Marking.Whole (Early l G)
  (ProtocolLayer.bound true last) (rules G nb)
abbrev line (x : Fin 128) := ProtocolLayer.game (but x) last (rules G nb)
/-- The calls that the adversary can make to the game. -/
abbrev Ask (G : Box.Setup) := Act (upper (ProtocolLayer.face G))
/-- The places, as the lines of the proof. -/
def lines : Finset (Fin 128) := l.set

variable (m : Marks G)
/-- Gives the side of task `t`, where true means line `x`, and gives `t` with its stored share renumbered for that side. A
key generation goes to line `x` exactly when the first honest party of its committee stands at place `x`. A batch or a
resharing goes to the side of the run that wrote its stored share. -/
def aim (x : Fin 128) (t : Moulin.Engine.Task (eng G)) : Bool × Moulin.Engine.Task (eng G) := match t.kind with
  | .make ρ => (Committees.OneWorld.spot G ρ = x, t)
  | .batch P home no K => (m.sides.getD (recOf no).run false, ⟨.batch P home (m.number no) K⟩)
  | .hand P home no ρ => (m.sides.getD (recOf no).run false, ⟨.hand P home (m.number no) ρ⟩)
/-- Task `t` passes the checks of the marks `m`, and a key generation in `t` is on a committee whose first honest party
stands at a place in `l`. -/
def Admits (t : Moulin.Engine.Task (eng G)) : Prop := m.Holds t ∧ ∀ ρ, t.kind = .make ρ → Early l G ρ

/-- Programs whose calls each go to one of two sides, true or false, and receive the reply of that call. -/
abbrev Both (G : Box.Setup) := Prog (Bool × Ask G) fun y => LatticeCommit.Reply y.2
/-- Sends the call `y` to side `s`. -/
def send (s : Bool) (y : Ask G) : Both G (LatticeCommit.Reply y) := call (R := fun y : Bool × Ask G => LatticeCommit.Reply y.2) (s, y)
/-- Wraps the outer call `y`, with the proof `h` that it is outer, as a call of the adversary interface. -/
abbrev up (y : Box.Call G) (h : Outer y) : Ask G := .move (.base (.inl (.up ⟨y, h⟩)))
/-- Reads the public view of side `s`. It gives empty lists when that side does not answer. -/
def view (s : Bool) : Both G (Call.look : Box.Call G).Reply :=
  (fun r => r.1.elim (fun _ _ => [], [], []) (·.1.1)) <$> send s (up .look trivial)
variable (idle : Box.Party G × Moulin.Engine.Task (eng G)) (x : Fin 128)
/-- Sends the call `y` of session `r` to side `s`, then reads the view of that side. It logs the view in the marks `m`,
and `relay` marks a relayed call. -/
def after (s : Bool) (r : ℕ) (relay : Bool) (y : Ask G) : Both G (LatticeCommit.Reply y × Marks G) := do
  let o ← send s y; let v ← view s
  pure (o, m.logged s r relay v.2.2)
/-- Sends each call `y` to its side and updates the marks `m`. A start goes to the side of its task only if `Admits` holds
and the cap on starts that satisfy `isFirstHonest` holds. When that start succeeds, the other side receives the start
`idle`. Replies and audits go to the side of their run. A final check goes to the side of its run, but it is refused
once the passed final checks of its kind of task have reached their cap. Network calls and relayed calls go to the side of their run. Online rounds go to the
side of their signing request. Attempts count only at the first honest party of a run, and a signing request there is refused if its attempts would bring the total past N. A call that
reads the view goes to both sides, and the two replies are merged by the marks. All other calls go to side true. -/
def route : (y : Ask G) → Marks G → Both G (LatticeCommit.Reply y × Marks G)
  | .move (.start j t), m => let a := aim m x t
    if Admits l m t ∧ (isFirstHonest j t → m.runs.countP (fun y => isFirstHonest y.2.1 y.2.2) < G.coins) then do
      let o ← send a.1 (.move (.start j a.2))
      if o.1.isSome then (fun _ => (o, { m with runs := m.runs ++ [(a.1, j, t)] })) <$> send (!a.1) (.move (.start idle.1 idle.2))
      else pure (o, m)
    else pure ((none, []), m)
  | .move (.reply c r held off), m => (·, m) <$> send (m.runs[c]?.elim false (·.1)) (.move (.reply c r held off))
  | .move (.audit c), m => (·, m) <$> send (m.runs[c]?.elim false (·.1)) (.move (.audit c))
  | .move (.pass c v), m => m.runs[c]?.elim (pure ((none, []), m)) fun y => if m.Full y.2.2 then pure ((none, []), m) else
      (fun o => (o, if o.1.isSome then m.pass y.1 y.2.2 else m)) <$> send y.1 (.move (.pass c v))
  | .move .look, m => do
    let a ← send true (.move .look); let b ← send false (.move .look)
    pure ((m.runs.zipIdx.filterMap fun y => (if y.1.1 then a.1 else b.1)[y.2]?.map fun z => (z.1, (y.1.2.2, z.2.1.2), z.2.2), []), m)
  | .move (.base (.inl (.up ⟨.look, _⟩))), m => do
    let a ← view true; let b ← view false; let v (s : Bool) := if s then a else b
    pure ((some (((fun r => (v (m.sides.getD r false)).1 (rank m.sides r), m.waves.zipIdx.filterMap fun y =>
      (v y.1.1).2.1[rank (m.waves.map (·.1)) y.2]?.map fun z => (z.1, y.1.2, z.2.2), m.tags), none), []), []), m)
  | .move (.base (.inl (.up ⟨.net r j y, h⟩))), m => let s := m.sides.getD r false
    let attempts := match y with | .request ts _ => some (if ∃ g ∈ m.gates[r]?, lead g.task.old = some j then #ts else 0) | _ => none
    if ∃ n ∈ attempts, G.N < m.met + n then pure ((some ((none, none), []), []), m) else
      (fun o => (o.1, if o.1.1.any (·.1.1.isSome) then attempts.elim o.2 fun n =>
        { o.2 with waves := o.2.waves ++ [(s, r)], met := o.2.met + n } else o.2)) <$> after m s r false (up (.net (rank m.sides r) j y) h)
  | .move (.base (.inl (.up ⟨.relay r j L, h⟩))), m => after m (m.sides.getD r false) r true (up (.relay (rank m.sides r) j L) h)
  | .move (.base (.inl (.up ⟨.turn c y, h⟩))), m => let w := m.waves.getD c (false, 0)
    after m w.1 w.2 false (up (.turn (rank (m.waves.map (·.1)) c) y) h)
  | y, m => (·, m) <$> send true y
/-- Answers the oracle calls of `flat` with calls of the adversary interface. A missing answer is sampled from the
distribution of the oracle, or uniformly for block calls. -/
def ask : (z : (flat l nb last false).Z) → Prog (Ask G) LatticeCommit.Reply ((flat l nb last false).V z)
  | .inl z => .ask (up (.ora z) trivial) fun r => r.1.elim (sample (Moulin.Proof.Box.Ora.law z)) (pure ·.1.1)
  | .inr (.inl p) => call (Act.oracle p)
  | .inr (.inr s) => .ask (.move (.base (.inr s))) fun r => r.1.elim (sample (unif CrsLayer.Block)) pure
/-- The adversary against line `x`, built from an adversary against `flat`. It forwards calls for side true to line `x`
and simulates side false with its own copy of `flat`. It keeps marks in its state. `name` renumbers the output by the
ranks of stored shares in the marks. -/
def apart (name : (ℕ → ℕ) → α → α) : Layer Unit (LatticeCommit.Reply (F := upper (ProtocolLayer.face G))) α Unit (LatticeCommit.Reply (F := upper (ProtocolLayer.face G))) α where
  σ := Marks G × (flat l nb last false).σ
  Z := Empty
  V := Nothing
  ν z := z.elim
  first _ := pure ((), ⟨[], [], [], [], [], 0⟩, (.empty, ⟨[], [], [], []⟩, ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), none, fun _ => none, false), ())
  host y s := (fun r => (r.1.1, r.1.2, r.2)) <$> (route l idle x y s.1).serve (fun
    | (true, q), t => (·, t) <$> call (Sum.inl q)
    | (false, q), t => ((flat l nb last false).host q t).via fun
      | .inl e => e.elim
      | .inr z => (ask l nb last z).via fun q => call (Sum.inl q)) s.2
  last a s := pure (name (rank s.1.recs) a)

/-- An honest party other than the first starts a key generation on a committee whose first honest party stands at the
place `x`. -/
def Idle (x : Fin 128) (i : Box.Party G × Moulin.Engine.Task (eng G)) : Prop :=
  i.2.Ok ∧ ∃ ρ, i.2.kind = .make ρ ∧ Committees.OneWorld.spot G ρ = x ∧ i.1 ∈ G.on ρ \ G.C ∧ lead (G.on ρ) ≠ some i.1
def Costs (idle : Fin 128 → Box.Party G × Moulin.Engine.Task (eng G)) (name : (ℕ → ℕ) → α → α) : Prop := ∀ B,
  (flat l nb last true).chance B ≤ ∑ x ∈ lines l, (line nb last x).chance ((apart l nb last (idle x) x name).run B)
def Splits : Prop := ∀ (G : Box.Setup) l nb idle, G.Ok → (∀ x ∈ lines l, Idle x (idle x)) →
  Costs l nb (verdict (G := G) Unmet) idle onClaim ∧ Costs l nb (verdict (G := G) Unsigned) idle onClaim ∧
  Costs l nb (leaked (G := G)) idle onLeak
def Passing : Prop := ∀ (G : Box.Setup) (α : Type) l nb (last : α → State G → X Bool) idle x name,
  let L := apart l nb last idle x name; let o := marks (F := ProtocolLayer.face G) Join.Ask.isOra
  (∃ ans, L.Reads o o (fun _ => ()) ans id) ∧ L.Steps o (Sum.elim o fun _ => true) (fun _ => True) 4096 ∧
  L.Steps o (onBelow (!o ·)) (fun _ => True) 2
end MoulinUnaided.Whole.Lines
