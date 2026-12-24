import Refine.Yedoma.Statement.Laws
import Refine.Yedoma.Statement.Adders
import Refine.Yedoma.Statement.Profile
import Rust.YedomaEngine.Funs.Gates
import Rust.YedomaEngine.Funs.Sealed
/-! # A program of the engine with its panels

The circuits run on the engine through this state. All preparers send kept places, and panels in turn or the guards open vectors. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms)
open _root_.seed_engine.program (Wire Public Picks Parties)
variable [X : Engine]

/-- The program, the preparers, the size and turn of panels, the fixed lists, the present slot and the number of slots, the runs of
lanes that cover w₁, for each digit of w₁ so far its run s in slot s (a run past the last slot in the slot of the call), and the guards that send short openings, or the empty set. -/
structure Builder where
  program : X.Program
  preparers : U32
  (narrow turn : ℕ)
  lists : List (Picks × List ℕ)
  (slot slots : ℕ)
  runs : List (ℕ × ℕ)
  tops : List (List Wire)
  guards : U32

namespace Builder
def of (b : gates.Builder) : Builder := ⟨b.program, b.preparers, b.narrow.val, b.turn.val, b.lists.val.map fun x => (x.1, nats x.2.val),
  b.slot.val, b.slots.val, b.runs.val.map fun x => (x.1.val, x.2.val), columnsOf b.tops.val, b.guards⟩
abbrev Makes := Does Builder
/-- A call on the program. -/
def on {α : Type} (x : Build.Makes α) : Makes α := fun b => (x b.program).map fun a => (a.1, { b with program := a.2 })
/-- The state on a program c that the caller has begun. -/
def upon (c : X.Program) (U : U32) (f slots : ℕ) : Builder := ⟨c, U, if 1 < slots then card U else f + 1, 0, [], 0, slots, [], [], 0#u32⟩
/-- An empty program, in which residues follow the slot. -/
def new (t : keys.Terms) (p : Parties) : Option Builder := do
  let (_, c) ← Build.follow (← Build.new t p)
  pure (upon c p.preparers t.f.val t.slots.val)
/-- Under a sealed profile the program names its guards. On one slot they send short openings. -/
def guard (p : Profile) (U : U32) : Makes Unit :=
  if p.Sealed then do
    on (Build.guard U (p.seals = .Lean))
    modify ({ · with guards := if p.slots = 1 then U else 0#u32 })
  else pure ()
/-- The empty program of a batch among the preparers U under the profile p, with these guards. -/
def begin (p : Profile) (t : keys.Terms) (U guards : U32) : Option Builder := do
  (·.2) <$> guard p guards (← new t (p.parties U guards))
def turnTo (s : ℕ) : Makes Unit := do
  on (Build.turnTo s)
  modify ({ · with slot := s })
/-- A list of lanes that the program fixes. -/
def fixed (l : List ℕ) : Makes Picks := do
  let p ← on (Build.picks l.length 0)
  need ((← get).lists.length < lanes)
  modify fun b => { b with lists := b.lists ++ [(p, l)] }
  pure p
/-- The next panel in turn. -/
def nextPanel : Makes U32 := do
  let b ← get
  need (0 < card b.preparers ∧ b.turn < 2 ^ 30 ∧ b.narrow ≤ 32)
  set { b with turn := b.turn + b.narrow }
  pure (panel b.preparers b.turn b.narrow)
/-- The lanes of a run. -/
def cut (run : ℕ × ℕ) (a : Wire) : Makes Wire := do
  if run.2 = (← on (Build.count a)) then pure a else on (Build.concat [(a, run)])
/-- Keeps a form on run s. It gives the vector in the present slot and the one in slot s, or the first one twice if s is the present slot or lies past the last slot. -/
def keepRun (l : List (Wire × Wire)) (a : Option Wire) (run : ℕ × ℕ) (s : ℕ) : Makes (Wire × Wire) := do
  let l ← l.mapM fun p => do pure (← cut run p.1, ← cut run p.2)
  let a ← a.mapM (cut run)
  let b ← get
  if s = b.slot ∨ b.slots ≤ s then (fun w => (w, w)) <$> on (Build.keep l a b.preparers) else do
    need (s < 32)
    let both ← on (Build.keepIn l a b.preparers (word32 (2 ^ s)))
    pure (← entry both 0, ← entry both (both.length - 1))
/-- A digit of w₁, run by run. -/
def keepTop (l : List (Wire × Wire)) (a : Option Wire) : Makes Wire := do
  let all ← (← get).runs.zipIdx.mapM fun x => do
    let (first, last) ← keepRun l a x.1 x.2
    on (Build.output last)
    pure ((first, 0, x.1.2), last)
  need ((← get).tops.length < lanes)
  modify fun b => { b with tops := b.tops ++ [all.map (·.2)] }
  match all with
  | [x] => pure x.1.1
  | _ => on (Build.concat (all.map (·.1)))
/-- The senders of an opening: the next panel, or the guards if it has at most 64 narrow² bits. The panel counts in both cases. -/
def senders (a : Wire) : Makes U32 := do
  let U ← nextPanel
  let b ← get
  if b.guards = 0#u32 then pure U else do pure (if (← on (Build.count a)) ≤ 64 * b.narrow * b.narrow then b.guards else U)
def «open» (a : Wire) (after : ℕ) : Makes Public := do on (Build.open [] (some a) (← senders a) after)
/-- The calls of the circuits. -/
def gates : Gates Builder Wire Public where
  count w b := (Build.count w b.program).map (·.1)
  ready w b := (Build.ready w b.program).map (·.1)
  xor a b := on (Build.xor a b)
  not a := on (Build.not a)
  and a p := on (Build.and a p)
  zeros n := on (Build.zeros n)
  concat l := on (Build.concat l)
  keep l a := do on (Build.keep l a (← get).preparers)
  keepTop := keepTop
  dot a b z := do on (Build.keepDot a b z (← get).preparers 0)
  «open» := «open»
end Builder

/-- The state of the code is b. -/
abbrev IsBuilder (c : gates.Builder) (b : Builder) : Prop := Builder.of c = b

/-- **The code follows these steps.** -/
def BuilderFollows : Prop := Refine.SeedEngine.Words64 → ∀ [Engine],
  Tracks gates.Builder.Insts.YedomaGatesGatesWirePublic Builder.gates IsBuilder ∧
  (∀ t p, t.f.val < 32 → Tells (gates.Builder.new t p) (Builder.new t p) IsBuilder) ∧ ∀ c : gates.Builder,
    (∀ p U, Moves (sealed.Profile.guard p c U) (Builder.guard (.of p) U (.of c)) IsBuilder) ∧
    (∀ s : Usize, Moves (gates.Builder.turn_to c s) (Builder.turnTo s.val (.of c)) IsBuilder) ∧
    (∀ l : alloc.vec.Vec U32, Follows (gates.Builder.fixed c l) (Builder.fixed (nats l.val) (.of c)) Eq IsBuilder)

/-! ## The reading in the clear -/
/-- A program with its net, the results of keepTop since its list was last emptied, and its size. -/
structure Built where (state : Builder) (net : Net) (tops : List Wire) (size : ℕ)
/-- n' holds all that n holds. Only the mark of an output may change. -/
def Net.Within (n n' : Net) : Prop := n'.terms = n.terms ∧ n'.parties = n.parties ∧ (n'.run, n'.guards) = (n.run, n.guards) ∧ n.last ≤ n'.last ∧
  (∀ w, ∀ x ∈ n.node w, ∃ o, n'.node w = some { x with output := o } ∧ (x.output → o)) ∧ (∀ p, ∀ x ∈ n.shown p, n'.shown p = some x) ∧
  (∀ p, ∀ x ∈ n.sum p, n'.sum p = some x) ∧ (∀ t, ∀ x ∈ n.tie t, n'.tie t = some x) ∧ (∀ e, ∀ x ∈ n.early e, n'.early e = some x) ∧
  ∀ c, ∀ x ∈ n.check c, n'.check c = some x
/-- w is a vector of n bits that stands by the last round so far. -/
def Net.Bits (n : Net) (w : Wire) (c : ℕ) : Prop := ∃ x ∈ n.node w, x.ring = .Bit ∧ x.count = c ∧ c < lanes ∧ x.ready ≤ n.last
/-- The runs cover the first n lanes in order. -/
def Tile : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], a, n => a = n
  | x :: rest, a, n => x.1 = a ∧ Tile rest (a + x.2) n
/-- The vectors l are kept outputs that hold the runs of w. -/
def Built.Cuts (u : Built) (V : Values) (w : Wire) (l : List Wire) : Prop := List.Forall₂ (fun y run =>
  (∃ x ∈ u.net.node y, x.made = .kept ∧ x.output) ∧ u.net.Bits y run.2 ∧ (V.Agree u.net → ∀ i < run.2, V.bit y i = V.bit w (run.1 + i)))
  l u.state.runs
/-- The vectors whose lanes a rule counts, and the nets in which these exist. -/
def Rule.counted : Rule → List Wire
  | .pick l _ => l
  | .dot a b .. => [a.wire, b.wire]
  | .early left a b .. => [left.wire, a.wire, b.wire]
  | _ => []
def Net.Closed (n : Net) : Prop :=
  (∀ w, ∀ x ∈ n.node w, ∀ a ∈ x.rule.counted, n.Has a) ∧ ∀ p, ∀ x ∈ n.shown p, ∀ a ∈ x.rule.counted, n.Has a
/-- The bounds that keep all numbers under their caps, and the fixed lists. -/
structure Built.Sound (u : Built) : Prop where
  sets : u.state.preparers = u.net.parties.preparers ∧ 0 < card u.state.preparers ∧ u.state.narrow ≤ 32 ∧
    u.state.slots ≤ u.net.terms.slots.val ∧ u.state.slots ≤ 32
  small : (64 * u.net.calls ≤ u.size ∧ u.size ≤ room) ∧ u.net.last ≤ 8 * u.net.calls ∧ u.state.turn ≤ 32 * u.net.calls ∧ u.state.lists.length ≤ u.net.calls ∧
    u.state.tops.length ≤ u.net.calls
  closed : u.net.Closed
  lists : ∀ x ∈ u.state.lists, u.net.shown x.1 = some ⟨.Residue, x.2.length, 0, false, .free⟩ ∧ Play.Fit32 x.2
/-- The reading of a program on the engine, under the values V. -/
def reading (E : Sight) (V : Values) : Reading Builder Wire Public where
  World := Built
  Holds b u := u.state = b ∧ E.Sees b.program u.net u.size ∧ u.Sound ∧ List.Forall₂ (u.Cuts V) u.tops b.tops
  Has u := u.net.Bits
  Shows u p c := ∃ x ∈ u.net.shown p, x.ring = .Bit ∧ x.count = c ∧ c < lanes ∧ x.reply ∧ x.ready ≤ u.net.last ∧ 0 < x.ready
  room u := room - u.size
  Agrees u := V.Agree u.net
  val := V.bit
  shown := V.shownBit
  Keeps u u' := u.net.Within u'.net ∧ u.state.lists <+: u'.state.lists ∧ u'.state.runs = u.state.runs ∧ u'.state.narrow = u.state.narrow ∧
    u.net.calls ≤ u'.net.calls
  Tops u c := Tile u.state.runs 0 c ∧ u.state.runs.length ≤ 16
  tops := (·.tops)

/-- **Under the laws, the circuits run on the engine**, and their vectors hold their values on true replies. -/
def BuilderClear : Prop := ∀ [Engine] E V, Builds E → Clear Builder.gates (reading E V)

/-- **The other steps start or keep the reading**: an empty program, the same with the guards of a profile, a turn, a fixed list, an open place after a round up to the last one, and a change
of runs or of the list of tops. -/
def BuilderKeeps : Prop := ∀ [Engine] E V, Begins E → let R := reading E V
  (∀ t p, Refine.SeedEngine.Valid t → t.slots.val = 1 ∨ p.folds = false → 0 < card p.preparers →
    ∃ b ∈ Builder.new t p, R.Holds b ⟨b, (Net.empty t p false).tick, [], 64⟩ ∧ b.lists = [] ∧ b.runs = [] ∧ b.tops = []) ∧
  (∀ (p : Profile) t U G, p.Valid → p.Fits t → 0 < card U → ∃ b ∈ Builder.begin p t U G, ∃ u, R.Holds b u ∧ u.net.terms = t ∧
    u.net.parties = p.parties U G ∧ (u.net.run, u.net.guards) = (false, p.guarding G) ∧ u.tops = [] ∧ u.size ≤ 128) ∧ ∀ u : Built,
    (∀ s < u.net.terms.slots.val, R.Gives 64 u (Builder.turnTo s) fun _ u' => u'.net = u.net.tick) ∧
    (∀ l, Play.Fit32 l → R.Gives 64 u (Builder.fixed l) fun p u' => (p, l) ∈ u'.state.lists) ∧
    (∀ a n r, R.Has u a n → r ≤ u.net.last → R.Gives (64 + (2 * (n + 1) + n / 64)) u (Builder.open a r) fun p u' => R.Opens u' p n (V.bit a) ∧
      ∃ x ∈ u'.net.shown p, x.ready = max (u.net.ready [a]) r + 1) ∧
    ∀ runs, R.Holds u.state u → R.Holds { u.state with runs, tops := [] } ⟨{ u.state with runs, tops := [] }, u.net, [], u.size⟩

end Refine.Yedoma
