import ExactSeeds.Robust.Proof.Join.UsableFade
import ExactSeeds.Robust.Proof.Join.RulesActs
import ExactSeeds.Robust.Proof.SumsReadsView
/-! # What the two sides of an act of a run share -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs
open Classical Finset Function Common Setup
open Shares (Rg Place Wire)
open Protocol (topsIn)

/-! ## Views and stores -/

section Views
variable {Γ : Profile} {G : Engine Γ} (φ : ℕ → ℕ)
/-- A store read under the numbers `φ`. -/
def pulled (h : G.Store) : G.Store := { h with wire := fun c w t => h.wire c (onWire φ c w) t }
/-- The two views are equal but for names. -/
structure Like (u u' : G.Sight) : Prop where
  task : u'.task = onTask φ u.task
  view : u'.view = u.view
  sub : u'.sub = u.sub
  round : u'.round = u.round
  g : u'.g = u.g
  prev : u'.prev = u.prev
  last : u'.last = u.last
  seen : ∀ a, nameless (u'.seen a) = nameless (u.seen a)
/-- The gate of the attempt at position `b` of the request stands at a position in the slot of this attempt, and has its name on both sides. -/
def GateOf (r : Request Γ) (b : ℕ) (s s' : G.Seen) : Prop :=
  ∃ g < r.gates.length, s.gate = r.gates.getD g default ∧ r.gateSlot g = r.slot b ∧ s'.gate = onName φ s.gate
/-- The two stores agree on all that a run on the request, or an audit after it, reads. -/
structure Shared (m : G.Mem noRule) (h h' : G.Store) (r : Request Γ) (l : List G.Lay) : Prop where
  gates : r.gates ≠ []
  wires : ∀ c w t, Needs r (m.first r l (Classical.arbitrary _)) c w t → h'.wire c (onWire φ c w) t = h.wire c w t
  key : ∀ c w, Shares.Wire.batch c w = none → h'.wire c w = h.wire c w
  labels : ∀ x ∈ r.attempts, h'.mask (m.tag x) = h.mask (m.tag x) ∧ ∀ e, h'.blind (m.tag x, e) = h.blind (m.tag x, e)
  words : h'.word = h.word ∧ h'.tally = h.tally
/-- They do so for the attempt that left the refusal, under its layout and slot. -/
def Served (m : G.Mem noRule) (h h' : G.Store) (y : Refusal Γ) (s : G.Seen) : Prop := y.a < y.req.attempts.length ∧
  ∃ l, Shared φ m h h' y.req l ∧ s.lay = l.getD y.a (Classical.arbitrary _) ∧ s.slot = y.req.slot y.a
/-- They do so for all attempts of the view. -/
structure Fed (m : G.Mem noRule) (h h' : G.Store) (u : G.Sight) : Prop where
  run : ∀ r l, u.task = .run r l → Shared φ m h h' r l
  audit : ∀ ys, u.task = .audit ys → ∀ (a : ℕ) y, ys[a]? = some y → Served φ m h h' y (u.seen a)
/-- Two entries that wait for an audit. -/
def Entries (m : G.Mem noRule) (y y' : Refusal Γ × G.Dg × G.Seen) : Prop :=
  y'.1 = onRefusal φ y.1 ∧ y'.2.1 = y.2.1 ∧ Seens φ m y.1.req y.1.name y.2.2 y'.2.2
end Views

/-! ## Rules -/

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (φ : ℕ → ℕ)
/-- The data of paths of views. -/
abbrev walk (f : G.Fits) : Robust.Proof.Setup := ⟨H, Γ, G, noRule, 0, a, s, f⟩

section Rules
variable (reqs : List (BatchReq Γ.N)) (i : G.H)
/-- The memory `p` of party `i` stands beside the state `st`. -/
structure RunReady (p : Local Γ) (st : Robust.State Γ (Held ρ)) : Prop where
  minds : Minds φ reqs.length p (st.party i)
  stands : Stands φ reqs st
  quiet : ∀ u ∈ p.runs, Ceased (hints H a s) u
variable (G) in
/-- The pair is that of a run of `p` that has entered Release, and all honest online parties have started it. -/
def Released (p : Local Γ) (st : Robust.State Γ (Held ρ)) (y : Bytes × Sig) : Prop := ∃ u ∈ p.runs, ∃ c b,
  challenges (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
  u.req.step (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
  Sent G.corrupt st (onRun φ u.req) [] ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
    (modq (st.values.nonce ((onRun φ u.req).name b)) + scale (c b).2 (modq s.1)))
/-- Asks of runs and audits led from `p` and `st` to `p'` and `st'`. -/
structure Ruled (p : Local Γ) (st : Robust.State Γ (Held ρ)) (p' : Local Γ) (st' : Robust.State Γ (Held ρ)) : Prop where
  ready : RunReady H a s φ reqs i p' st'
  keeps : KeepsRuns p p'
  joined : p'.joined = p.joined
  others : ∀ j, j ≠ i → st'.party j = st.party j
  rest : st'.values = st.values ∧ st'.count = st.count ∧ st'.batches = st.batches
  signed : ∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ u ∈ p'.runs, u.req.msg = m ∧ i ∉ G.corrupt ∧ Quorum G.corrupt st' (onRun φ u.req)
  given : ∀ y ∈ st'.given, y ∈ st.given ∨ Released G H a s φ p' st' y
/-- The asks of runs and audits of party `i`. -/
def OfRun : Robust.Ask Γ noRule → Prop
  | .start j _ | .audit j _ | .reply j .. | .closeRun j _ => j = i
  | _ => False
end Rules

/-! ## Acts -/

variable (i : G.H)
/-- The tasks and waiting entries of party `i` in two memories stand side by side, and paths from first views reach them. -/
structure Views (m μ : G.Mem noRule) (μ' : G.Mem ρ) : Prop where
  tasks : ∀ au, List.Forall₂ (Option.Rel (Sights φ m)) (μ.tasks au i) (μ'.tasks au i)
  walked : ∀ au, (∀ o ∈ μ.tasks au i, ∀ y ∈ o, Walked H a s y) ∧ ∀ o ∈ μ'.tasks au i, ∀ y ∈ o, Walked H a s y
  ended : List.Forall₂ (Entries φ m) (μ.ended i) (μ'.ended i)
  shut : (∀ z ∈ μ.ended i, Ending H a s z) ∧ ∀ z ∈ μ'.ended i, Ending H a s z
/-- The second memory differs from the first in tasks, waiting entries and sent rounds of party `i` only. -/
structure Near (m m' : G.Mem ρ) : Prop where
  same : m' = { m with tasks := m'.tasks, ended := m'.ended, trail := m'.trail }
  others : ∀ j, j ≠ i → (∀ au, m'.tasks au j = m.tasks au j) ∧ m'.ended j = m.ended j
/-- The results of an act of party `i` in the state `st`, and in the ideal game with the memory `m` and the state `x`. -/
structure Did {J : Setup Γ G} (st : J.State) (m : G.Mem ρ) (x : Robust.State Γ (Held ρ))
    (y : G.Answer noRule × G.Mem noRule × Local Γ × G.tallies.State)
    (y' : G.Answer ρ × G.Mem ρ × Robust.State Γ (Held ρ) × G.tallies.State) : Prop where
  answer : Answer.of J y'.1 = Answer.of J y.1
  near : Near i m y'.2.1
  views : Views H a s φ i (mem (st.party i).books (st.party i).notes) y.2.1 y'.2.1
  ruled : Ruled H a s φ ((st.party i).books.map (·.req)) i (st.party i).mind x y.2.2.1 y'.2.2.1
  tally : y'.2.2.2 = y.2.2.2
/-- The store of party `i` in the ideal game. -/
def ideal (hid : G.Streams) (m : G.Mem ρ) (x : Robust.State Γ (Held ρ)) : G.Store :=
  Engine.store (Engine.wires (Shares.Wire.value a.2 s x.values) m.named i) (hid.mix m.streams) i
end ExactSeeds.Robust.Join.Proof.Runs
