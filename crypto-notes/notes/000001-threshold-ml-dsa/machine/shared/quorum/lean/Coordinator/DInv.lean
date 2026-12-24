import Coordinator.DFace
/-! The invariants of the coordinator in a phase. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable (o : Ops) (s : Sheet) (hon : Place → Prop) (V : Tru) (D D' : PhaseCoord)

/-- The verdict of place j is known, and the string that its key opens. -/
def Aim (j : Nat) : Prop := D.C (2 + j) ≠ none ∧ (val D (2 + j) 0 = [0] ∧ j + 1 < s.n ∨ (val D (2 + j) 0).headD 0 ≠ 0 ∧ D.chalIx < 6 ∧ D.chalIx / 2 = j)
/-- The shape of a party's slot, whoever holds it. -/
structure PartySlotWf (i : Place) (h : PartySlot) : Prop where
  chain : (h.sum ≠ none → h.m1 ≠ none) ∧ (h.ent 0 ≠ none → h.sum ≠ none) ∧ (h.sum ≠ none → h.ent 0 ≠ none ∨ h.named = true) ∧
    (h.ent 1 ≠ none → h.sum ≠ none ∧ D.C 0 ≠ none) ∧ (h.ent 2 ≠ none → h.ent 1 ≠ none ∧ D.C 1 ≠ none ∧ D.chalIx ≠ 7)
  deep : ∀ j, h.ent (3 + j) ≠ none → j < h.keys.length ∧ val D (2 + j) 0 = [0]
  keys : ∀ j, j < h.keys.length → h.ent (2 + j) ≠ none ∧ Aim s D j ∧ (val D (2 + j) 0 = [0] → h.ent (3 + j) ≠ none ∨ h.named = true)
  z : h.z ≠ none → keyed D h
  opn : h.opn ≤ 6 ∧ (h.opn = 1 → h.m1 = none ∧ h.last = 0) ∧ (h.opn ≠ 1 → h.m1 ≠ none ∨ h.named = true ∨ h.late = true ∧ h.ended = true) ∧
    (2 ≤ h.opn → h.opn ≤ 5 → h.last = h.opn) ∧ (h.opn = 2 ∨ h.opn = 3 → h.ent 1 = none) ∧ (h.opn = 4 → h.ent 2 = none) ∧
    (h.opn = 6 → keyed D h ∧ h.ended = true ∧ h.z = none)
  last : (h.last = 0 ∨ 2 ≤ h.last) ∧ h.last ≤ stage h ∧ (h.last = 2 → h.m1 ≠ none) ∧ (h.last = 3 → D.C 0 ≠ none) ∧
    (h.last = 4 → D.C 1 ≠ none ∧ D.chalIx ≠ 7) ∧ (h.last = 5 → h.ent (2 + h.chk) ≠ none ∧ D.C (2 + h.chk) ≠ none)
  gave : ∀ u, h.gave u = true → u ∈ s.peers i ∧ h.last ≠ 0 ∧ (h.last = 2 → (D.partySlot u).m1 ≠ none) ∧ (h.last = 3 → (D.partySlot u).ent 0 ≠ none) ∧
    (h.last = 4 → (D.partySlot u).ent 1 ≠ none) ∧ (h.last = 5 → (D.partySlot u).ent (2 + h.chk) ≠ none ∧ (h.opn = 5 → h.said (3 + h.chk) u = false))
  marks : ∀ j u, h.pass j u = true ∨ h.said (3 + j) u = true →
    u ∈ s.peers i ∧ h.last = 5 ∧ (D.partySlot u).ent (2 + j) ≠ none ∧ h.ent (2 + j) ≠ none ∧ D.C (2 + j) ≠ none
  said : ∀ u, (h.said 0 u = true → u ∈ s.peers i ∧ (D.partySlot u).m1 ≠ none) ∧
    ∀ k, k < 2 → h.said (1 + k) u = true → u ∈ s.peers i ∧ (D.partySlot u).ent k ≠ none ∧ D.C k ≠ none
  /-- what an answer in time leaves -/
  shut : h.named = false → h.late = false → (h.last = 2 → h.opn ≠ 2 → h.sum = none → ¬ s.Wide i fun u => h.gave u = true ∧ h.said 0 u = false) ∧
    (h.last = 5 → h.opn ≠ 5 → ∀ u, h.gave u = true → h.pass h.chk u = true ∨ h.said (3 + h.chk) u = true) ∧
    ∀ k, k < 2 → h.last = 3 + k → h.opn ≠ 3 + k → h.ent (1 + k) = none → h.said (1 + k) = h.gave
  ended : (h.sent = true → keyed D h ∧ h.ended = true) ∧ (h.ended = true → D.over = true ∨ (h.opn = 0 ∨ h.opn = 6) ∧
    (h.m1 = none ∧ h.late = true ∨ h.sent = true ∧ (D.done = true ∨ h.z ≠ none ∨ h.opn = 6 ∨ h.late = true ∨ h.named = true)))
  lk : h.lk < 4 ^ s.n
/-- The challenges are those of the late coin, or the field chalIx says that there is no pair. -/
def Picked : Prop := D.C 0 ≠ none ∧ match (evalH o.H (pickSeed o.E (o.E.xa s.k.ρ) (s.mu o) (val D 0 0) (tab s.n s.w).zipIdx)).mapM id with
  | some L => D.picks = flatP L ∧ D.chalIx ≠ 7
  | none => D.chalIx = 7 ∧ D.picks = []
structure Wf : Prop where
  partySlot : ∀ i ∈ s.S, PartySlotWf s D i (D.partySlot i)
  len : ∀ k c, D.C k = some c → ∀ y, (c y).length = s.len k
  up : (D.C 1 ≠ none → D.C 0 ≠ none ∧ (D.C 2 ≠ none → D.chalIx ≠ 7)) ∧
    ∀ j, D.C (2 + j) ≠ none → j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0])
  chalIx : D.chalIx = 8 ∧ D.done = false ∨ D.chalIx = 7 ∧ D.done = true ∧ D.C 0 ≠ none ∨ D.chalIx = 6 ∧ D.done = true ∧ val D (1 + s.n) 0 = [0] ∨
    D.chalIx < 6 ∧ val D (2 + D.chalIx / 2) 0 = [if D.chalIx % 2 = 0 then 1 else -1]
  picks : D.C 1 ≠ none ∨ D.picks ≠ [] ∨ D.chalIx = 7 → Picked o s D
  sig : D.sig = [] ∨ D.done = true ∧ D.chalIx < 6 ∧ ∃ z, D.sig = asm o s D z
/-- What is kept stays. -/
structure PartySlotGrow (h h' : PartySlot) : Prop where
  m1 : h.m1 ≠ none → h'.m1 = h.m1
  sum : h.sum ≠ none → h'.sum = h.sum
  ent : ∀ k, h.ent k ≠ none → h'.ent k = h.ent k ∧ h'.tags k = h.tags k
  m3 : h.ent 2 ≠ none → h'.m3 = h.m3 ∧ h'.lk = h.lk
  keys : h.keys <+: h'.keys
  z : h.z ≠ none → h'.z = h.z
  flags : (h.named = true → h'.named = true) ∧ (h.late = true → h'.late = true) ∧ (h.ended = true → h'.ended = true ∧ h'.sent = h.sent)
  marks : ∀ j u, (h.pass j u = true → h'.pass j u = true) ∧ (h.said 0 u = true → h'.said 0 u = true) ∧
    (h.said (3 + j) u = true → h'.said (3 + j) u = true ∧ h'.tick j u = h.tick j u)
structure Grow : Prop where
  partySlot : ∀ i, PartySlotGrow (D.partySlot i) (D'.partySlot i)
  C : ∀ k, D.C k ≠ none → D'.C k = D.C k
  chalIx : (D.chalIx < 8 → D'.chalIx = D.chalIx) ∧ (D.C 1 ≠ none ∨ D.picks ≠ [] ∨ D.chalIx = 7 → D'.picks = D.picks ∧ (D'.chalIx = 7 → D.chalIx = 7))
  flags : (D.done = true → D'.done = true ∧ D'.sig = D.sig) ∧ (D.over = true → D'.over = true) ∧ (D.void = true → D'.void = true)
/-- The fields that only answers and calls change. -/
def PartySlot.ctl (h : PartySlot) := (h.opn, h.out, h.last, h.lk, h.chk, h.late, h.ended, h.sent, h.m1, h.m3, h.gave, h.said, h.pass, h.tick)
/-- A step of think that opens entries of the lists K at most. -/
structure Thinks (K : Nat → Prop) : Prop where
  wf : Wf o s D'
  grow : Grow D D'
  ctl : (D'.over = D.over ∧ D'.lates = D.lates) ∧ ∀ i, (D'.partySlot i).ctl = (D.partySlot i).ctl
  ent : ∀ i k, ¬ K k → (D'.partySlot i).ent k = (D.partySlot i).ent k
/-- The challenges, once. -/
def lead : PhaseCoord := if D.picks = [] then pick o s D else D

/-- All that is kept of an active holder is true. -/
structure PartySlotTrue (i : Place) (h : PartySlot) : Prop where
  named : h.named = false
  m1 : ∀ a, h.m1 = some a → a = V.m1 i
  sum : ∀ x, h.sum = some x → x = V.sk i
  ent : ∀ k e, h.ent k = some e → e = V.ent i k ∧ (k < 2 → h.tags k = V.tags i k) ∧ (k = 2 → h.m3 = V.m3 i h.lk)
  keys : ∀ j x, h.keys[j]? = some x → x = V.key i j
  z : ∀ z, h.z = some z → z = V.z i
  pass : ∀ j u, h.pass j u = true → V.ok i j u (V.g (2 + j) 0 (ptP u) :: term s D i j u)
  tick : ∀ j u, h.said (3 + j) u = true → ¬ V.ok i j u (V.g (2 + j) 0 (ptP u) :: term s D i j u) ∧
    h.tick j u = V.tk i j u (V.g (2 + j) 0 (ptP u) :: term s D i j u)
  deny : ∀ u, h.said 0 u = true → vtag s D u i ≠ V.vt u i
structure True' : Prop where
  partySlot : ∀ i, V.act i → PartySlotTrue s V D i (D.partySlot i)
  idle : ∀ i ∈ s.S, hon i → ¬ V.act i → (D.partySlot i).named = false ∧ (D.partySlot i).m1 = none
  bytes : ∀ i, IsBytes ((D.partySlot i).m1.getD []) ∧ ∀ k, IsBytes ((D.partySlot i).tags k)
  C : ∀ k c, D.C k = some c → c = V.c s k ∧ ∃ i, V.act i
  chalIx : D.void = false ∧ (D.chalIx < 8 → D.chalIx = V.chalIx)
  sig : D.done = true → D.chalIx < 6 → asm o s D (V.cz 0) ≠ [] → D.sig ≠ []
/-- After think nothing more follows from the entries of X. -/
structure Closed (X : List Place) : Prop where
  zero : (∀ i ∈ X, (D.partySlot i).ent 0 ≠ none) → D.C 0 ≠ none
  one : (∀ i ∈ X, (D.partySlot i).ent 1 ≠ none) → D.C 1 ≠ none
  bit : ∀ j, (∀ i ∈ X, (D.partySlot i).ent (2 + j) ≠ none) → D.C (2 + j) ≠ none
  row : ∀ j, ∀ i ∈ X, D.C (2 + j) ≠ none → (D.partySlot i).ent (2 + j) ≠ none → (∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) →
    D.chalIx = 6 ∨ j < (D.partySlot i).keys.length
  z : (∀ i ∈ X, (D.partySlot i).z ≠ none) → D.done = true
  pick : ∀ i ∈ X, (D.partySlot i).last = 3 → D.chalIx = 7 ∨ D.picks ≠ []

/-- The call of kind k for i, and the state of the coordinator after all calls have left. -/
def callOf (i : Place) (k : Nat) : Bytes :=
  let h := D.partySlot i; let p := phNo s.I
  match k with
  | 1 => reqB s
  | 2 => 8 :: p :: 0 :: (s.peers i).flatMap fun u => if h.gave u then vtag s D u i else zeros 64
  | 3 => 8 :: p :: 1 :: echo s D 0 i (h.sum.getD (zeros 64))
  | 4 => 8 :: p :: 2 :: h.lk :: echo s D 1 i []
  | 5 => 8 :: p :: 3 :: h.chk :: encP ((s.peers i).flatMap fun u =>
      (val D (2 + h.chk) (ptP u)).headD 0 :: if h.gave u then term s D i h.chk u else List.replicate 10 0)
  | 6 => 11 :: p :: D.chalIx :: 1 :: encP h.key
  | 7 => 11 :: p :: D.chalIx :: 0 :: encP h.key
  | 8 => 11 :: p :: 6 :: 0 :: zeros 45
  | _ => []
def dialed (lk : Place → Nat) : PhaseCoord := each s D fun i h => { h with out := 0, lk := if h.out = 4 then lk i % 4 ^ s.n else h.lk }
def Quiet : Prop := ∀ i, (D.partySlot i).out = 0
/-- The parts of a wave after think: the deadline, and the calls. -/
def Stop : Prop := D.void = true ∨ D.done = true ∧ back s.I D.chalIx = []
def mark (late : Bool) : PhaseCoord := if ¬ Stop s D ∧ late = true then overdue s D else D
def act (late : Bool) : PhaseCoord :=
  if Stop s D ∨ 9 ≤ D.lates then close s D else
  let D := ring s D
  let D := if D.done ∨ D.refused ∨ 2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length ∨ ¬ Busy s D then release s D else D
  if Busy s D ∨ ¬ late ∧ ∃ i ∈ s.S, waits D (D.partySlot i) then D else close s D
/-- What act does to the slot of i; over tells whether it ends the phase. -/
inductive Turn (over : Bool) (i : Place) (h : PartySlot) : PartySlot → Prop
  | stay : (over = true → h.ended = true ∨ h.named = true) → (over = false → ¬ Due s D i) → Turn over i h h
  | ring : over = false → Due s D i → Turn over i h { h with opn := stage h, out := stage h, last := stage h, chk := h.keys.length, gave := offer s D i }
  | ask : over = false → keyed D h → h.named = false → h.late = false → h.ended = false → h.opn = 0 → D.done = false → h.z = none →
      Turn over i h { h with opn := 6, out := 6, ended := true, sent := true }
  | give : keyed D h → h.named = false → h.ended = false → over = true ∨ h.opn = 0 ∧ D.done = true →
      Turn over i h { h with out := 7, ended := true, sent := true }
  | shut : over = true → ¬ keyed D h → h.named = false → h.ended = false → Turn over i h { h with out := 8, ended := true, sent := false }
/-- D' is the state of the coordinator after act. -/
structure Acted (late : Bool) : Prop where
  same : D' = { D with partySlot := D'.partySlot, over := D'.over } ∧ ∀ i, i ∉ s.S → D'.partySlot i = D.partySlot i
  turn : ∀ i ∈ s.S, Turn s D D'.over i (D.partySlot i) (D'.partySlot i)
  ends : Stop s D ∨ 9 ≤ D.lates → D'.over = true
  why : D'.over = true → Stop s D ∨ 9 ≤ D.lates ∨ (late = true ∨ ∀ i ∈ s.S, ¬ waits D (D.partySlot i)) ∧ ∀ i ∈ s.S,
    ¬ Due s D i ∧ (keyed D (D.partySlot i) → (D.partySlot i).named = false → (D.partySlot i).late = false → (D.partySlot i).ended = false → (D.partySlot i).opn = 0 →
      D.done = true ∨ (D.partySlot i).z ≠ none)
  goes : D'.over = false → Busy s D' ∨ ∃ i ∈ s.S, waits D' (D'.partySlot i)
  free : D.done = true ∨ 2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length → ∀ i ∈ s.S, keyed D (D.partySlot i) →
    (D.partySlot i).named = false → (D.partySlot i).late = false → (D.partySlot i).opn = 0 → D.done = true ∨ (D.partySlot i).z = none → (D'.partySlot i).ended = true
end
end Threshold.Moulin.Out
