import Graupel.Adaptive.Whole.Statement.Imitate
/-! # Graupel under adaptive corruption, for calls in superposition: from single attempts to sums

The layer of Adaptive.Whole.Statement.Imitate changes its state at two kinds of oracle calls. It draws a gate value when
the value is first read under a shown key, and it asks below for a batch's coin when the coin is first called. An answer
to a call in superposition must draw nothing and keep the state. The layer of this file answers all other requests by
the same code under the same rules, and it moves these two steps to requests. A gate value of a pair whose key is shown
comes from one more private oracle, and the layer enters it in the state of the gate before a message reads it and when
a corruption ends. The coin of a list comes from below as soon as the last honest piece on the list is opened. -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Common (Layer)
variable {Z : Type} {R : Z → Type} {E : Evaluator}

/-- The state of the gate once the value v stands at the point e, as in State.edge. A value that was read stays. -/
def Gate.State.enter (s : Gate.State) (e : Gate.Edge) (v : Key) : Gate.State := if (s.value e).isSome then s else
  let s' := { s with value := update s.value e (some v) }
  match s.star e.2.1 e.2.2 with
  | some (P, _) => if ∃ j, s.Closes e P j then { s' with
      key := update s.key e.2.1 (update (s.key e.2.1) e.2.2 (some (s'.sum e.2.1 e.2.2 (P.erase e.2.2)))) } else s'
  | none => s'
namespace Wide.Steady

/-! ## Oracle calls -/
/-- The routines that answer oracle calls: the oracles below, those of the commitments, the coin and the gate, and the PRF
under a key that was not shown and under a shown key. A routine gives a value and no new state. -/
structure Reads (R : Z → Type) where
  (up : (z : Top) → Prog Z R (z.Ans engine)) (commit : Stem → Opener → Prog Z R (Digest × Digest × Rounded))
  (coin : Toss → Prog Z R Digest) (gate : Digest → Party → Key → Attempt → Prog Z R Opener)
  (other shown : Key → (x : PrfInput) → Prog Z R x.Ans)
variable (P : Setting E) (m : Memory E)
/-- The oracles of the game, as in Code.oracle. A point that gave an opener gives it again. -/
def Reads.oracle (r : Reads R) : (z : Query) → Prog Z R z.Ans
  | .inl (.H x) => r.up (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => r.up (.inr (.a ρ))
  | .inl (.halvesSk seed) => r.up (.inr (.main seed))
  | .inl (.halvesOk seed) => r.up (.inr (.sub seed))
  | .inl (.coinCommit tid i o) => (fun y => (y.1, y.2.1)) <$> r.commit (.coin tid i) o
  | .inl (.coin tid L pieces) => r.coin (tid, L, pieces)
  | .inl (.blockId coin b) => r.up (.inl (.inr (.name coin b)))
  | .inl (.streams id) => r.up (.inl (.inr (.gen id)))
  | .inl (.wCommit rid a i o) => (fun y => (y.1, y.2.2)) <$> r.commit (.w rid a i) o
  | .inl (.gate view i κ a) => r.gate view i κ a
  | .inl (.lockMatrix rid a ct tag) => r.up (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .inl (.zMask rid a i uk) => r.up (.inl (.inl (.inl (.hide (rid, a) i uk))))
  | .inr (k, x) => if m.keys (pair x) = some k then match x with
      | .coins i string .coinOpener x => (m.owner P ⟨i, string, .coinOpener, x⟩).elim (r.shown k (.coins i string .coinOpener x))
          fun h => pure ((m.opener h).getD 0)
      | .coins i string .wOpener x => (m.owner P ⟨i, string, .wOpener, x⟩).elim (r.shown k (.coins i string .wOpener x))
          fun h => pure ((m.opener h).getD 0)
      | x => r.shown k x
    else r.other k x

/-! ## Coins -/
/-- The coin that was kept for the list and the pieces that the point p names, if any. -/
def keptAt (kept : Task × ByParty Digest → Option (List Digest × Digest)) (p : Toss) : Option Digest :=
  (m.listed.find? fun y => P.tid y.1 = p.1 ∧ y.2 = p.2.1).bind fun y => (kept y).bind fun r => if p.2.2 = r.1 then some r.2 else none
variable (s : Commit.State (seals caps engine)) (y : Task × ByParty Digest)
/-- The list y is the one that its identifier names, and no honest piece on it waits for its opening. -/
def Ripe : Prop := (m.listed.find? fun z => P.tid z.1 = P.tid y.1 ∧ z.2 = y.2) = some y ∧
  ∀ k ∈ y.1.signers, ¬ s.Waits (.coin (P.tid y.1) k) ((y.2 k).getD 0)
/-- The pieces behind the commitments of the list y. -/
def pieces (stream : Stem × Digest → Prog Z R (Digest × Rounded)) : Prog Z R (List Digest) :=
  (fun f => y.1.signers.sort.map fun k => (f k).1) <$>
    each 128 fun k => if k ∈ y.1.signers then behind s stream (.coin (P.tid y.1) k) ((y.2 k).getD 0) else pure 0
omit s in
/-- If the list y is ripe and has no coin yet, its coin comes from below. -/
def toss (s : Store E) : Below (Store E) := if Ripe P m s.seals y ∧ s.tossed y = none then do
    let p ← pieces P s.seals y fun z => cell (.seal (.inr z)); let r ← below (.more (coinPrefix (P.tid y.1) y.2) y.1.extra)
    pure { s with tossed := update s.tossed y (some (p, r.getD 0, s.made)), made := s.made + y.1.extra + 1 }
  else pure s
omit s y

/-! ## The layer -/
/-- Programs that ask for sums and call the private oracles, with one more oracle on the points of gate values. -/
abbrev Lower := Prog (Sums.Call ⊕ Gate.Edge ⊕ Cell) (Two Sums.Call.Reply (Two (fun _ => Key) Cell.Ans))
/-- One call of this oracle. -/
def spare (e : Gate.Edge) : Lower Key := call (Sum.inr (Sum.inl e))
/-- Enters the values at the points of l that have none yet and whose pair has a shown key. -/
def fill (l : List Gate.Edge) (s : Store E) : Lower (Store E) := l.foldlM (fun s e =>
  if (m.keys e.1).isSome ∧ s.gate.value e = none then (fun v => { s with gate := s.gate.enter e v }) <$> spare e else pure s) s
/-- The routines of the layer. Each reads the state and makes one call below or at most two private calls. -/
def reading (s : Store E) : Reads (Two Sums.Call.Reply (Two (fun _ : Gate.Edge => Key) Cell.Ans)) where
  up z := right (top z)
  commit st o := right (s.seals.read sealed st o)
  coin p := right ((keptAt P m (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) p).elim (cell (.coin p)) pure)
  gate d i κ a := right (s.gate.ask (fun z => cell (.gate z)) d i κ a)
  other k x := right (cell (.prf k x))
  shown _
    | .pad i j k x => right (part k <$> s.pad ((k, x), i, j))
    | .gate i j d k => (s.gate.value ((i, j), d, k)).elim (spare ((i, j), d, k)) pure
    | .coins i string u x => right (looked ⟨i, string, u, x⟩)
/-- Before the message of j on the view W, the values between j and the other signers. The list holds the view and the
sender of each such request. -/
def before : Call E → Store E × List (Digest × Party) → Lower (Store E × List (Digest × Party))
  | .emit j W, (s, l) => let d := W.view P
    (·, (d, j) :: l) <$> fill m ((W.t.signers.erase j).sort.flatMap fun k => [Gate.edgeOf d j k, Gate.edgeOf d k j]) s
  | _, s => pure s
/-- After an opening, the coins of all lists. At the end of a corruption, the values for the keys of all messages so far. -/
def after (l : List (Digest × Party)) : Call E → Store E → Lower (Store E)
  | .reveal .., s | .bare .., s => right (m.listed.foldlM (fun s y => toss P m y s) s)
  | .finish, s => fill m (l.flatMap fun y => (List.finRange 128).map (Gate.edgeOf y.1 y.2)) s
  | _, s => pure s
omit m in
/-- The answers to oracle calls and to the other requests. -/
def answering : (x : Call E) → Memory E × Store E × List (Digest × Party) →
    Lower (x.Reply × Memory E × Store E × List (Digest × Party))
  | .ora z, s => (·, s) <$> (reading P s.1 s.2.1).oracle P s.1 z
  | x, (m, s) => do
    let s ← before P m x s; let r ← right ((imitating P).serve P x (m, s.1))
    (r.1, r.2.1, ·, s.2) <$> after P r.2.1 s.2 x r.2.2
omit P m in
/-- **From single attempts to sums, with oracle calls that keep the state.** An oracle call of the caller costs one call
below, which is an oracle call or a look at coins, or at most two private calls. -/
def imitate (F : Primitives E) (n N : ℕ) : Layer (Public engine) (Call.Reply (E := E)) Output (Public engine) Sums.Call.Reply Output where
  σ := Table × Memory E × Store E × List (Digest × Party)
  Z := Gate.Edge ⊕ Cell
  V := Two (fun _ => Key) Cell.Ans
  ν := laws (fun _ => unif Key) Cell.law
  first i := (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, [])) <$> right ((Wide.imitate F n N).first i)
  host x s := (fun r => (r.1, s.1, r.2)) <$> answering ⟨F, n, N, s.1⟩ x s.2
  last o _ := pure o
end Wide.Steady
end Graupel.Falls
