import MoulinMajority.Sealed.Layer
import MoulinMajority.Sealed.Adaptive.Layer
import MoulinMajority.Adaptive.Witness.Tie.Defs
/-! # The processes under falls are those of the sealed layer

`Sealed/Adaptive/Party` and `Sealed/Adaptive/Layer` copy the code of `Sessions/Party` and `Sealed/Layer` to new types with the same fields. This file extends
the translation of `Adaptive/Witness/Copy` and `Adaptive/Witness/Tie/Defs` to commands, processes, calls and words. Each map keeps all fields. The claims say that
a step of a machine in the copy is the step of the static machine, with each call translated up, each answer translated back and the result translated up.
They hold at each set C of corrupt parties on the static side, since no step reads that set. A machine starts with no process and each input is a translation, so
each state that a machine reaches is a translation too (`SameRuns`).

The claims cover the steps of machines. The set-up, the falls, the budget and the goals are new in the copy, and nothing is claimed of them here. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Function Common Common.Threshold Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V α α' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- The program p, with each call translated by q, each answer translated back by r, and the result translated by f. -/
def carried (q : Q → Q') (r : ∀ x, R' (q x) → R x) (f : α → α') (p : Prog Q R α) : Prog Q' R' α' := f <$> p.via fun x => r x <$> call (q x)

/-! ## Commands -/
/-- The public vocabulary on the static side. -/
abbrev oldTypes (C : Finset (Party G)) (V : Type) : Types := MoulinMajority.Sessions.types (G.static C) V
def upAux : MoulinMajority.Sessions.Aux (G.static C) → Aux G | .task t => .task t.up | .attempts ts => .attempts ts
def upCommittee (c : Committee (oldTypes C V)) : Committee (types G V) := ⟨c.T, c.parties, c.label⟩
def upHolding (h : Holding (oldTypes C V)) : Holding (types G V) := ⟨h.key, upCommittee h.com⟩
def upRequest (r : Request (oldTypes C V)) : Request (types G V) := ⟨upHolding r.share, r.signers, r.msg, upAux r.aux⟩
def upCommand : Command (oldTypes C V) → Command (types G V)
  | .keygen c x => .keygen (upCommittee c) (upAux x) | .reshare h c x => .reshare (upHolding h) (upCommittee c) (upAux x)
  | .sign r => .sign (upRequest r) | .coordinate r => .coordinate (upRequest r) | .other x => .other (upAux x)

/-! ## Points of the oracle, and what a process asks -/
def _root_.MoulinMajority.Sealed.Label.up : MoulinMajority.Sealed.Label → Label | .view => .view | .failed => .failed
def _root_.MoulinMajority.Sealed.Hashed.up : MoulinMajority.Sealed.Hashed (G.static C) → Hashed G
  | .rid t u => .rid t.up u | .view th r l => .view th r.up l | .opening th ts m => .opening th ts m | .next th r => .next th r.up
  | .part h tags sum => .part h tags sum
def _root_.MoulinMajority.Sealed.Keyed.up : MoulinMajority.Sealed.Keyed (G.static C) → Keyed G
  | .run rid p => .run rid p | .echo a b th e => .echo a b th e | .mark l a b v => .mark l.up a b v
def _root_.MoulinMajority.Sealed.Point.up : MoulinMajority.Sealed.Point (G.static C) → Point G
  | .hash x => .hash x.up | .keyed k u => .keyed k u.up | .draw h s => .draw h s | .nonce y i n => .nonce y i n | .secret y i n => .secret y i n
  | .seeds y th i => .seeds y th i | .streams k a b => .streams k a b | .bindKey k rid p => .bindKey k rid p
  | .bindSeed y u i c => .bindSeed y u i c | .dither y rid salt i c => .dither y rid salt i c
  | .markHash v a b y => .markHash v a b y | .cover l y v i => .cover l.up y v i
/-- The value at a point, back on the static side. -/
def downPoint : (x : MoulinMajority.Sealed.Point (G.static C)) → x.up.Ans → x.Ans
  | .streams .., y => fun u => y u.up
  | .keyed _ (.run ..), y | .keyed _ (.echo ..), y | .keyed _ (.mark ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .seeds .., y
  | .bindKey .., y | .bindSeed .., y | .dither .., y | .markHash .., y | .cover .., y => y
def upOracle : MoulinMajority.Sealed.Oracle (G.static C) → Oracle G := Sum.map id (·.up)
def downOracle : (z : MoulinMajority.Sealed.Oracle (G.static C)) → Oracle.Ans G (upOracle z) → MoulinMajority.Sealed.Oracle.Ans _ z
  | .inl _, y => y | .inr x, y => downPoint x y
/-- The calls of a step of the scheme, which has no ideal resource. -/
def upCall : MoulinMajority.Sealed.Oracle (G.static C) ⊕ Empty → Oracle G ⊕ Empty := Sum.map upOracle id
def downCall : (z : MoulinMajority.Sealed.Oracle (G.static C) ⊕ Empty) → Two (Oracle.Ans G) (fun _ => Unit) (upCall z) → Two (MoulinMajority.Sealed.Oracle.Ans _) (fun _ => Unit) z
  | .inl z, y => downOracle z y | .inr _, y => y
def _root_.MoulinMajority.Sealed.Want.up : MoulinMajority.Sealed.Want (G.static C) → Want G
  | .ora z => .ora z | .hash x => .hash x.up | .pub x => .pub x.up | .nonce s => .nonce s | .seeds s th => .seeds s th
  | .runKey j rid => .runKey j rid | .tag j th e => .tag j th e | .check j th e y => .check j th e y
  | .close l v s last m => .close l.up v s last m | .due v s y => .due v s y | .expects v j y => .expects v j y
/-- The answer to a process, back on the static side. -/
def downWant : (x : MoulinMajority.Sealed.Want (G.static C)) → x.up.Ans → x.Ans
  | .pub x, y => downPoint x y
  | .ora _, y | .hash _, y | .nonce _, y | .seeds .., y | .runKey .., y | .tag .., y | .check .., y | .close .., y | .due .., y | .expects .., y => y

/-! ## Processes and machines -/
def upBatch (a : MoulinMajority.Sessions.Batch (G.static C)) : Batch G := a.up (·.up) (PartyState.down C) id (fun _ => id) (·.up)
def upPhase (a : MoulinMajority.Sessions.Phase (G.static C)) : Phase G := a.up upShares downShares MoulinMajority.Ask.up downAns (Option.map (·.up))
def upMemory (m : MoulinMajority.Sessions.Memory (G.static C)) : Memory G := ⟨m.batch.map upBatch, fun k => (m.phases k).map upPhase⟩
def upKept (l : MoulinMajority.Sessions.Shares (G.static C)) : Shares G := l.map fun y => (y.1, y.2.1.up, y.2.2)
def _root_.MoulinMajority.Sealed.Proc.up (a : MoulinMajority.Sealed.Proc (G.static C)) : Proc G :=
  ⟨a.t.up, a.source, a.nonce, a.rid, a.first, a.th, a.past.map (·.up), a.age, a.live, upMemory a.memory, a.phase⟩
def _root_.MoulinMajority.Sealed.Input.up : MoulinMajority.Sealed.Input (G.static C) V → Input G V
  | .first u l => .first u l | .reply r h tags sum l => .reply r.up h tags sum l | .handed y => .handed y | .stop => .stop
  | .sign k r => .sign k (upRequest r) | .online k l tags => .online k l tags
def _root_.MoulinMajority.Sealed.Order.up : MoulinMajority.Sealed.Order (G.static C) V → Order G V
  | .start p t s => .start p t.up s | .copy p p' => .copy p p' | .give p x => .give p x.up
/-- A command or an order. -/
def upGiven : Command (oldTypes C V) ⊕ MoulinMajority.Sealed.Order (G.static C) V → Command (types G V) ⊕ Order G V := Sum.map upCommand (·.up)
def _root_.MoulinMajority.Sealed.Word.up : MoulinMajority.Sealed.Word (G.static C) → Word G
  | .nothing => .nothing | .nonce u => .nonce u | .deal b u v => .deal b.up u v | .sealed y => .sealed y | .complaint j => .complaint j
  | .clear b tags => .clear b.up tags
def upWord (y : MoulinMajority.Sealed.Said (G.static C)) : Said G := (y.1.up, y.2.map fun z => (z.1.up, z.2))
def _root_.MoulinMajority.Sealed.Desk.up (d : MoulinMajority.Sealed.Desk (G.static C) V) : Desk G V := ⟨d.armed.map upRequest, fun p => (d.procs p).map (·.up)⟩
def upStore (s : MoulinMajority.Sealed.Store (G.static C)) : Store G := (upKept s.1, s.2)
/-- The word of a step with the processes after it. -/
def upStepped (y : MoulinMajority.Sealed.Said (G.static C) × MoulinMajority.Sealed.Desk (G.static C) V) : Said G × Desk G V := (upWord y.1, y.2.up)
/-- The two forms name the same thresholds and write the same bytes. Their set-ups are free. -/
structure Matches (D : MoulinMajority.Sealed.Form (G.static C) V) (D' : Form G V) : Prop where
  level : ∀ l, D'.level (l.map (·.up)) = D.level l
  code : ∀ t i past y, List.ofFn (D'.wire.code t.up i (past.map (·.up)) (y.1.up, y.2)) = List.ofFn (D.wire.code t i past y)

/-! ## The claims -/
/-- Points, calls, their answers, inputs, stores and words are translated one to one, and the value at a point keeps its distribution. -/
def OneToOne : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type),
  Bijective (upOracle (C := C)) ∧ (∀ z, Bijective (downOracle (C := C) z) ∧ (Oracle.law G (upOracle z)).map (downOracle z) = MoulinMajority.Sealed.Oracle.law _ z) ∧
  Bijective (MoulinMajority.Sealed.Want.up (C := C)) ∧ (∀ x, Bijective (downWant (C := C) x)) ∧
  Bijective (upGiven (C := C) (V := V)) ∧ Bijective (upStore (C := C)) ∧ Bijective (upWord (C := C))
/-- Each form on one side has a form on the other side that matches it, with any set-up. -/
def FormsMatch : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type),
  (∀ (D' : Form G V) driver, ∃ D : MoulinMajority.Sealed.Form (G.static C) V, D.driver = driver ∧ Matches D D') ∧
  ∀ (D : MoulinMajority.Sealed.Form (G.static C) V) driver, ∃ D' : Form G V, D'.driver = driver ∧ Matches D D'
/-- The empty machine is a translation. A step of the copy over the calls of processes is the static step. The answers from keys and oracles are the static
answers. So a step of the scheme is the static step, with no notes on either side. The test of a signature is the static test. -/
def SameSteps : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (D : MoulinMajority.Sealed.Form (G.static C) V) (D' : Form G V), Matches D D' →
  ({} : MoulinMajority.Sealed.Desk (G.static C) V).up = {} ∧
  (∀ i l (d : MoulinMajority.Sealed.Desk (G.static C) V) x, d.up.step i D' (upKept l) (upGiven x) = carried MoulinMajority.Sealed.Want.up downWant upStepped (d.step i D l x)) ∧
  (∀ i keys hedge (x : MoulinMajority.Sealed.Want (G.static C)), downWant x <$> x.up.real i keys hedge = carried upOracle downOracle id (x.real i keys hedge)) ∧
  (∀ i n x (s : (MoulinMajority.Sealed.layered D).State), (layered D').step i n (upGiven x) () (upStore s.1, s.2.up) =
    carried upCall downCall (fun y => ((upWord y.1.1, []), upStore y.2.1, y.2.2.up)) ((MoulinMajority.Sealed.layered D).step i n x () s) ∧
    Leaves (·.1.2 = []) ((MoulinMajority.Sealed.layered D).step i n x () s)) ∧
  ∀ pub pub' k m σ, (layered D').verify pub' k m σ = carried upOracle downOracle id ((MoulinMajority.Sealed.layered D).verify pub k m σ)
/-- The words, newest first, and the last state of a machine that starts in s and takes the inputs l, newest first, by the step f. -/
def through {I W S : Type} (f : S → I → Prog Q R (W × S)) (s : S) : List I → Prog Q R (List W × S)
  | [] => pure ([], s)
  | x :: l => do let y ← through f s l; let z ← f y.2 x; pure (z.1 :: y.1, z.2)
/-- A machine of the copy that starts with no process says the words of the static machine on each list of inputs, and its state is a translation. -/
def SameRuns : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (D : MoulinMajority.Sealed.Form (G.static C) V) (D' : Form G V), Matches D D' →
  ∀ i l xs, through (fun d => d.step i D' (upKept l)) ({} : Desk G V) (xs.map upGiven) =
    carried MoulinMajority.Sealed.Want.up downWant (fun y => (y.1.map upWord, y.2.up)) (through (fun d => d.step i D l) ({} : MoulinMajority.Sealed.Desk _ V) xs)
end MoulinMajority.Adaptive.Sealed
