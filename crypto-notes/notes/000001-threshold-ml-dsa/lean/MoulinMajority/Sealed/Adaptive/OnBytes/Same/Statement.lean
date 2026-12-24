import MoulinMajority.Sealed.OnBytes.Game
import MoulinMajority.Sealed.Adaptive.OnBytes.Game
import MoulinMajority.Sealed.Adaptive.Same.Statement
/-! # The machines on bytes under falls are those of the sealed game on bytes

`OnBytes/Process`, `OnBytes/Wire` and `OnBytes/Game` copy the code of `Sealed/OnBytes` to new types with the same fields. This file extends the translation of `Sealed/Adaptive/Same/Statement`
to points, calls, processes, words and bids on bytes. Each map keeps all fields. The claims say that a step of a machine in the copy is the step of the static machine, with each call
translated up, each answer translated back and the result translated up. They hold at each set C of corrupt parties on the static side, since no step reads that set, for
plain and for packed batches.

One value is the same at each table of the oracles, and not call by call. The streams under a run key are read use by use, and the two lists of uses have no fixed order. So the claims on
Hash, XOF and PRF compare the laws of the results at each table (`AtTables`).

The claims cover the steps of machines and the test of a signature. The set-up, the falls, the budget and the goals are new in the copy, and nothing is claimed of them here. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} {C : Finset (Party G)} {V α α' Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

/-- At each table of answers, p' gives the translation by f of what p gives at the table that q and r translate back. -/
def AtTables (q : Q → Q') (r : ∀ x, R' (q x) → R x) (f : α → α') (p : Prog Q R α) (p' : Prog Q' R' α') : Prop :=
  ∀ e : (x : Q') → R' x, fixed e p' = (fixed (fun x => r x (e (q x))) p).map f

/-! ## Points of the oracle, and what a process asks -/
def _root_.MoulinMajority.Sealed.OnBytes.Label.up : MoulinMajority.Sealed.OnBytes.Label → Label | .view => .view | .failed => .failed
def _root_.MoulinMajority.Sealed.OnBytes.Raw.up : MoulinMajority.Sealed.OnBytes.Raw → Raw
  | .rid parts row => .rid parts row | .view th y row => .view th y row | .opening th ts m => .opening th ts m | .next th y => .next th y | .part y => .part y
def _root_.MoulinMajority.Sealed.OnBytes.Listing.up (u : MoulinMajority.Sealed.OnBytes.Listing (G.static C)) : Listing G := ⟨u.of, u.common, u.row⟩
def _root_.MoulinMajority.Sealed.OnBytes.Hashed.up : MoulinMajority.Sealed.OnBytes.Hashed (G.static C) → Hashed G
  | .rid t u => .rid t.up ⟨u.of, u.parts, u.row⟩ | .view th r u => .view th r.up u.up | .opening th ts m => .opening th ts m | .next th r => .next th r.up
  | .part h tags u => .part h tags ⟨u.sum, u.th, u.i, u.bytes⟩
def _root_.MoulinMajority.Sealed.OnBytes.Keyed.up : MoulinMajority.Sealed.OnBytes.Keyed (G.static C) → Keyed G
  | .run rid p => .run rid p | .echo a b th e => .echo a b th e | .mark l a b v => .mark l.up a b v
def _root_.MoulinMajority.Sealed.OnBytes.Point.up : MoulinMajority.Sealed.OnBytes.Point (G.static C) → Point G
  | .hash x => .hash x.up | .keyed k u => .keyed k u.up | .draw h s => .draw h s | .nonce y i n => .nonce y i n | .secret y i n => .secret y i n
  | .seeds y th i => .seeds y th i | .streams k a b => .streams k a b | .bindKey k rid p => .bindKey k rid p
  | .bindSeed y u i c => .bindSeed y u i c | .dither y rid salt i c => .dither y rid salt i c
  | .markHash v a b y => .markHash v a b y | .cover l y v i => .cover l.up y v i | .audit rid y => .audit rid y
/-- The value at a point, back on the static side. -/
def downPoint : (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) → x.up.Ans → x.Ans
  | .streams .., y => fun u => y u.up
  | .keyed _ (.run ..), y | .keyed _ (.echo ..), y | .keyed _ (.mark ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .seeds .., y
  | .bindKey .., y | .bindSeed .., y | .dither .., y | .markHash .., y | .cover .., y | .audit .., y => y
def upOracle : MoulinMajority.Sealed.OnBytes.Oracle (G.static C) → Oracle G := Sum.map id (·.up)
def downOracle : (z : MoulinMajority.Sealed.OnBytes.Oracle (G.static C)) → Oracle.Ans G (upOracle z) → MoulinMajority.Sealed.OnBytes.Oracle.Ans _ z
  | .inl _, y => y | .inr x, y => downPoint x y
def upOctet : MoulinMajority.Sealed.OnBytes.Octet (G.static C) → Octet G := Sum.map id (Sum.map id (·.up))
def downOctet : (z : MoulinMajority.Sealed.OnBytes.Octet (G.static C)) → Octet.Ans G (upOctet z) → MoulinMajority.Sealed.OnBytes.Octet.Ans _ z
  | .inl _, y | .inr (.inl _), y => y | .inr (.inr x), y => downPoint x y
/-- The answers to the calls of a step of a scheme with no ideal resource. -/
def downCall {q : Q → Q'} (r : ∀ x, R' (q x) → R x) : (z : Q ⊕ Empty) → Two R' (fun _ => Unit) (z.map q id) → Two R (fun _ => Unit) z
  | .inl z, y => r z y | .inr _, y => y
def _root_.MoulinMajority.Sealed.OnBytes.Want.up : MoulinMajority.Sealed.OnBytes.Want (G.static C) → Want G
  | .ora z => .ora z | .hash x => .hash x.up | .pub x => .pub x.up | .nonce s => .nonce s | .seeds s th => .seeds s th
  | .runKey j rid => .runKey j rid | .tag j th e => .tag j th e | .check j th e y => .check j th e y
  | .close l v s last m => .close l.up v s last m | .due v s y => .due v s y | .expects v j y => .expects v j y
/-- The answer to a process, back on the static side. -/
def downWant : (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) → x.up.Ans → x.Ans
  | .pub x, y => downPoint x y
  | .ora _, y | .hash _, y | .nonce _, y | .seeds .., y | .runKey .., y | .tag .., y | .check .., y | .close .., y | .due .., y | .expects .., y => y

/-! ## Processes and machines -/
def _root_.MoulinMajority.Sealed.OnBytes.Face.up (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) : Face G :=
  ⟨f.task.up, f.past.map (·.up), f.step.up, f.echo, f.lists, f.spread⟩
def _root_.MoulinMajority.Sealed.OnBytes.Proc.up (a : MoulinMajority.Sealed.OnBytes.Proc (G.static C)) : Proc G :=
  ⟨a.t.up, a.source, a.nonce, a.parts, a.rid, a.first, a.th, a.past.map (·.up), a.age, a.live, upMemory a.memory, a.phase⟩
def _root_.MoulinMajority.Sealed.OnBytes.Input.up : MoulinMajority.Sealed.OnBytes.Input (G.static C) V → Input G V
  | .first u l => .first u l.up | .reply r h tags sum l y => .reply r.up h tags sum l.up y | .handed y => .handed y | .stop => .stop
  | .sign k r => .sign k (upRequest r) | .online k l tags => .online k l tags | .drop => .drop | .spoil k => .spoil k | .pass => .pass
def _root_.MoulinMajority.Sealed.OnBytes.Feed.up : MoulinMajority.Sealed.OnBytes.Feed → Feed
  | .reply y => .reply y | .handed y => .handed y | .stop => .stop | .sign k y => .sign k y | .online k y => .online k y
def _root_.MoulinMajority.Sealed.OnBytes.Order.up : MoulinMajority.Sealed.OnBytes.Order (G.static C) V → Order G V
  | .start p t s parts => .start p t.up s parts | .copy p p' => .copy p p' | .give p x => .give p x.up | .feed p y => .feed p y.up
def _root_.MoulinMajority.Sealed.OnBytes.Bid.up : MoulinMajority.Sealed.OnBytes.Bid → Bid
  | .open p task period seed => .open p task period seed | .copy p p' => .copy p p' | .feed p y => .feed p y.up
/-- A command or an order. -/
def upGiven : Command (oldTypes C V) ⊕ MoulinMajority.Sealed.OnBytes.Order (G.static C) V → Command (types G V) ⊕ Order G V := Sum.map upCommand (·.up)
/-- A command or a bid. -/
def upBidden : Command (oldTypes C V) ⊕ MoulinMajority.Sealed.OnBytes.Bid → Command (types G V) ⊕ Bid := Sum.map upCommand (·.up)
def _root_.MoulinMajority.Sealed.OnBytes.Word.up : MoulinMajority.Sealed.OnBytes.Word (G.static C) → Word G
  | .nothing => .nothing | .nonce u => .nonce u | .deal b u v => .deal b.up u v | .sealed y => .sealed y | .complaint j => .complaint j
  | .clear b tags => .clear b.up tags | .octets m => .octets m
def upWord (y : MoulinMajority.Sealed.OnBytes.Said (G.static C)) : Said G := (y.1.up, y.2.map fun z => (z.1.up, z.2))
def _root_.MoulinMajority.Sealed.OnBytes.Desk.up (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) : Desk G V :=
  ⟨d.armed.map upRequest, fun p => (d.procs p).map (·.up)⟩
def upStore (s : MoulinMajority.Sealed.OnBytes.Store (G.static C)) : Store G := (upKept s.1, s.2)
/-- The word of a step with the processes after it. -/
def upStepped (y : MoulinMajority.Sealed.OnBytes.Said (G.static C) × MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) : Said G × Desk G V := (upWord y.1, y.2.up)
/-- The word of a step of a scheme, with no notes, and the state after it. -/
def upMoved {β : Type} (y : (MoulinMajority.Sealed.OnBytes.Said (G.static C) × β) × MoulinMajority.Sealed.OnBytes.Store (G.static C) × MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) :
    (Said G × List (Note (types G V))) × Store G × Desk G V := ((upWord y.1.1, []), upStore y.2.1, y.2.2.up)

/-! ## Formats -/
/-- The two wires write and read the same bytes, field by field. The lengths of inner messages agree, since their bytes do. -/
structure WiresMatch (W : MoulinMajority.Sealed.OnBytes.Wire (G.static C)) (W' : Wire G) : Prop where
  code : ∀ t i past y, List.ofFn (W'.code t.up i (past.map (·.up)) (y.1.up, y.2)) = List.ofFn (W.code t i past y)
  task : ∀ l parts, W'.task (l.map (·.up)) parts = (W.task l parts).map (·.up)
  nonces : ∀ t, W'.nonces t.up = W.nonces t
  word : ∀ t, W'.word t.up = W.word t
  common : ∀ t d rid u y, W'.common t.up d rid u y = (W.common t d rid u y).map (·.up)
  own : ∀ t, W'.own t.up = W.own t
  tagged : ∀ f, W'.tagged f.up = W.tagged f
  untagged : W'.untagged = W.untagged
  entries : ∀ f, W'.entries f.up = W.entries f
  listed : ∀ f, W'.listed f.up = W.listed f
  unlisted : ∀ t, W'.unlisted t.up = W.unlisted t
  dealt : ∀ f i b, W'.dealt f.up i b.up = W.dealt f i b
  clear : ∀ f i b, W'.clear f.up i b.up = W.clear f i b
/-- The two forms name the same thresholds, and their wires match. Their set-ups are free. -/
structure Matches (D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V) (D' : Form G V) : Prop where
  level : ∀ l, D'.level (l.map (·.up)) = D.level l
  wire : WiresMatch D.wire D'.wire
/-- The static setting with the same thresholds, committee and names, the corrupt set C, and a set-up of its own. -/
def Setting.static (N : Setting G V) (C : Finset (Party G)) (driver : MoulinMajority.Sessions.Driver (G.static C) V) : MoulinMajority.Sealed.OnBytes.Setting (G.static C) V :=
  ⟨driver, fun l => N.level (l.map (·.up)), N.home, N.committee, fun key => N.name key.up⟩

/-! ## The claims -/
/-- Points, calls, their answers, inputs, stores and words are translated one to one, and the value at a point keeps its distribution. -/
def OneToOne : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type),
  Bijective (upOracle (C := C)) ∧ (∀ z, Bijective (downOracle (C := C) z) ∧ (Oracle.law G (upOracle z)).map (downOracle z) = MoulinMajority.Sealed.OnBytes.Oracle.law _ z) ∧
  Bijective (upOctet (C := C)) ∧ (∀ z, Bijective (downOctet (C := C) z) ∧ (Octet.law G (upOctet z)).map (downOctet z) = MoulinMajority.Sealed.OnBytes.Octet.law _ z) ∧
  Bijective (MoulinMajority.Sealed.OnBytes.Want.up (C := C)) ∧ (∀ x, Bijective (downWant (C := C) x)) ∧
  Bijective (upGiven (C := C) (V := V)) ∧ Bijective (upBidden (C := C) (V := V)) ∧ Bijective (upStore (C := C)) ∧ Bijective (upWord (C := C))
/-- Each form on one side has a form on the other side that matches it, with any set-up. -/
def FormsMatch : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type),
  (∀ (D' : Form G V) driver, ∃ D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V, D.driver = driver ∧ Matches D D') ∧
  ∀ (D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V) driver, ∃ D' : Form G V, D'.driver = driver ∧ Matches D D'
/-- The empty machine is a translation. A step of the copy over the calls of processes is the static step. The answers from keys and oracles are the static
answers. So a step of the scheme is the static step, with no notes on either side. The test of a signature is the static test. -/
def SameSteps : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V) (D' : Form G V), Matches D D' →
  ({} : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V).up = {} ∧
  (∀ i l (d : MoulinMajority.Sealed.OnBytes.Desk (G.static C) V) x,
    d.up.step i D' (upKept l) (upGiven x) = carried MoulinMajority.Sealed.OnBytes.Want.up downWant upStepped (d.step i D l x)) ∧
  (∀ i keys hedge (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)), downWant x <$> x.up.real i keys hedge = carried upOracle downOracle id (x.real i keys hedge)) ∧
  (∀ i n x (s : (MoulinMajority.Sealed.OnBytes.layered D).State), (layered D').step i n (upGiven x) () (upStore s.1, s.2.up) =
    carried (Sum.map upOracle id) (downCall downOracle) upMoved ((MoulinMajority.Sealed.OnBytes.layered D).step i n x () s) ∧
    Leaves (·.1.2 = []) ((MoulinMajority.Sealed.OnBytes.layered D).step i n x () s)) ∧
  ∀ pub pub' k m σ, (layered D').verify pub' k m σ = carried upOracle downOracle id ((MoulinMajority.Sealed.OnBytes.layered D).verify pub k m σ)
/-- A machine of the copy that starts with no process says the words of the static machine on each list of inputs, and its state is a translation. -/
def SameRuns : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (D : MoulinMajority.Sealed.OnBytes.Form (G.static C) V) (D' : Form G V), Matches D D' →
  ∀ i l xs, through (fun d => d.step i D' (upKept l)) ({} : Desk G V) (xs.map upGiven) =
    carried MoulinMajority.Sealed.OnBytes.Want.up downWant (fun y => (y.1.map upWord, y.2.up)) (through (fun d => d.step i D l) ({} : MoulinMajority.Sealed.OnBytes.Desk _ V) xs)
/-- The formats of a setting match those of its static setting, and each static setting is the static setting of a setting with any set-up. -/
def SettingsMatch : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type),
  (∀ (N : Setting G V) driver, Matches (N.static C driver).form N.form) ∧
  ∀ (N₀ : MoulinMajority.Sealed.OnBytes.Setting (G.static C) V) driver, ∃ N : Setting G V, N.driver = driver ∧ N.static C N₀.driver = N₀
/-- The value at a point is the static value at each table. The order for a bid is the static order. A step on bytes is the static step at each table, with no notes
on either side. The test of a signature is the static test. -/
def SameBytes : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (N : Setting G V) driver, let N₀ := N.static C driver
  (∀ x, AtTables upOctet downOctet id (N₀.value x) (downPoint x <$> N.value x.up)) ∧
  (∀ pub b, N.order (pub.map (·.up)) b.up = carried upOctet downOctet (·.up) (N₀.order pub b)) ∧
  (∀ i n x (s : (MoulinMajority.Sealed.OnBytes.onBytes N₀).State),
    AtTables (Sum.map upOctet id) (downCall downOctet) upMoved ((MoulinMajority.Sealed.OnBytes.onBytes N₀).step i n x () s)
      ((onBytes N).step i n (upBidden x) () (upStore s.1, s.2.up)) ∧
    Leaves (·.1.2 = []) ((MoulinMajority.Sealed.OnBytes.onBytes N₀).step i n x () s)) ∧
  ∀ pub pub' k m σ, (onBytes N).verify pub' k m σ = carried upOctet downOctet id ((MoulinMajority.Sealed.OnBytes.onBytes N₀).verify pub k m σ)
/-- At each table, a machine on bytes that starts with no process says the words of the static machine on each list of commands and bids, and its state is a translation. -/
def SameByteRuns : Prop := ∀ (G : Setup) (C : Finset (Party G)) (V : Type) (N : Setting G V) driver i store xs,
  AtTables (Sum.map upOctet id) (downCall downOctet) (fun y => (y.1.map fun w => (upWord w.1, []), upStore y.2.1, y.2.2.up))
    (through (fun s x => (MoulinMajority.Sealed.OnBytes.onBytes (N.static C driver)).step i 0 x () s) (store, {}) xs)
    (through (fun s x => (onBytes N).step i 0 x () s) (upStore store, {}) (xs.map upBidden))
end MoulinMajority.Adaptive.Sealed.OnBytes
