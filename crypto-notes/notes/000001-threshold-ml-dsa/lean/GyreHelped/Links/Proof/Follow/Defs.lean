import GyreHelped.Links.Proof.Steps
import GyreHelped.Engine.Proof.Steps
import Common.Tools.Prog
/-! # Game A and game I side by side, on whole tables

On a whole table, the code of each move but the first two steps of the links draws nothing, so both games are functions of their
states (`opL`, `opR`). `Sim` runs two programs side by side until game A is bad, `Wire` is what the two hosts share between
calls, and `Rel` ties the parties, their shadows and the ideal game's state between moves. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators ENNReal

/-! ## Programs as functions -/
section Eval
variable {Z Q α β σ : Type} {V : Z → Type} {R : Q → Type}
/-- The result of a program on a whole table, with some value for each draw. -/
def eval (g : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw l k => eval g (k l.support_nonempty.some)
  | .ask z k => eval g (k (g z))
/-- The result of a program under a host that is a function. -/
def exec (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw l k, s => exec h (k l.support_nonempty.some) s
  | .ask x k, s => exec h (k (h x s).1) (h x s).2
end Eval

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}
/-- All that stays fixed along the two runs. -/
structure Ctx (p : Setup) (L : Layer.LockField) (κ : Capsule Key) where
  (cap : Cap p) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (z : Seeds p L κ cap.runs) (ω : Table p L)
  (g : (x : Deep p L κ) → x.Out) (ok : p.Ok)
/-- The states of both hosts: the books, the ghost record, the simulator's record and the ideal game's state. -/
structure St (p : Setup) (L : Layer.LockField) (κ : Capsule Key) where
  (b : (net p L).Book κ) (u : Ghost p L κ) (b' : (net p L).Book κ) (c : Core p) (I : Engine.State p L)
namespace Ctx
variable (X : Ctx p L κ)
/-- The hash on the whole table. -/
def h (y : Node p) : Digest := X.g (.inl (.inl (.hash y)))
/-- The table of game A. -/
def far (w : Far p L κ) : w.Out := eval X.g (down X.ω w)
def opL (x : Call p L κ) (u : (net p L).Book κ × Ghost p L κ) : x.Reply × (net p L).Book κ × Ghost p L κ :=
  eval X.far (hostA X.cap X.z x u)
def opR (x : Call p L κ) (v : ((net p L).Book κ × Core p) × Engine.State p L) :
    x.Reply × ((net p L).Book κ × Core p) × Engine.State p L := eval X.g (hostI X.cap X.H X.E X.sl X.z X.ω x v)
/-- The ideal game's answer to a move, on the whole table. -/
def ideal (mv : Engine.Move p L) (I : Engine.State p L) : mv.Reply × Engine.State p L := eval X.g (answerD (κ := κ) X.H X.E X.sl X.ω mv I)
/-- `c` in game A and `c'` in game I, from the states `w`, end in results and states that meet `P`, unless game A is then bad. -/
def Sim {α β : Type} (c : Code p L κ α) (c' : Code p L κ β) (w : St p L κ) (P : α → β → St p L κ → Prop) : Prop :=
  let l := exec X.opL c (w.b, w.u); let r := exec X.opR c' ((w.b', w.c), w.I)
  ¬ l.2.2.bad → P l.1 r.1 ⟨l.2.1, l.2.2, r.2.1.1, r.2.1.2, r.2.2⟩
end Ctx

/-! ## The record -/

/-- The run to which a meaning belongs. -/
def Meaning.run : Meaning p → Run p
  | .key r _ | .stray r => r | .batch b _ => b.run | .label b => b.rid.run
  | .d1 d => d.1.1.rid.run | .d2 d => d.1.1.rid.run | .d3 d => d.1.1.rid.run
/-- The run that an input under a key names. -/
def Core.runIn (c : Core p) : Value p ⊕ Text p → Option (Run p)
  | .inl (.keyDeal r _) | .inl (.key r) | .inl (.blind r) | .inr (.keyEcho r _) | .inr (.sealed r ..) | .inr (.kid r _)
  | .inr (.toHolder r ..) => some r
  | .inl (.deal d _) | .inl (.handoff d _) | .inl (.pad1 d) | .inl (.pad2 d) | .inl (.pad3 d) | .inl (.draw d)
  | .inr (.echo d _) | .inr (.label d) => (c.get d).map (·.run)
/-- A later record: meanings, inputs and names of keys stay, and the lists of nonces grow. -/
structure Core.Le (c c' : Core p) : Prop where
  get : ∀ d m, c.get d = some m → c'.get d = some m
  hashed : ∀ y ∈ c.hashed, y ∈ c'.hashed
  kids : ∀ r k, c.kids r = some k → c'.kids r = some k
  starts : c.starts <+: c'.starts
  nonces : c.nonces <+: c'.nonces
/-- What the two hosts share between calls, while game A is not bad. -/
structure Wire (X : Ctx p L κ) (w : St p L κ) : Prop where
  good : ¬ w.u.bad
  core : w.u.core = w.c
  ends : w.b'.ends = w.b.ends
  made : w.b'.made = w.b.made
  count : w.b'.nonces = w.b.nonces
  started : w.b'.started = w.b.started
  honest : ∀ r a, w.b.ends r a matches .idle ∨ a ∈ (net p L).honest
  seen : ∀ y, y ∈ w.c.hashed ↔ .inl (.hash y) ∈ w.u.seen
  outs : ∀ y ∈ w.c.hashed, (y, X.h y) ∈ w.u.made
  inj : ∀ y ∈ w.c.hashed, ∀ y' ∈ w.c.hashed, X.h y = X.h y' → y = y'
  means : ∀ e ∈ w.c.means, ∃ y ∈ w.c.hashed, X.h y = e.1
  /-- The meaning that an input got at its first hash is the one that it would get now. -/
  current : ∀ y ∈ w.c.hashed, w.c.get (X.h y) = w.c.meaning X.cap y
  apart : ∀ d d' m, w.c.get d = some m → w.c.get d' = some m → (∀ r, m ≠ .stray r) → d = d'
  fresh : ∀ a n, .inr (.inr (.nonce a n)) ∈ w.u.seen → n < w.b.nonces
  starts : ∀ y ∈ w.c.starts, (party (.inl y.1), y.2.2) ∈ w.u.drawn ∧ (w.c.kids y.2.1).isSome
  nonces : ∀ y ∈ w.c.nonces, (party (.inr y.1), y.2.2) ∈ w.u.drawn ∧ (w.c.kids y.2.1).isSome
  startsOnce : (w.c.starts.map fun y => (y.1, y.2.2)).Nodup
  noncesOnce : (w.c.nonces.map fun y => (y.1, y.2.2)).Nodup
  kids : ∀ r k, w.c.kids r = some k → ∃ dg pk, .kid r dg pk ∈ w.c.hashed ∧ X.h (.kid r dg pk) = k.1
  keyed : ∀ d b V, w.c.get d = some (.batch b V) → (w.c.kids b.run).isSome
  /-- Each input that an honest pair used names the run in which it was used, so there is no clash. -/
  used : ∀ e ∈ w.b.used, w.c.runIn e.2.2.2 = some e.1
/-- A stretch of calls that leaves the ends, the nonces and names of keys and the ideal state alone, and makes only MACs in `T`. -/
structure Calm (T : Set ((net p L).Hidden κ)) (w w' : St p L κ) : Prop where
  le : w.c.Le w'.c
  starts : w'.c.starts = w.c.starts
  nonces : w'.c.nonces = w.c.nonces
  kids : w'.c.kids = w.c.kids
  ends : w'.b.ends = w.b.ends
  made : ∀ e ∈ w'.b.made, e ∈ w.b.made ∨ e ∈ T
  keeps : ∀ e ∈ w.b.made, e ∈ w'.b.made
  I : w'.I = w.I

/-! ## The parties, their shadows and the ideal game -/

/-- Streams with corrupt peers alone. -/
def mask (f : Role p → ℕ → Fq) : Role p → ℕ → Fq := fun b => if b.Bad then f b else 0
/-- The shadow of a process. -/
def Proc.face {k : ℕ} (x : Proc p L k) : Proc p L k :=
  { x with core := { x.core with dealNamed := x.core.dealNamed.map mask, takeNamed := x.core.takeNamed.map mask }, key := 0, blind := 0 }
def Take.face (y : Take p L) : Take p L := { y with masks := fun g a => if a ∈ p.Ch then y.masks g a else 0 }
/-- The public part of a stored key. -/
def Stored.bare (k : Stored p L) : Digest × Rho × Vec 6 Fq := (k.1, k.2.2)
/-- `t` is the shadow of `s`. -/
structure Shadow (s t : State p L) : Prop where
  batches : t.batches = s.batches.map Proc.face
  keys : t.keys = s.keys.map Proc.face
  takes : t.takes = s.takes.map Take.face
  accepted : (t.accepted.map fun e => (e.1, e.2.1, e.2.2.bare)) = s.accepted.map fun e => (e.1, e.2.1, e.2.2.bare)
  born : t.born = s.born
  spent : t.spent = s.spent
  nonces : t.nonces = s.nonces
  msg1 : t.msg1 = s.msg1
  e2 : t.e2 = s.e2
  v3 : t.v3 = s.v3
  chain : t.chain = s.chain
/-- The ideal game's process for a batch process. -/
def Core.batchProc (c : Core p) (x : Proc p L p.κ) : Engine.Proc p p.κ :=
  { x.face.core with nonces := (x.rid.bind c.get).bind fun | .batch b [] => some b.nonces | _ => none }
/-- The streams that a process read with honest peers are the table's, in the dealing `d`. -/
structure TrueStreams (ω : Table p L) {k : ℕ} (x : Proc p L k) (d : Dealing p) : Prop where
  out : ∀ i < x.core.dealNamed.length, ∀ b, ¬ b.Bad → (b.isLeft ∨ x.rid = none ∧ i = 0 ∧ p.settingA = false) →
    x.core.dealNamed.getD i 0 b = ω.streams x.core.run d i x.core.party b
  inn : ∀ i < x.core.takeNamed.length, ∀ a, ¬ a.Bad → (a.isLeft ∨ x.rid = none ∧ i = 0 ∧ p.settingA = false) →
    x.core.takeNamed.getD i 0 a = ω.streams x.core.run d i a x.core.party

section Rel
variable (X : Ctx p L κ) (w : St p L κ)
/-- `kid` is the name of the key of run `r` made at the view `V`. -/
def Named (r : Run p) (V : List (Input 1)) (kid : Digest) (pk : Rho × Vec 6 Fq) : Prop :=
  ∃ dg, .kid r dg pk ∈ w.c.hashed ∧ X.h (.kid r dg pk) = kid ∧ w.c.get dg = some (.key r (Input.hashed V))
/-- Helper `j` stood at its last echo of run `r` at the view `V` with the result `o`, named the key `kid` and made its echo. -/
def LastEcho (j : Fin p.M) (r : Run p) (V : List (Input 1)) (kid : Digest) (x : Engine.Proc p 1) (o : KeyOut p L X.sl) : Prop :=
  w.I.keyProc (.inl j) r = some x ∧ V <+: x.view ∧ x.keyAt X.E X.sl X.ω V = .echo (.pass o) ∧ Named X w r V kid (o.rho, o.t) ∧
    (j, .keyEcho r V) ∈ w.I.said ∧ (j ∈ p.first → w.c.kids r = some (kid, V))
/-- What a MAC that helper `j` made for the honest party `b` in run `r` says of the ideal game's log. -/
def Vouches (r : Run p) (j : Fin p.M) (b : Party p) : Text p → Prop
  | .echo rid dg => ∃ R V, w.c.get rid = some (.batch R []) ∧ w.c.get dg = some (.batch R (Input.hashed V)) ∧ (j, .echo R V) ∈ w.I.said
  | .keyEcho r' dg => r' = r ∧ ∃ V, w.c.get dg = some (.key r (Input.hashed V)) ∧ (j, .keyEcho r V) ∈ w.I.said
  | .sealed r' dg v => r' = r ∧ ∃ V, w.c.get dg = some (.key r (Input.hashed V)) ∧ (j, .sealed r V v) ∈ w.I.said
  | .kid r' kid => r' = r ∧ ∃ V x o, LastEcho X w j r V kid x o
  | .toHolder r' kid pk y m => r' = r ∧ ∃ i V x o, b = party (.inr i) ∧ LastEcho X w j r V kid x o ∧ pk = (o.rho, o.t) ∧
      y = (x.toHolders X.sl X.ω o).headD [] ∧ m = (x.toHolders X.sl X.ω o).getD (i.val + 1) [] ∧ (j, .toHolder r V i) ∈ w.I.said
  | .label lab => ∃ lb, w.c.label lab = some lb ∧ (j, .label lb) ∈ w.I.said
/-- A batch process. -/
structure BatchTie (x : Proc p L p.κ) : Prop where
  kid : ∃ k, w.c.kids x.core.run = some k ∧ x.kid = some k.1
  made : ∀ n ∈ x.made, n ≤ x.core.view.length
  unjoined : x.rid = none → x.made = []
  joined : ∀ rid ∈ x.rid, ∃ ns, w.c.get rid = some (.batch ⟨x.core.run, x.core.task, ns⟩ []) ∧
    w.c.get x.dg = some (.batch ⟨x.core.run, x.core.task, ns⟩ (Input.hashed x.core.view)) ∧
    TrueStreams X.ω x (.inl (x.core.task, ns)) ∧ (x.core.view.length ∈ x.made → ∀ j, x.core.party = .inl j →
      (j, .echo ⟨x.core.run, x.core.task, ns⟩ x.core.view) ∈ w.I.said)
/-- A process of key generation. -/
structure KeyTie (x : Proc p L 1) : Prop where
  rid : x.rid = none
  linked : w.b.ends x.core.run (party x.core.party) matches .linked ..
  dg : w.c.get x.dg = some (.key x.core.run (Input.hashed x.core.view))
  streams : TrueStreams X.ω x (.inr ())
  own : x.core.dealNamed ≠ [] → (∀ i ∈ holderOf x.core.party, x.key = X.ω.key x.core.run i) ∧
    ∀ a, x.core.party = .inl a → x.blind = X.ω.blind x.core.run a
  made : ∀ n ∈ x.made, n ≤ x.core.view.length
  said : x.core.view.length ∈ x.made → ∀ j, x.core.party = .inl j →
    (∀ k, x.face.core.keyAt X.E X.sl X.ω x.core.view = .echo k →
      (j, .keyEcho x.core.run x.core.view) ∈ w.I.said ∧ ∀ o, k = .pass o → x.kid.isSome) ∧
    ∀ v k, x.face.core.keyAt X.E X.sl X.ω x.core.view = .sealed v k →
      (j, .sealed x.core.run x.core.view (v.map (·.1))) ∈ w.I.said
  kid : ∀ kid ∈ x.kid, ∃ j V o, x.core.party = .inl j ∧ LastEcho X w j x.core.run V kid x.face.core o
  passed : (firstPass (x.face.core.keyAt X.E X.sl X.ω) x.core.view).isSome → ∃ k, w.c.kids x.core.run = some k ∧ x.kid = some k.1
/-- A take. -/
structure TakeTie (y : Take p L) (lb : Label p) : Prop where
  label : w.c.label y.lab = some lb
  run : lb.rid.run = y.run
  groups : lb.req.groups = y.rq.groups
  signers : lb.req.signers = y.rq.signers
  senders : lb.req.senders = y.rq.senders
  pub : lb.pub = y.pub
  masks : ∀ g ∈ y.rq.groups, ∀ a ∈ y.rq.senders, a ∉ p.Ch → y.masks g a = X.g (.inr (.stream lb g a y.i))
/-- The coins in the ideal game's views are the table's. -/
structure Coins (I : Engine.State p L) : Prop where
  batch : ∀ x ∈ I.batches, ∀ ns, x.nonces = some ns → ∀ V r, V ++ [.coin r] <+: x.view → ∃ t k, x.signAt X.E X.ω V = .coin t k ∧
    r = X.g (.inr (.coin (.inl (⟨x.run, x.task, ns⟩, Input.hashed V), t)))
  key : ∀ x ∈ I.keys, ∀ V r, V ++ [.coin r] <+: x.view → ∃ t k, x.keyAt X.E X.sl X.ω V = .coin t k ∧
    r = X.g (.inr (.coin (.inr (x.run, Input.hashed V), t)))
/-- What holds between moves. -/
structure Rel (s t : State p L) : Prop where
  wire : Wire X w
  shadow : Shadow s t
  reached : Reached X.H X.E X.sl X.ω w.I
  coins : Coins X w.I
  batches : w.I.batches = s.batches.map w.c.batchProc
  keys : w.I.keys = s.keys.map (·.face.core)
  born : w.I.born = s.born
  spent : w.I.spent = s.spent
  nonces : w.I.nonces = s.nonces.map fun e => (e.1, e.2.2.2)
  accepted : (w.I.accepted.map fun e => (e.1, e.2.1)) = s.accepted.map fun e => (e.1, e.2.1)
  takes : List.Forall₂ (fun y e => e.1 = y.i ∧ TakeTie X w y e.2.1 ∧ e.2.2 = y.face.masks) s.takes w.I.takes
  starts : (w.c.starts.map fun e => (Sum.inl e.1, e.2)) = s.batches.map fun x => (x.core.party, x.core.run, x.nonce)
  issued : w.c.nonces = s.nonces.map fun e => (e.1, e.2.1, e.2.2.1)
  caps : s.batches.length ≤ X.cap.n ∧ s.keys.length ≤ X.cap.n ∧ s.nonces.length ≤ X.cap.n
  batch : ∀ x ∈ s.batches, BatchTie X w x
  key : ∀ x ∈ s.keys, KeyTie X w x
  kids : ∀ r k, w.c.kids r = some k → ∃ j ∈ p.first, ∃ x o, LastEcho X w j r k.2 k.1 x o
  stored : ∀ e ∈ s.accepted, holderKey X.E X.sl X.ω w.I e.1 e.2.1 = some e.2.2.2 ∧ ∃ V, w.c.kids e.2.1 = some (e.2.2.1, V)
  storedOnce : (s.accepted.map fun e => (e.1, e.2.1)).Nodup
  made : ∀ r a b z, .tag r a b z ∈ w.b.made → ∃ j, j ∉ p.Ch ∧ a = party (.inl j) ∧ Vouches X w r j b z
  rounds : ∀ y ∈ s.takes, ∀ lb ∈ w.c.label y.lab, ∀ g l, w.I.msg1 (lb, g, l) y.i = s.msg1 (y.i, y.run, y.lab, g, l) ∧
    w.I.e2 (lb, g, l) y.i = s.e2 (y.i, y.run, y.lab, g, l) ∧ w.I.v3 (lb, g, l) y.i = s.v3 (y.i, y.run, y.lab, g, l)
  chain : ∀ a m, s.msg1 a = some m → ∃ lb ∈ w.c.label a.2.2.1, w.c.get (s.chain a) =
    some ((s.e2 a).elim (.d1 ((lb, a.2.2.2), m)) fun e => .d2 ((lb, a.2.2.2), m, e))
  begun : ∀ a, (s.msg1 a).isSome → (s.took a).isSome
  order : (∀ a, (s.e2 a).isSome ∨ (s.v3 a).isSome → (s.msg1 a).isSome) ∧
    ∀ a j, (w.I.e2 a j).isSome ∨ (w.I.v3 a j).isSome → (w.I.msg1 a j).isSome
  dealt : ∀ e ∈ s.accepted, ∃ x ∈ s.keyProc (.inr e.1) e.2.1, x.core.dealNamed ≠ []
end Rel

/-- One move keeps `Rel` and gives one answer, unless game A is then bad. -/
def Moves (X : Ctx p L κ) (mv : Move p L κ) : Prop := ∀ w s t, Rel X w s t →
  X.Sim (answerWith (fun _ => True) X.cap.n X.H X.E X.sl mv s) (answerWith Role.Bad X.cap.n X.H X.E X.sl mv t) w
    fun a b w' => a.1 = b.1 ∧ Rel X w' a.2 b.2
end GyreHelped.Links
