import SeedEngine.Statement.Simulator

/-! # The engine on seeds: an honest batch passes

An environment that follows the protocol. It names any known streams, stores the lasting wires, runs the honest code for the
corrupt targets on the known streams, and adds messages as an honest coordinator does. At a sum place it replies by any rule.
In the real world all honest targets then pass, with one digest and points of degree `f` of the outputs of the run on values,
unless a public test or a tie fails on that run, or the coin of a level meets a node.

**Model.** The batch is the first one of the game, so it has no carried wire and each call of the chain is new. No clash of
digests can stop it. The claim holds for all hidden streams. Own claims need no premise, since all parties run honest code
(`Program.Meets`). The claim asks that each list of salts that honest targets can draw has a name, and that each reply that honest
code can give has a string that reads as it. So a profile may refuse all other lists and replies (`Witness.GameStrict`). For packed
places it asks that the coordinator can read each value back from the element of its slot, which fails for the zero way. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

namespace Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- What the environment fixes before the batch. -/
structure Plan where
  prog : G.Program
  known : G.Table
  /-- The lasting wires that it stores. -/
  lasting : G.Store
  priv : G.H → G.Priv
  /-- The salts of parties that draw none in the game, and the input that names the batch for each list of salts. -/
  salt : G.H → G.Dg
  name : (G.H → G.Dg) → G.Name
  source : (s : G.S) → G.Car s → G.Dg × G.Out s
  /-- The entry for round 1, from the early reads, and the entry for a later round, from the public values. -/
  first : G.H → G.Read → G.Entry
  entry : G.H → ℕ → G.Replies → G.Entry
  /-- The reply at a sum place, from the public values and the messages. -/
  rule : (p : G.Place) → G.Replies → (G.H → (G.kind (G.sort p)).V) → (G.kind (G.sort p)).V
  /-- The string for the reply to a round. -/
  write : ℕ → G.Msg → G.Str
  /-- The holder by whose steps the environment keeps the view. -/
  lead : G.H
  /-- The value of a packed place in the element of its slot. -/
  back : (p : G.Place) → (b : G.Bundle) → (G.carrier b).T → (G.kind (G.sort p)).V := fun _ _ _ => 0

/-- The message of a round in an answer. -/
def Sent.msg : G.Sent → G.Msg
  | .round m => m
  | _ => 0

/-- The messages of Verdict in an answer. -/
def Sent.toward : G.Sent → G.H → G.Ver
  | .verdict m => m
  | _ => 0

/-- One action for each element of a finite type, in turn. -/
def inTurn {Q ι β : Type} {R : Q → Type} [Fintype ι] (f : ι → Prog Q R β) : Prog Q R (ι → β) :=
  (fun a i => a (Fintype.equivFin ι i)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)

/-- The environment runs code that calls the hash. -/
def hashing {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : Prog G.Call (Call.Ans G) α := p.via fun z => call (Call.hash z)

/-- The replies that stand in a view: all but private ones. -/
def Program.inView (P : G.Program) (a : G.Replies) : G.Replies := fun p => if P.target p = none then a p else 0

namespace Plan
variable (X : G.Profile) (p : G.Plan)

/-- The holder is an honest target. -/
def Honest (j : G.H) : Prop := j ∈ p.prog.targets ∧ j ∉ G.corrupt

/-- The values of the batch, for the streams `t` under its name. -/
def hand (t : G.Sets → G.Stream) : G.Hand := ⟨t, fun _ _ => none, 0, p.lasting.at none⟩

/-- The replies `a` through round `r` are those of honest code. Here `d j` holds the padded terms of `j` at sum places, which add
up to the private terms and the wire. Notes are those of their owners, and all other replies are true. -/
def Follows (t : G.Sets → G.Stream) (a : G.Replies) (r : ℕ) : Prop :=
  let P := p.prog
  let h := p.hand t
  let e := P.inView a
  let y (j : G.H) (k : ℕ) := if k = 1 then p.first j (P.early j (Program.held j t)) else p.entry j k (P.pub (P.before k e))
  ∃ d : G.H → G.Replies, (∀ j x, ¬ (P.IsSum (.prog x) ∧ j ∈ P.senders (.prog x)) → d j x = 0) ∧ ∀ x, P.round x ≤ r →
    match P.role x with
    | .note j value => a x = value (P.own j h (p.priv j)) (P.pub (P.before (P.round x) e))
        fun x' => if P.round x' = P.round x then d j x' else 0
    | .sum S _ _ cut _ =>
      ∑ j ∈ S, d j x = ∑ j ∈ S, P.privately j (P.own j h (p.priv j)) e (y j (P.round x)) x + P.summed h e x ∧
      a x = p.rule x (P.pub (P.before (P.round x) e)) fun j => if j ∈ S then cut (d j x) else 0
    | _ => a x = P.truth h p.priv e x

/-- Honest code can give `m` as the reply to round `r`. At the places of link and check it may hold any values. -/
def Writes (r : ℕ) (m : G.Msg) : Prop :=
  p.prog.keep r m = m ∧ ∃ t a, p.Follows t a r ∧ ∀ x, p.prog.round x = r → m (.prog x) = p.prog.inView a x

/-- The request follows the profile and has no carried wire, private values are allowed, lasting wires are sharings of degree
`f`, strings read as they were written, and joined values read back. -/
structure Fits : Prop where
  /-- Honest targets draw any salts, and the plan holds the others. -/
  parse : ∀ ν, (∀ j, ¬ p.Honest j → ν j = p.salt j) → X.parse (p.name ν) = some ⟨p.prog, ν, p.source⟩
  fresh : ∀ s c, p.prog.reads s c = none
  allowed : ∀ j ∈ p.prog.targets, p.prog.allowed j (p.priv j)
  needs : ∀ s l, p.prog.needs s l → (p.lasting s l).isSome
  shared : ∀ s l v y, p.lasting s l = some (v, y) →
    v ∈ (G.kind s).W ∧ (G.kind s).pts.Shares ((G.kind s).slot (G.lasSlot s l)) Set.univ G.f y v
  read : ∀ r m, 1 ≤ r → r ≤ p.prog.last → p.Writes r m → X.read p.prog r (p.write r m) = some m
  back : ∀ x b, p.prog.bundle x = some b → ∀ τ : G.Replies,
    p.back x b (p.prog.joined b (fun x' => (G.kind _).up (τ x')) (p.prog.maskSlot x)) = τ x := by exact nofun

/-- One action for each honest target in turn, and the value `z` for all others. -/
def ask {β : Type} (z : β) (f : G.H → Prog G.Call (Call.Ans G) β) : Prog G.Call (Call.Ans G) (G.H → β) :=
  inTurn fun j => if p.Honest j then f j else pure z

/-- The run of a target with the salts `ν` and the view `v`. -/
def live (ν : G.H → G.Dg) (j : G.H) (v : G.View) : G.Live :=
  ⟨⟨p.prog, ν, p.source⟩, p.priv j, fun _ _ => none, 0, p.lasting.at (some j), v, 0, fun _ => none⟩

/-- All targets send. An honest one answers the call `f j`, and a corrupt one runs honest code on the known streams with the
entry `y j`. -/
def sends (ν : G.H → G.Dg) (v : G.View) (f : G.H → Prog G.Call (Call.Ans G) G.Sent) (y : G.H → G.Entry) :
    Prog G.Call (Call.Ans G) (G.H → G.Sent) :=
  inTurn fun j => if p.Honest j then f j else if j ∈ p.prog.targets then
    Prod.fst <$> hashing ((p.live ν j v).send X p.known j (y j)) else pure .stop

/-- The coordinator adds the messages of each place. At a sum place it follows the rule, on the public values `e`. For a packed
place it interpolates the messages of the bundle at the slot and reads the value back. -/
def gather (e : G.Replies) (o : G.H → G.Sent) : G.Msg
  | .prog x => if p.prog.IsSum (.prog x) then p.rule x e fun j => (o j).msg (.prog x) else
      ((p.prog.bundle x).map fun b => p.back x b ((G.carrier b).slots.decode p.prog.preparers
        (fun j => (o j).msg (.bundle b)) (p.prog.maskSlot x))).getD (∑ j, (o j).msg (.prog x))
  | y => ∑ j, (o j).msg y

/-- `n` rounds from the view `v` on, where `o` holds the messages and `a` the replies so far, private ones among them. -/
def rounds (ν : G.H → G.Dg) : ℕ → G.View → (G.H → G.Sent) → G.Replies →
    Prog G.Call (Call.Ans G) (G.Replies × Option (G.View × (G.H → G.Sent)))
  | 0, v, o, a => pure (a, some (v, o))
  | n + 1, v, o, a => do
    let P := p.prog
    let r := v.len + 1
    let m := p.gather (P.pub (P.before r a)) o
    let a' : G.Replies := fun x => if P.round x = r then m (.prog x) else a x
    let e := p.write r (P.keep r m)
    match ← hashing (advance call X P p.lead v (o p.lead).msg e) with
    | none => pure (a', none)
    | some v' => do
      let y (j : G.H) := p.entry j (r + 1) (P.pub (P.before (r + 1) a'))
      let o' ← p.sends X ν v' (fun j => call (Call.reply j 1 e (y j))) y
      rounds ν n v' o' a'

/-- Each honest target gets its private replies and the sum of the messages of Verdict toward it. Then the results are read. -/
def close (a : G.Replies) (o : G.H → G.Sent) : Prog G.Call (Call.Ans G) (G.H → Option G.Result) := do
  let _ ← p.ask (fun _ => ()) fun w => inTurn fun x => if p.prog.target x = some w then call (Call.aside w 1 x (a x)) else pure ()
  let _ ← p.ask () fun w => call (Call.verdict w 1 (∑ j, (o j).toward w))
  p.ask none fun w => call (Call.result w 1)

/-- The whole batch. It returns the name, the replies at the places of the program, and the results. -/
def run : Prog G.Call (Call.Ans G) (G.Dg × G.Replies × (G.H → Option G.Result)) := do
  let P := p.prog
  let _ ← call (Call.fix fun _ => p.known)
  let _ ← inTurn fun l : (s : G.S) × G.Las s => ((p.lasting l.1 l.2).map fun y => call (Call.store l.1 l.2 y.1 y.2)).getD (pure ())
  let d ← p.ask none fun j => call (Call.draw j)
  let ν (j : G.H) := (d j).getD (p.salt j)
  let rid : G.Dg ← call (Call.hash (.name (p.name ν)))
  let b ← p.ask none fun j => call (Call.start j (p.name ν) (p.priv j))
  let mac (j v : G.H) := ((b j).map (·.2 v)).getD (p.known.join rid j v)
  let o ← p.sends X ν ⟨rid, []⟩ (fun v => call (Call.join v 1 (∑ j ∈ P.targets.erase v, mac j v) (p.first v)))
    fun j => p.first j (P.early j (Program.held j (p.known.src rid)))
  let y ← p.rounds X ν P.last ⟨rid, []⟩ o 0
  match y.2 with
  | none => pure (rid, y.1, fun _ => none)
  | some z => (rid, y.1, ·) <$> p.close y.1 z.2

variable (t : G.Sets → G.Stream)

/-- On replies of honest code a public test fails, or a tie is false at the end. -/
def Refused (a : G.Replies) : Prop :=
  let P := p.prog
  (∃ r, 1 ≤ r ∧ r ≤ P.depth ∧ p.Follows t a r ∧ ¬ P.test r (P.pub (P.before (r + 1) a))) ∨
  (p.Follows t a P.depth ∧ P.Linked ∧ P.gap (p.hand t) (P.inView a) ≠ 0)

/-- The replies are those of honest code and form the run on values. All honest targets have passed with one digest, the public
values of the run, their private replies, and points of degree `f` of its outputs. -/
def Passed (rid : G.Dg) (a : G.Replies) (out : G.H → Option G.Result) : Prop :=
  let P := p.prog
  let h := p.hand t
  let e := P.run h p.priv (P.inView a) P.span
  p.Follows t a P.span ∧ P.inView a = e ∧ ∃ (g : G.Dg) (y : G.Outs),
    (∀ s o u, P.out s o = some u →
      (G.kind s).pts.Shares ((G.kind s).slot u.wire.slot) Set.univ G.f (y s o) (P.wire u.wire none h e)) ∧
    ∀ j, p.Honest j → out j = some ⟨g, P.showing j e fun x => some (a x), fun s o => (P.out s o).map fun u =>
      ⟨u.tag.map fun b => ⟨rid, b, u.wire.slot, u.knows⟩, y s o j, if j ∈ u.knows then some (P.wire u.wire none h e) else none⟩⟩

/-- A bound on all calls of the batch. -/
def calls : ℕ :=
  let n := Fintype.card G.H
  2 + Fintype.card ((s : G.S) × G.Las s) + n * (4 + Fintype.card G.Place) + (p.prog.last + 1) * ((n + 1) * (2 + n * parts G.deep))

end Plan

/-- The first state of the honest parties, for the hidden streams `hid`. -/
def Real.first (hid : G.Table) : G.Real :=
  ⟨hid, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩

/-- The chance that the coin of some level meets a node: `15 / k` for each level of each ring. -/
def Program.nodeChance (P : G.Program) : ℝ≥0∞ := ∑ c, (P.blocks c).length * (15 / residues (G.ring c).Λ)

/-- The chance that the replies of the batch are refused, over uniform hidden streams and pads in the real world. -/
def Plan.refusal (X : G.Profile) (p : G.Plan) : ℝ≥0∞ := mean (unif G.Table) fun hid =>
  mean (lawWith (real X).answer (p.run X) (Real.first hid, fun _ => none)) fun r =>
    ind (p.Refused ((hid.mix p.known).src r.1.1) r.1.2.1)

end Setting
open Setting

/-- **An honest batch passes.** For all hidden streams, the honest targets pass, or a public test or a tie fails on the replies
of honest code, but for the chance that the coin of a level meets a node. -/
def Passes : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (N : G.Matching) (p : G.Plan), p.prog.Good N X → p.Fits X →
  ∀ hid : G.Table, mean (lawWith (real X).answer (p.run X) (Real.first hid, fun _ => none)) (fun r =>
    let t := (hid.mix p.known).src r.1.1
    ind (¬ (p.Passed t r.1.1 r.1.2.1 r.1.2.2 ∨ p.Refused t r.1.2.1))) ≤ p.prog.nodeChance

/-- **With tests and ties that hold.** If no replies of honest code are refused, all honest targets get a result in the real
world, but for the chance that the coin of a level meets a node. -/
def PassesAlways : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (N : G.Matching) (p : G.Plan), p.prog.Good N X → p.Fits X →
  (∀ t a, ¬ p.Refused t a) →
    mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance

/-- **With tests and ties that may fail.** All honest targets get a result in the real world, but for the chance of a node and the
chance that the replies are refused. -/
def PassesMostly : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (N : G.Matching) (p : G.Plan), p.prog.Good N X → p.Fits X →
  mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance + p.refusal X

/-- **A bound on refusals from the streams alone.** Under each name, let a uniform stream of `C⁺` allow refused replies with chance
at most `δ`, whatever the padded terms are. Then the replies are refused with chance at most `δ`. The claim gives nothing where some
padded terms fail a test on all streams, as with a test that reads notes on padded terms. -/
def RefusalBound : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (p : G.Plan) (δ : ℝ≥0∞),
  (∀ rid, mean (unif G.Stream) (fun a => ind (∃ e, p.Refused (pick a (p.known.src rid)) e)) ≤ δ) → p.refusal X ≤ δ

/-- **In the ideal world too.** The simulator lets the honest targets pass, but for these two chances and the bound of the theorem
at the calls of the batch and one name. -/
def PassesIdeal : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) → ∀ p : G.Plan, p.Fits X →
    mean ((ideal X M).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance + p.refusal X + .ofReal (bound X ⟨p.calls, p.calls, p.calls, p.calls, 1⟩ k link)

end SeedEngine
