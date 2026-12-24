import Ml87.Glaze.Moulin.Engine.Party
-- A copy of `Moulin.Engine.Network`, cut to what is used here, with no constant changed.
/-! # The network game, and what the ideal functionality reads

The adversary holds the coordinator and the corrupt parties. It gets the common string, starts runs at honest parties
and moves each on by a reply of its choice. When the first honest party `i₀` of a session passes the final check, the
outputs of all its honest parties enter the later game in one call.

*Ideal:* a digest is the task with the list of common replies, a tag of echo broadcast is an entry of a log, a nonce is the number of its run, which a first
reply can list only after the start, a private
message between honest parties shows nothing, and tosses are uniform values that show once all honest parties have
tagged one digest.

*More than the protocol gives:* a run that has not sent its final echo shows all its first draws on request and then ends, parties
approve each run, and a refused final call may come again. The game keeps its caps by refusing calls. -/
open Common Common.Coin Moulin.Sampler
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup} {α Q' : Type} {R : Q' → Type}

/-- A share for each party and for the coordinator (`none`), and a public constant. -/
def Sh (G : Setup) : Type := (Option (Party G) → Fp) × Fp
instance : AddCommGroup (Sh G) := inferInstanceAs (AddCommGroup (_ × _))
instance : Module Fp (Sh G) := inferInstanceAs (Module Fp (_ × _))
/-- The share of a party, or of the coordinator (`none`). -/
def part (o : Option (Party G)) : Sh G →ₗ[Fp] Fp := LinearMap.proj o ∘ₗ LinearMap.fst Fp _ _
/-- The public constant. -/
def constant : Sh G →ₗ[Fp] Fp := LinearMap.snd Fp _ _
/-- The share of party `j`. The least party of `P` takes the constant. -/
def share (P : Finset (Party G)) (j : Party G) : Sh G →ₗ[Fp] Fp := part (some j) + if ∀ i ∈ P, j ≤ i then constant else 0

/-- The outputs of a session: its task, the public values, and for each party its shares, what was dealt to it and its own
wide masks. -/
structure Outputs (G : Setup) where
  (t : Task G) (told : List Fp) (shares : Party G → List Fp) (given : Party G → Dealt) (wide : Party G → Low → ℤ)

/-- From `h₀` the program opens the values `seen` and ends with `b`, having heard `h`. A reply may hold more values than the step opens, and
`seen` does not list them. -/
def Rounds.Ran {β : Type} : Rounds G β → Heard G → List (Form × Fp) → β → Heard G → Prop
  | .done b', h₀, seen, b, h => seen = [] ∧ b = b' ∧ h = h₀
  | .step toss say v k, h₀, seen, b, h => ∃ g y vals rest, v.length ≤ vals.length ∧ seen = v.zip vals ++ rest ∧
    let h' : Heard G := ⟨if toss then g else h₀.g, if say then y else h₀.y, vals⟩; (k h').Ran h' rest b h
/-- An account of a session: the program with what it opened, the shares `σ` and inputs `lo` of all holders but `i₀ = h`,
and the errors `off` on dealt values. -/
structure Account (G : Setup) where
  (t : Task G) (L : Layout G) (h : Party G) (cells : Fin 192 → Cell → Fp) (g₀ : Coin) (seen : List (Form × Fp))
  (last : Heard G) (σ : Option (Party G) → Var → Fp) (lo : Option (Party G) → Inputs) (off : Party G → Dealt)
/-- The secrets of a session: the values of all random cells, and the inputs of `i₀`. -/
abbrev Secrets := (Spot → Fp) × Inputs
/-- Their distribution before any message: uniform, with wide masks from a discrete Gaussian. -/
def prior : PMF Secrets := do
  let a ← PMF.uniformOfFintype (Spot → Fp)
  let c ← PMF.uniformOfFintype ((Fin 127 → Place → Fp) × (Fin 127 → Low → Fq))
  let w ← each 1301 fun _ => gauss (spread 13.2 (weights 13 0)) 0
  pure (a, c.1, c.2, w)
/-- The account is well formed, and the program runs to `out` on the opened values. -/
def Account.Ok (a : Account G) (out : Results) : Prop := G.Ok ∧ a.t.Ok ∧ a.L.Fits a.t ∧ a.h ∈ a.t.old \ G.C ∧
  (∀ j ∉ a.t.old, a.σ (some j) = 0 ∧ a.lo (some j) = 0) ∧ (a.L.run a.cells a.g₀).Ran ⟨a.g₀, 0, []⟩ a.seen (some out) a.last
/-- The shares of the formula `f` on the secrets `u`. The share of `i₀` is what is left. -/
def Account.name (a : Account G) (u : Secrets) (f : Form) : Sh G :=
  (fun o => f.on (if o = some a.h then a.L.exact u.1 - ∑ o' with o' ≠ some a.h, a.σ o' else a.σ o), f.2)
/-- The inputs of holder `o`. -/
def Account.loose (a : Account G) (u : Secrets) (o : Option (Party G)) : Inputs := if o = some a.h then u.2 else a.lo o
/-- What holder `o` deals to receiver `i`, or to the point 0. -/
def Account.dealt (a : Account G) (u : Secrets) (o i : Option (Party G)) : Dealt := a.t.to.elim 0 fun ρ =>
  (fun p => (a.name u (base a.L a.t p)).1 o + ∑ e ∈ range (G.t ρ - 1), i.elim 0 node ^ (e + 1) * nth (a.loose u o).1 e p,
   fun l => ((a.loose u o).2.2 l : Fq) + ∑ e ∈ range (G.t ρ - 1), i.elim 0 nodeq ^ (e + 1) * nth (a.loose u o).2.1 e l)
/-- What receiver `i` holds: the sum of the dealings and its error. -/
def Account.holds (a : Account G) (u : Secrets) (i : Party G) : Dealt :=
  ∑ o ∈ insert none (a.t.old.image some), a.dealt u o (some i) + a.off i
/-- The dealt values at the point 0. -/
def Account.zero (a : Account G) (u : Secrets) : Dealt := ∑ o ∈ insert none (a.t.old.image some), a.dealt u o none
/-- Each sum that an honest receiver announced is true on what it holds. -/
def Says (ρ : ℕ) (g : Coin) (v : Party G → Dealt) (y : Party G → Fin 6 → Fp) : Prop := ∀ i ∈ G.on ρ \ G.C, said g (v i) = y i
/-- The secrets `u` fit the view: opened values and announced sums are true, and `i₀` deals to each corrupt receiver what
it deals on `u₀`. -/
def Account.Agrees (a : Account G) (u₀ u : Secrets) : Prop :=
  (∀ p c, a.L.Shown a.t p c → a.cells p c = a.L.exact u.1 (.inr (p, c))) ∧
  (∀ y ∈ a.seen, y.2 = y.1.on (a.L.exact u.1) + y.1.2) ∧ ∀ ρ ∈ a.t.to,
    Says ρ a.last.g (a.holds u) a.last.y ∧ ∀ c ∈ G.on ρ ∩ G.C, a.dealt u (some a.h) (some c) = a.dealt u₀ (some a.h) (some c)
/-- The outputs on the secrets `u`. -/
def Account.entry (a : Account G) (u : Secrets) (out : Results) : Outputs G :=
  ⟨a.t, out.told, fun j => out.held.map fun f => share a.t.old j (a.name u f), a.holds u, fun j => (a.loose u (some j)).2.2⟩

/-- The two calls of the functionality: a toss, once the dealt values are named, and the final call with an account,
secrets and outputs. -/
inductive IdealCall (G : Setup) | toss (ρ : ℕ) (v : Points G) | final (a : Account G) (u : Secrets) (out : Results)
/-- A toss, or the reply of the later game. A refused call gives `none`. -/
abbrev IdealCall.Reply (T : Type) : IdealCall G → Type | .toss .. => Option Coin | .final .. => Option T
/-- The calls of a later game. `outer` marks those that a real adversary may make, and `box` makes a call of the
functionality. -/
structure Face (G : Setup) where
  (Q W I T : Type) (R : Q → Type) (outer : Q → Prop) (box : Option W → (x : IdealCall G) → Coin.Prog Q R (x.Reply T))
/-- A later game as programs of the engine's kind. -/
structure Upper (F : Face G) where
  (σ : Type) (init : M (F.I × σ)) (answer : (x : F.Q) → σ → M (F.R x × σ))
  (enter : F.W → Outputs G → σ → M (Option F.T × σ))

variable (H : Bytes → Out)

/-- The number of values of 64 bytes. -/
@[irreducible] def pieces : ℕ := 2 ^ 512
instance : NeZero pieces := ⟨by unfold pieces; exact pow_ne_zero _ two_ne_zero⟩
/-- A value of 64 bytes. -/
abbrev Piece := ZMod pieces
/-- The part of a reply that is alike for all parties. -/
structure Common (G : Setup) where (body : Body G) (nonces : Party G → ℕ ⊕ ℕ) (aux : Party G → List ℕ) (handle : Piece)
/-- The part of a reply that the new parties of a resharing read, with a handle for the rest. -/
def Common.near (t : Task G) (r : Common G) : ℕ → Common G
  | 0 => ⟨{ vals := r.body.vals }, r.nonces, fun j => if j ∈ t.new then r.aux j else [], r.handle⟩
  | 3 => ⟨{ vals := r.body.vals.take 6, y := r.body.y }, fun _ => .inr 0, fun _ => [], r.handle⟩
  | n => ⟨{}, fun _ => .inr 0, if n < 3 then r.aux else fun _ => [], r.handle⟩
/-- What a new party reads of each reply. -/
def nearAll (t : Task G) : List (Common G) → List (Common G) | [] => [] | r :: l => r.near t l.length :: nearAll t l
/-- The task with the common replies so far, newest first. -/
abbrev Digest (G : Setup) := Task G × List (Common G)
/-- The digest after the first round, which names the session. -/
def Digest.rid (d : Digest G) : Digest G := (d.1, d.2.getLast?.toList)
/-- What a new party reads of a digest. -/
def Digest.near (d : Digest G) : Digest G := match d.1.kind with | .hand .. => (d.1, nearAll d.1 d.2) | _ => d
/-- What party `j` reads of a digest. -/
def Digest.held (d : Digest G) (j : Party G) : Digest G := if j ∈ d.1.old then d else d.near
/-- A run at an honest party: its first draws and message, and the steps that wait for a reply. -/
structure Run (G : Setup) where
  (party : Party G) (dg : Digest G) (x : FirstDraws G) (first : Field G → O) (rest : Option (O × O)) (given : Dealt)
  (wait : Option (Option Echo × (Got G → Steps G (Kept G)))) (kept : Option (Kept G))
/-- The run is that of `i₀`. -/
def Run.Leads (a : Run G) : Prop := (honest a.dg.1.old).head? = some a.party
/-- An entry of the log of echo broadcast. -/
structure Tag (G : Setup) where (party : Party G) (echo : Echo) (dg : Digest G) (dealing : Points G) (coin : Option (Coins G))
/-- All runs and tags, the tosses that test dealings, and the runs of `i₀` that passed. -/
structure World (G : Setup) where (runs : List (Run G)) (tags : List (Tag G)) (fours : List (Digest G × Coin)) (passed : List ℕ)
/-- The parties that send an echo. -/
def Echo.senders (t : Task G) : Echo → Finset (Party G) | one | final => t.old ∪ t.new | two | three => t.old | four => t.new
/-- The parties that have a piece of the toss. -/
def Echo.pieces (t : Task G) : Echo → Finset (Party G) | four => t.new | _ => t.old
/-- The tag of party `j` that fits the digest `d`. -/
def World.tag (w : World G) (e : Echo) (d : Digest G) (j : Party G) : Option (Tag G) :=
  w.tags.find? fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j
/-- The same, as a new party reads it. -/
def World.nearTag (w : World G) (e : Echo) (d : Digest G) (j : Party G) : Option (Tag G) :=
  w.tags.find? fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near
/-- Each honest sender has tagged this digest. -/
def World.Tagged (w : World G) (e : Echo) (d : Digest G) : Prop := ∀ j ∈ e.senders d.1 \ G.C, (w.tag e d j).isSome
/-- Each honest sender has tagged a digest that fits what a new party reads. -/
def World.NearTagged (w : World G) (e : Echo) (d : Digest G) : Prop := ∀ j ∈ e.senders d.1 \ G.C, (w.nearTag e d j).isSome
/-- The test of an echo at party `i`: on the whole digest for an old party, and on its own part for a new one. -/
def World.Tests (w : World G) (i : Party G) (e : Echo) (d : Digest G) : Prop :=
  if i ∈ d.1.old then w.Tagged e d else w.NearTagged e d
/-- The value that `i₀` drew for the toss. -/
def World.coin (w : World G) (e : Echo) (d : Digest G) : Coins G :=
  ((honest d.1.old).head?.bind (w.tag e d) |>.bind (·.coin)).getD (0, 0, 1, 0)
/-- The run of party `j` on this digest. -/
def World.run (w : World G) (d : Digest G) (j : Party G) : Option (Run G) := w.runs.find? fun a => a.party = j ∧ a.dg = d
/-- What an honest receiver `j` holds from the dealing of this session. The value is 0 for a corrupt receiver, and for a party that is no receiver it is the sum
of the honest dealings at its point, which it does not hold. -/
def World.holds (w : World G) (d : Digest G) (j : Party G) : Dealt :=
  if j ∈ d.1.new then (w.runs.find? fun a => a.party = j ∧ a.dg.rid.near = d.rid.near).elim 0 (·.given)
  else ∑ i ∈ d.1.old \ G.C, (w.nearTag .one d.rid i).elim 0 (·.dealing (some j))
variable (F : Face G)
/-- What the runs ask of the game around them. -/
inductive Top (F : Face G) | base (x : F.Q) | draw (exact : Bool) (l : Dist) | enter (v : F.W) (e : Outputs G)
/-- A reply of the later game, a draw, or the reply to the outputs. -/
abbrev Top.Reply : Top F → Type | .base x => F.R x | .draw .. => ℤ | .enter .. => Option F.T
/-- The code of the network game. -/
abbrev Mid := Coin.Prog (Top F) (Top.Reply F)
/-- Calls of the later game, as code of the network game. -/
def inTop (p : Coin.Prog F.Q F.R α) : Mid F α := Prod.fst <$> p.serve (fun x _ => (·, ()) <$> Coin.call (Top.base x)) ()
/-- The cap on runs, and a layout for each task. -/
structure Rules (G : Setup) where (nb : ℕ) (lay : Task G → Layout G)
/-- Each valid task has a layout that fits. Proofs read this premise, and `OnEngine.Fits` meets it for Glaze. -/
def Rules.Ok (ρ : Rules G) : Prop := ∀ t, t.Ok → (ρ.lay t).Fits t
/-- What the games of the proof change: the program of `i₀` and its distributions, what the simulator reads, when `i₀`
stops, the values named before a toss, and how a run passes. -/
structure Mode where
  (code : ℕ → Scene G → Party G → FirstDraws G → Steps G (Kept G)) (exact : ℕ → Bool)
  (read : World G → Run G → Common G → Option (O × O)) (stops : Run G → Kept G → Prop)
  (points : World G → Digest G → Points G) (pass : World G → ℕ → Run G → F.W → Mid F (Option F.T))
variable {F} (ρ : Rules G) (s : Crs G) (μ : Mode F)
/-- The scene at the start of a run. -/
def scene (t : Task G) : Scene G := ⟨s, t, ρ.lay t, 0, 0, 0, 0⟩
/-- Runs a party up to its next message or its end. -/
def advance (exact : Bool) : PartyProg G α → Mid F (α ⊕ Sent G × (Got G → PartyProg G α))
  | .ret a => pure (.inl a)
  | .coin n k => .coin n fun i => advance exact (k i)
  | .ask (.draw l) k => Coin.call (Top.draw exact l) >>= fun z => advance exact (k z)
  | .ask (.send m) k => pure (.inr (m, k))
/-- What the coordinator sees of a message: its body, and what is dealt to corrupt parties. -/
abbrev Seen (G : Setup) := Option (Body G × (Party G → Dealt))
/-- Run `c` goes on with the steps `p`. If all tests pass, it tags the final echo. -/
def World.settle (w : World G) (c : ℕ) (a : Run G) (p : Steps G (Kept G)) : Mid F (Seen G × World G) := do
  let put (b : Run G) (τ : List (Tag G)) : World G := { w with runs := w.runs.set c b, tags := τ ++ w.tags }
  match ← advance (decide a.Leads && μ.exact c) p.run with
  | .inr (m, k) => pure (some (m.body, fun i => if i ∈ a.dg.1.new ∩ G.C then m.dealing (some i) else 0),
      put { a with wait := some (m.echo, k), first := if a.dg.2 = [] then m.body.ring else a.first }
        ((m.echo.filter (a.party ∈ ·.senders a.dg.1)).toList.map (⟨a.party, ·, a.dg, m.dealing, m.coin⟩)))
  | .inl (some kept) => pure (if μ.stops a kept then (none, put { a with wait := none } []) else
      (some ({}, 0), put { a with wait := none, kept := kept } [⟨a.party, .final, a.dg, 0, none⟩]))
  | .inl none => pure (none, put { a with wait := none } [])
/-- The toss that tests the dealing, drawn at its first use. -/
def World.four (w : World G) (d : Digest G) : Mid F (Coin × World G) := match w.fours.lookup d.near with
  | some g => pure (g, w)
  | none => (fun g : Option Coin => (g.getD 0, { w with fours := (d.near, g.getD 0) :: w.fours })) <$>
    inTop F (F.box none (.toss (d.1.to.getD 0) (μ.points w d)))
/-- What the honest parties of a session hold at the final check. -/
def World.entry (w : World G) (a : Run G) : Option (Outputs G) := do
  let t := a.dg.1; let D := scene ρ s t
  let kept (j : Party G) := (w.run a.dg j).bind (·.kept)
  let out ← (← a.kept).out
  pure ⟨t, out.told, fun j => out.held.map (D.share j ((kept j).elim 0 (·.σ))), w.holds a.dg, fun j => (kept j).elim 0 (·.lo.2.2)⟩

/-- The adversary's moves: a call of the later game, a start, a reply, a look at a toss or at the runs, an audit of an
unfinished run, and the pass of a session. -/
inductive Move (F : Face G)
  | base (x : F.Q) | start (j : Party G) (t : Task G) | audit (c : ℕ) | coin (e : Echo) (d : Digest G) | pass (c : ℕ) (v : F.W)
  | reply (c : ℕ) (r : Common G) (held : Fin 192 → Cell → Fp) (off : Dealt) | look
/-- The reply to each move. -/
abbrev Move.Reply : Move F → Type
  | .base x => Option (F.R x) | .start .. | .reply .. => Seen G | .audit _ => Option (FirstDraws G)
  | .coin .. => Option (Coins G × Coin) | .pass .. => Option F.T
  | .look => List (Party G × Digest G × Option Echo)
/-- How the game answers a move. -/
def answer : (x : Move F) → World G → Mid F (x.Reply × World G)
  | .base x, w => if F.outer x then (fun r => (some r, w)) <$> Coin.call (Top.base x) else pure (none, w)
  | .start j t, w => let c := w.runs.length; let h := (honest t.old).head? = some j
    if t.Ok ∧ j ∈ (t.old ∪ t.new) \ G.C ∧ c < ρ.nb ∧
        (h ∧ t.to.isSome → w.runs.countP (fun a => a.Leads ∧ a.dg.1.to.isSome) < G.R) then do
      let .inl x ← advance (decide h && μ.exact c) (drawn j) | pure (none, w)
      let a : Run G := ⟨j, (t, []), x, 0, none, 0, none, none⟩
      World.settle μ { w with runs := w.runs ++ [a] } c a (if h then μ.code c (scene ρ s t) j x
        else if j ∈ t.old then (scene ρ s t).party j x else newcomer j (t.to.getD 0))
    else pure (none, w)
  | .reply c r held off, w => do
    let some a := w.runs[c]? | pure (none, w)
    let some (e, k) := a.wait | pure (none, w)
    if (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
        ∀ n ∈ e, w.Tests a.party n a.dg then
      let (g, w) ← if e = some .four then w.four μ a.dg else pure (0, w)
      let given := if e = some .one then off + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party)
        else a.given
      let rest := if a.dg.2 = [] then μ.read w a r else a.rest
      w.settle μ c { a with dg := (a.dg.1, r :: a.dg.2), rest := rest, given := given }
        (k ⟨r.body, held, given, w.coin (e.getD .final) a.dg, g, rest⟩)
    else pure (none, { w with runs := w.runs.set c { a with wait := none } })
  | .coin e d, w => if (e.pieces d.1 \ G.C).Nonempty ∧ (∀ j ∈ e.pieces d.1 \ G.C, (w.tag e d j).isSome) ∧
      (e = .four → w.NearTagged .one d.rid) then
      if e = .four then (fun r => (some (w.coin e d, r.1), r.2)) <$> w.four μ d else pure (some (w.coin e d, 0), w)
    else pure (none, w)
  | .pass c v, w => do
    let some a := w.runs[c]? | pure (none, w)
    if a.Leads ∧ a.kept.isSome ∧ c ∉ w.passed ∧ w.Tagged .final a.dg then
      (fun r => (r, if r.isSome then { w with passed := c :: w.passed } else w)) <$> μ.pass w c a v
    else pure (none, w)
  | .audit c, w => pure ((w.runs[c]?.filter (·.kept.isNone)).elim (none, w) fun a =>
      (some a.x, { w with runs := w.runs.set c { a with wait := none } }))
  | .look, w => pure (w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), w)
/-- The protocol's own steps. -/
def real : Mode F := ⟨fun _ D => D.party, fun _ => false, fun _ _ _ => none, fun _ _ => False, fun _ _ => 0,
  fun w _ a v => (w.entry ρ s a).elim (pure none) fun e => Coin.call (Top.enter v e)⟩
/-- A uniform common string. -/
def crs : Coin.Prog Q' R (Crs G) := do
  let u (d N : ℕ) : Coin.Prog Q' R O := elt d (below N)
  pure ⟨← family fun _ => u 1 Q, ← family fun _ => u 1 Q, ← u 1 Q0, ← u 1 Q0, ← u 1 Q,
    ← family fun _ => family fun _ => u 16 Q0, ← family fun _ => family fun _ => family fun _ => u 16 Q0⟩
/-- An adversary, which gets the input of the later game and the common string. -/
abbrev Adv (F : Face G) (α : Type) := F.I → Crs G → Coin.Prog (Move F) Move.Reply α
/-- The adversary with the runs of honest parties. -/
def runs (𝒜 : Adv F α) (i : F.I) : Mid F (α × World G) := (𝒜 i s).serve (answer ρ s μ) ⟨[], [], [], []⟩
variable (U : Upper F)
/-- How the later game answers the runs. A draw is exact or from the table sampler. -/
def around : (x : Top F) → U.σ → M (x.Reply F × U.σ)
  | .base x, w => U.answer x w
  | .draw exact l, w => (·, w) <$> if exact then Coin.call (Ask.gauss l.aim.1 l.aim.2) else l.built
  | .enter v e, w => U.enter v e w
/-- Starts the later game, and runs `p` on it. -/
def Upper.play (p : F.I → Mid F α) : M (α × U.σ) := do let (i, w) ← U.init; (p i).serve (around U) w
/-- The probability of an event on the adversary's output and the last state of the later game. -/
def chance (𝒜 : Adv F α) (event : α → U.σ → Prop) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play (runs ρ s (real ρ s) 𝒜)
  pure (decide (event f w))
end Moulin.Engine
