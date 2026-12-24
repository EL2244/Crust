import Adaptive.Records.Statement.Static
import Gyre.Async.Statement.Game.Ideal
import Common.OracleGames.Statement.Base
/-! # Gyre on a log over records and lasting links

The games of `Gyre.Async` take frames between honest parties as private and authentic. Here the same processes
hand their messages to links, in the sense of `Adaptive.Records`. A *code* writes a message as a head, which is a function of
what the game shows of the message, and a body in a finite group that the head names. It also says which actions have
lawful sizes, log entries and messages of corrupt parties among them. A process takes whatever body passes the test of
its link, from an honest sender too. The claims carry the bound on forgeries from ideal frames to records and to lasting
links, at their terms and one more: the chance of a *misfit*, that an honest message to an honest party does not decode
to itself. Under the code of a format this means a message that is too long (Sized). For each finite set of lawful actions
and each number of actions, some length makes the chance 0 (Fitting), and no claim bounds that length.

This module treats any game on the model's states (an *arena*). Statement/Digests puts in the game with ideal digests, and
Statement/Quantum also the game with hashed digests.

*The code is not the specification's.* Above ideal digests a body holds the preimages of its digests, so a code that
writes digests has misfits. Above hashed digests roots and leaves are numbers, but sessions, outputs, headers, DEALs and
proofs stand whole. So messages grow with the run. That the bytes
of the specification have no misfit is not proved. No format and no primitive is named, and each solver runs the code at no counted cost.

*Limits.* Corruption is static. A win counts only if no two messages between honest parties share a slot. The adversary
picks the contexts, and the chance of such a clash under fresh nonces is a term to add. The links have identity keys of
their own, pairs that are named ahead and fresh seeds, and a context may hold a fresh secret only as public data. The
adversary still sees all that the game shows after each step. All that the claim on ideal frames takes as ideal, but
frames, stays ideal. The solvers of the links call the steps of the protocol, one call for each action or query, in an
environment that draws the tables whole, the hash on ω with its 2^276 entries among them. That draw, the work of a step and of the last test, and
the length of the records that these solvers write are not counted. A record that is handed over counts as an action. A message between two processes of one party needs a pair with that party at both ends. The terms of the protocol's
bound are those of an adversary that lies within η of the written program. -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links
open Gyre.Async.Arith Gyre.Async.Base Classical
open scoped BigOperators
variable {L : Type}
abbrev Sent (L : Type) := Ev ℕ (ℕ × Msg ℕ (V L))
abbrev Input := Com × (Game.Rho → Arith.Mat)

/-- A game on the states of the model. Its calls Q are queries and the names of actions A. It draws tables Tb on a finite
set Inp of inputs, answers each call from them, and shows a View after an action that it takes. refusal is the empty
answer to the name of an action, sent reads the shown messages, and view is what it shows of one message. hear is the
step of an arrival, on any message in place of one of the network. -/
structure Arena (L : Type) : Type 1 where
  (Q A View Tb Inp : Type) (R : Q → Type) (cor : ℕ → Bool)
  (name : A → Q) (shown : (a : A) → R (name a) → Option View) (refusal : (x : Q) → Option (R x))
  (base : A → Act ℕ (V L)) (lift : Act ℕ (V L) → A) (sent : View → List (Sent L)) (view : Sent L → Sent L)
  (answer : Tb → (x : Q) → State ℕ (V L) → R x × State ℕ (V L))
  (hear : Tb → ℕ → ℕ → Msg ℕ (V L) → State ℕ (V L) → Option View × State ℕ (V L))
  (input : Tb → Input) (tables : Inp → PMF Tb)
variable (G : Arena L)
/-- How messages are written. head reads sender, receiver and the message as the game shows it, and admits tests an action. -/
structure Code : Type 1 where
  (Hd : Type) (Body : Hd → Type) [group : ∀ h, AddCommGroup (Body h)] [finite : ∀ h, Fintype (Body h)]
  (head : ℕ → ℕ → Msg ℕ (V L) → Hd) (enc : (h : Hd) → Msg ℕ (V L) → Body h) (dec : (h : Hd) → Body h → Option (Msg ℕ (V L)))
  (admits : G.A → Bool)
attribute [instance] Code.group Code.finite
/-- A test at the end of a run. -/
abbrev Last := G.Tb → State ℕ (V L) → Forgery → Prop
/-- An action: what it shows, unless it is refused, and the next state. -/
def acts (t : G.Tb) (a : G.A) (σ : State ℕ (V L)) : Option G.View × State ℕ (V L) := Prod.map (G.shown a) id (G.answer t (G.name a) σ)
/-- A process takes m from q. From a corrupt q this is the game's injection. -/
def takes (t : G.Tb) (pid q : ℕ) (m : Msg ℕ (V L)) (σ : State ℕ (V L)) : Option G.View × State ℕ (V L) :=
  if G.cor q then acts G t (G.lift (.inject pid q m)) σ else G.hear t pid q m σ
/-- The party of a process, among the parties of all processes. Corrupt parties have no process. -/
def whose (parties : List ℕ) (pid : ℕ) : Option ℕ := parties[pid]?.filter (!G.cor ·)
/-- The steps of the protocol, as calls that carry the state. -/
inductive Step | start | ask (x : G.Q) (σ : State ℕ (V L)) | act (a : G.A) (σ : State ℕ (V L))
  | take (pid q : ℕ) (m : Msg ℕ (V L)) (σ : State ℕ (V L)) | test (f : Forgery) (σ : State ℕ (V L))
abbrev Step.Reply : Step G → Type
  | .start => Input | .ask x _ => G.R x | .act .. | .take .. => Option G.View × State ℕ (V L) | .test .. => Prop
def run (last : Last G) (t : G.Tb) : (c : Step G) → c.Reply
  | .start => G.input t | .ask x σ => (G.answer t x σ).1 | .act a σ => acts G t a σ
  | .take pid q m σ => takes G t pid q m σ | .test f σ => last t σ f
/-- The environment that holds the tables and runs the steps. -/
abbrev world (last : Last G) (S : G.Inp) : Env (Step G) (Step.Reply G) := ⟨G.Tb, G.tables S, fun c t => .pure (run G last t c, t)⟩
abbrev Adversary := Input → Coin.Prog G.Q G.R Forgery
/-- The chance of a test in the game itself. -/
def chance (last : Last G) (S : G.Inp) (𝒜 : Adversary G) : ℝ := (((G.tables S).bind fun t =>
  (lawWith (fun x σ => .pure (G.answer t x σ)) (ofCoins (𝒜 (G.input t))) .init).map fun r => last t r.2 r.1) True).toReal
variable {G} (κ : Code G)
/-- The message m under the head of the shown message v. -/
def Code.write (v : Sent L) (m : Msg ℕ (V L)) : (h : κ.Hd) × κ.Body h := ⟨κ.head v.p v.x.1 v.x.2, κ.enc _ m⟩
/-- The actions that carry a message. Here only links do that. -/
def wired : Act ℕ (V L) → Bool | .arrive .. | .inject .. => true | _ => false
/-- The new state of a step. Old messages stay, as they do in each step of the game. -/
def grow {β : Type} (σ : State ℕ (V L)) (r : β × State ℕ (V L)) : β × State ℕ (V L) :=
  (r.1, { r.2 with net := σ.net ++ r.2.net.drop σ.net.length })
/-- **The protocol as a machine.** A message between honest parties is written whole, and one with a corrupt end as the
game shows it. The machine refuses a query that names an action, an action that carries a message, and unlawful sizes. -/
abbrev net : Net (Step G) (Step.Reply G) Input Forgery where
  P := ℕ
  Pid := ℕ
  Hd := κ.Hd
  St := State ℕ (V L)
  Act := G.A
  View := Option G.View
  O := G.Q
  Body := κ.Body
  RO := G.R
  start := (·, .init) <$> call Step.start
  out σ := σ.net.map fun y => (y.p, y.x.1, κ.write (G.view y) (if G.cor y.p ∨ G.cor y.x.1 then (G.view y).x.2 else y.x.2))
  owner σ := whose G (σ.procs.map (·.party))
  fell _ q := G.cor q
  oracle x σ := (G.refusal x).elim (call (Step.ask x σ)) pure
  act a σ := if wired (G.base a) ∨ ¬ κ.admits a then pure (none, σ) else grow σ <$> call (Step.act a σ)
  take pid q m σ := (κ.dec m.1 m.2).elim (pure (none, σ)) fun m =>
    if G.cor q ∧ ¬ κ.admits (G.lift (.inject pid q m)) then pure (none, σ) else grow σ <$> call (Step.take pid q m σ)
  win f σ := call (Step.test f σ)
/-- An honest message to an honest party does not decode to itself. -/
def Misfit : Last G := fun _ σ _ => ∃ y ∈ σ.net, ¬ G.cor y.p ∧ ¬ G.cor y.x.1 ∧ κ.dec _ (κ.write (G.view y) y.x.2).2 ≠ some y.x.2

/-! ## From ideal frames to the game -/
variable {κ}
/-- The translation keeps the messages of the last view and the party of each process. -/
abbrev Kept (L : Type) := List (Sent L) × List ℕ
/-- The party of the process that an action starts. -/
def born : Act ℕ (V L) → List ℕ | .start q _ => [q] | _ => []
def keep (a : G.A) (k : Kept L) (v : Option G.View) : Kept L := v.elim k fun v => (G.sent v, k.2 ++ born (G.base a))
/-- One action of the game. -/
def move (a : G.A) (k : Kept L) : Prog G.Q G.R (Option G.View × Kept L) :=
  .ask (G.name a) fun r => .ret (G.shown a r, keep a k (G.shown a r))
def inject (pid q : ℕ) (m : (h : κ.Hd) × κ.Body h) (k : Kept L) : Prog G.Q G.R (Option (Option G.View) × Kept L) :=
  Prod.map some id <$> (κ.dec m.1 m.2).elim (pure (none, k)) fun m =>
    if κ.admits (G.lift (.inject pid q m)) then move (G.lift (.inject pid q m)) k else pure (none, k)
/-- Each call on ideal frames takes one call of the game at most. -/
def relay : (x : (net κ).Ideal) → Kept L → Prog G.Q G.R (x.Reply _ × Kept L)
  | .pub (.ask x), k => (·, k) <$> (G.refusal x).elim (call x) pure
  | .pub (.act a), k => if wired (G.base a) ∨ ¬ κ.admits a then pure (none, k) else move a k
  | .pub (.inject pid q m), k => if (whose G k.2 pid).isSome ∧ G.cor q then inject pid q m k else pure (none, k)
  | .pub .look, k => pure (⟨k.1.map fun v => (v.p, v.x.1, (κ.write v v.x.2).1),
      fun i => k.1[i]?.bind fun v => if G.cor v.p ∨ G.cor v.x.1 then some (κ.write v v.x.2) else none, (G.cor ·), whose G k.2⟩, k)
  | .arrive pid i, k => match k.1[i]? with
    | some v => if whose G k.2 pid = some v.x.1 then
        if G.cor v.p then inject pid v.p (κ.write v v.x.2) k else Prod.map some id <$> move (G.lift (.arrive pid i)) k
      else pure (none, k)
    | none => pure (none, k)
  | .same .., k => pure (False, k)
abbrev OnFrames (κ : Code G) := Input → Prog (net κ).Ideal (Ideal.Reply _) Forgery
/-- The program that plays the game and runs B once. -/
def translate (B : OnFrames κ) (v : Input) : Prog G.Q G.R Forgery := Prod.fst <$> (B v).serve relay ([], [])
/-- The adversary, a program with uniform coins, acts as D within η under every host. -/
def Plays (η : ℝ) (𝒜 : Adversary G) (D : Input → Prog G.Q G.R Forgery) : Prop :=
  ∀ v (σ : Type) (h : (x : G.Q) → σ → PMF (G.R x × σ)) s (E : Set (Forgery × σ)),
    |((lawWith h (D v) s).toOuterMeasure E).toReal - ((lawWith h (ofCoins (𝒜 v)) s).toOuterMeasure E).toReal| ≤ η

/-! ## The claims on an arena -/
section Marks
open Adaptive.Tables
variable {G I α C T : Type} {RG : G → Type} {N : Net G RG I α}
/-- Queries, moves and the question on equal messages, over ideal frames. -/
def asks : N.Ideal → Bool | .pub (.ask _) => true | _ => false
def moves : N.Ideal → Bool | .pub (.act _) | .pub (.inject ..) | .arrive .. => true | _ => false
def sames : N.Ideal → Bool | .same .. => true | _ => false
/-- Queries, moves and records handed over, in the game on records. -/
def asks' : N.Real C T → Bool | .pub (.ask _) => true | _ => false
def moves' : N.Real C T → Bool | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false
def opens : N.Real C T → Bool | .open .. => true | _ => false
variable {K : Type} [Fintype T] [Nonempty T] {Λ : Link N K C T}
/-- The same on real links. -/
def asks'' : Λ.Call → Bool | .pub (.ask _) => true | _ => false
def moves'' : Λ.Call → Bool | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false
def opens'' : Λ.Call → Bool | .open .. => true | _ => false
/-- The bound of Adaptive.Records.LastsFixed with no clash, where D holds the pairs of honest parties and x bounds the chance
over ideal frames: one term of EUF-CMA for each party, one of the KEM for each pair in D, failures, and a search for a key. -/
def Linked [Fintype K] [Nonempty K] (E : Env G RG) (D : Finset Λ.E) (A : Λ.Foe) (q d h m : ℕ) (x : ℝ) : Prop :=
  let P := Link.player 0 A; let μ : ℝ := 1 / Fintype.card K; let search := (√((q + 2 * h) * μ) + √(q * μ)) ^ 2
  Link.real E 0 A ≤ ∑ j, (Λ.Γ.scheme _).euf E (Scheme.forger ((Box.game Box.State.point Prop).run P.shadow ()) j) +
    (∑ e ∈ D, Box.edge (Λ.Γ.beside Λ.n True E) P D id e + Fintype.card Λ.E * Λ.box.fails +
      (√(x + m / Fintype.card T + search) + 2 * √(d * search)) ^ 2)
end Marks

/-- The queries of the game, and the names of actions that are neither lawful nor arrivals. -/
def queries (G : Arena L) (x : G.Q) : Bool := (G.refusal x).isNone
def strange (κ : Code G) (x : G.Q) : Bool := ∃ a, x = G.name a ∧ ¬ κ.admits a ∧ ∀ i j, a ≠ G.lift (.arrive i j)
variable (G)
/-- The machine keeps its messages in their places, by the form of grow. -/
def Grows : Prop := ∀ κ : Code G, (net κ).Grows
/-- **Ideal frames are the game's.** A program that never asks whether two messages are the same passes a test over ideal
frames no more often than its translation does in the game, but for misfits. -/
def Carries : Prop := ∀ (κ : Code G) last S (B : OnFrames κ) 𝒜 η, (∀ v, Law.Calls sames (B v) 0) → Plays η 𝒜 (translate B) →
  (world G last S).Pr ((net κ).ideal B) ≤ chance G last S 𝒜 + chance G (Misfit κ) S 𝒜 + η
/-- For each η some adversary plays the translation, with lawful actions, and with no more queries and actions than B has
queries and moves. -/
def Played : Prop := ∀ (κ : Code G) (B : OnFrames κ) (n a : ℕ) η, 0 < η →
  (∀ v, Law.Calls asks (B v) n) → (∀ v, Law.Calls moves (B v) a) → ∃ 𝒜, Plays η 𝒜 (translate B) ∧
    ∀ v, (𝒜 v).Calls (queries G) n ∧ (𝒜 v).Calls (!queries G ·) a ∧ (𝒜 v).Calls (strange κ) 0
/-- A way to write messages as bytes, and its parser. -/
structure Format (L : Type) where
  (write : Msg ℕ (V L) → List (ZMod 256)) (parse : List (ZMod 256) → Option (Msg ℕ (V L))) (reads : ∀ m, parse (write m) = some m)
variable {G} in
/-- The code of a format. The head is a length, which len reads from the shown message and B caps. A body holds the
bytes, then a one, and then zeros. -/
abbrev padded (φ : Format L) (len : ℕ → ℕ → Msg ℕ (V L) → ℕ) (B : ℕ) (ok : G.A → Bool) : Code G where
  Hd := Fin (B + 1)
  Body h := Fin (h + 1) → ZMod 256
  head a b v := ⟨min (len a b v) B, by omega⟩
  enc _ m i := (φ.write m ++ [1]).getD i 0
  dec _ b := φ.parse ((List.ofFn b).reverse.dropWhile (· = 0)).tail.reverse
  admits := ok
/-- **A misfit is a message that is too long.** Under the code of a format a message decodes if its bytes fit its head, and
the code fits a link whose hash gives a tag and B + 1 bytes, of which a pad reads the first. -/
def Sized : Prop := ∀ (φ : Format L) len B ok, let κ : Code G := padded φ len B ok
  (∀ m (h : Fin (B + 1)), (φ.write m).length ≤ h → κ.dec h (κ.enc h m) = some m) ∧
  ∀ (C T : Type) [Fintype T] [Nonempty T] (z : (net κ).Cell C T), (unif (T × (Fin (B + 1) → ZMod 256))).map
    (match z with | .tag .. => (·.1) | .pad k _ => fun y i => y.2 (i.castLE k.hd.2) : _ → z.Val) = z.law
/-- **One length serves all adversaries.** For each format, finite set of lawful actions and number a, some length B holds
each message that the actions inject, and leaves no misfit in a run of a lawful actions. -/
def Fitting : Prop := ∀ (φ : Format L) (F : Finset G.A) (a : ℕ), ∃ B, let κ : Code G := padded φ (fun _ _ _ => B) B (· ∈ F)
  (∀ b ∈ F, ∀ pid q m, G.base b = .inject pid q m → (φ.write m).length ≤ B) ∧
  ∀ S (𝒜 : Adversary G), (∀ v, (𝒜 v).Calls (!queries G ·) a ∧ (𝒜 v).Calls (strange κ) 0) → chance G (Misfit κ) S 𝒜 = 0
def Framed : Prop := Grows G ∧ Carries G ∧ Played G ∧ Sized G ∧ Fitting G
end Gyre.Async.Links
