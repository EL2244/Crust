import Refine.MoulinMajorityFull.Proof.ClaimCoordinatorSpec
import Refine.MoulinMajorityFull.Proof.ClaimTransfer
import Refine.MoulinMajorityFull.Proof.CoordinatorCode
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Selection.Text
/-! # Levels 1 and 2 of the combined game on bytes, with the translated coordinator

The game is the combined game on bytes (MoulinMajority.Model.Bytes.Combined) at a level, with the translated Session,
ReadyBatch and Plan in the place of its coordinator. The play that drive makes of the code runs beside the game's
parties, and the attacker speaks for the cheaters. The code reads the oracles at tables that are drawn whole, so the
chance is the mean over the tables of the chance at each table. The tables' test of host keys is the kit's.

*Verdict.* It is the part of the game's event that reads the coordinator's summary (MoulinMajority.OnBytes.BlameFails), read
from the end of the code. The coordinator has ended, its play is not off, and each result of the game that its end
reads as fails a claim on blame, while the key of each of its batches in which an honest party committed is reported.
A play that ends broke counts. The events of level 0 are not in the verdict, since a play that ends off cannot be set
beside a play of the game's coordinator, which goes on. Nor is the event that an honest call meets a spent stream or a
short SampleInBall. Proof.ClaimCombined states level 0 for translated parties, in plays with no honest coordinator.

*Not counted.* A play whose coordinator ends off counts for no verdict. Proof.CoordinatorDrive lists the five choices
of the cheaters that make it so. Up to a stop, the code ends off only where its model does or where its pick is that of another search, and the model follows
the game's coordinator until it ends off. After a search that stops at its bound with no set, the play reads the
model.

*Left out*, beside the combined game's own list: what Proof.CoordinatorDrive leaves out, and the choices of the host
that it fixes; what Proof.CoordinatorClaims models and leaves out, the signatures of a session and the names of errors
among it; and parties that run as code. Plays with parties and coordinator both as code are open. The game hands a
round to all honest parties in one step and starts a batch under one hedge, where each host has its own, and the game on
code shows an empty message as nothing, where the game's coordinator gets an empty string, also from a party whose
step failed and which is silent as code.

*Stop.* The model asks a point at which code and game read apart (Bad, Proof.ClaimBad), or two points that clash, in
the combined game with the model as coordinator (stopOn). Once the attacker has ended, the model runs on with the
game's state kept, so the stop also counts points that no play asks, and it grows with the number of batches. This
module states no bound on the stop. -/
open MoulinMajority MoulinMajority.Approvals MoulinMajority.ByteBlame MoulinMajority.OnBytes MoulinMajority.Reduction
open MoulinMajority.Approvals Refine.MoulinMajorityFull.Coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
open Common (Game)
open Moulin.Proof.Box (X)
open MoulinMajority.ByteBlame (Holds)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- What the host on the code ends with: its result or the way it quit, with its links and the parties that missed. -/
abbrev Out (G : Setup) := Except Quit (Driven G) × ByteBlame.CoordRuns G
/-- The end of a play: the output that the attacker names, the coordinator's end if it has ended, and whether it met a
rare answer, which the verdict does not read. -/
abbrev EndOn (G : Setup) := OnBytes.Aim × Option (Out G) × Bool
/-- MoulinMajority.ByteBlame.ends as a proposition. bad holds of the summary, and each batch in which an honest party committed
under one of the run identifiers has its key reported. -/
def Ends (bad : RunSummary G → Prop) (y : Account G) (s : State G) : Prop := bad y.1 ∧ ∀ a ∈ s.runs,
  List.ofFn (a.transcript.reply 1).sid ∈ y.2 → ∀ S key K, a.transcript.task = .batch S key K → ∃ j, (j, key) ∈ s.reports
/-- The end x is not off, and each end of the game that x reads as fails a claim on blame at this level, with its keys
reported. -/
def BlameFailsOn (level : ℕ) (x : Out G) (s : State G) : Prop := ¬ Off x ∧ ∀ y, Reads x y → Ends (BlameFails level) (acct y) s
/-- The verdict: the coordinator has ended, and its end meets BlameFailsOn. -/
def lostOn (level : ℕ) (o : LayerOutput G (EndOn G)) (s : State G) : X Bool :=
  pure (o.1.2.1.elim false fun x => decide (BlameFailsOn level x s))
/-- The game on bytes with the verdict lostOn. -/
def gameOn (k : Kit G) (level : ℕ) : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (EndOn G)) := onBytes k (lostOn level)
/-- The layer of approvals, with the user's test on the named output. -/
def approvalLayerOn (k : Kit G) := approvalLayer k fun o : EndOn G => OnBytes.tested o.1

/-- The layer of approvals over gameOn, as one game. -/
abbrev whole (k : Kit G) (level : ℕ) := (approvalLayerOn k).comp (gameOn k level)
/-- The tables of that game, read from the tables of the code. -/
def tabW (k : Kit G) (level : ℕ) (X : Tables) : (z : (whole k level).Z) → (whole k level).V z
  | .inl e => e.elim
  | .inr z => tabOn k (lostOn level) X z
/-- The answer of that game to a call, at the tables X. -/
def hostAt (k : Kit G) (level : ℕ) (X : Tables) (x : Call G) (t : (whole k level).σ) : PMF (Approvals.Reply x × (whole k level).σ) :=
  fixed (tabAns (tabW k level X)) ((whole k level).host x t)

/-- The attacker A with the play on the code C as its coordinator, for at most n batches (MoulinMajority.OnBytes.meet). -/
def metOn (k : Kit G) (C : Code G Aeneas.Std.Result) (n : ℕ) (A : CombinedAdversary G) :
    (Party G → Bytes) → Prog (Call G) Approvals.Reply (EndOn G) :=
  fun pk => meet k (A pk) ((fun x => (x, x.2.1)) <$> coded k C n) {}
/-- The chance of the verdict: the mean from above, over the drawn tables, of its chance at each table with the code at
that table. -/
def chanceOn (k : Kit G) (level n : ℕ) (C : Tables → Code G Aeneas.Std.Result) (r : Rest) (A : CombinedAdversary G) : ℝ :=
  upper fun d => let X := Tables.of k r d
    fixed (tabW k level X) (Game.play (whole k level) (metOn k (C X) n A)) true

section
variable {Q : Type} {R : Q → Type} {β : Type}
/-- q occurs in p: it is p, or it occurs after the first step of p. -/
inductive Sub : Prog Q R β → Prog Q R β → Prop
  | self {p} : Sub p p
  | draw {q γ} {d : PMF γ} {k : γ → Prog Q R β} (b : γ) : Sub q (k b) → Sub q (.draw d k)
  | ask {q x} {k : R x → Prog Q R β} (y : R x) : Sub q (k y) → Sub q (.ask x k)
theorem Sub.trans {p q r : Prog Q R β} (h : Sub p q) (h' : Sub q r) : Sub p r := by
  induction h' with
  | self => exact h
  | draw b _ ih => exact .draw b ih
  | ask y _ ih => exact .ask y ih
def Path : Prog Q R β → Type
  | .ret _ => Unit
  | .draw (β := γ) _ k => Unit ⊕ Σ b : γ, Path (k b)
  | .ask x k => Unit ⊕ Σ y : R x, Path (k y)
def Path.at : (p : Prog Q R β) → Path p → Prog Q R β
  | .ret a, _ => .ret a
  | .draw d k, Sum.inl _ => .draw d k
  | .draw _ k, Sum.inr w => Path.at (k w.1) w.2
  | .ask x k, Sum.inl _ => .ask x k
  | .ask _ k, Sum.inr w => Path.at (k w.1) w.2
theorem Path.sub : (p : Prog Q R β) → (w : Path p) → Sub (Path.at p w) p
  | .ret _, _ => .self
  | .draw _ _, Sum.inl _ => .self
  | .draw _ k, Sum.inr w => .draw w.1 (Path.sub (k w.1) w.2)
  | .ask _ _, Sum.inl _ => .self
  | .ask _ k, Sum.inr w => .ask w.1 (Path.sub (k w.1) w.2)
theorem Path.here : (p : Prog Q R β) → ∃ w : Path p, Path.at p w = p
  | .ret _ => ⟨(), rfl⟩
  | .draw _ _ => ⟨Sum.inl (), rfl⟩
  | .ask _ _ => ⟨Sum.inl (), rfl⟩
theorem Path.onto {q p : Prog Q R β} (h : Sub q p) : ∃ w : Path p, Path.at p w = q := by
  induction h with
  | self => exact Path.here _
  | draw b _ ih => obtain ⟨w, e⟩ := ih; exact ⟨Sum.inr ⟨b, w⟩, e⟩
  | ask y _ ih => obtain ⟨w, e⟩ := ih; exact ⟨Sum.inr ⟨y, w⟩, e⟩
instance (p : Prog Q R β) : _root_.Small.{0} {q // Sub q p} :=
  small_of_surjective (f := fun w : Path p => (⟨Path.at p w, Path.sub p w⟩ : {q // Sub q p}))
    fun q => let ⟨w, e⟩ := Path.onto q.2; ⟨w, Subtype.ext e⟩
/-- A place in the program p. -/
abbrev Place (p : Prog Q R β) := Shrink.{0} {q // Sub q p}
end

/-- Where the attacker's turn ends: at an answer for the cheaters, with its place in the attacker's program, or at its
output. -/
inductive Halt (G : Setup) (α : Type) (root : Prog (OnBytes.Play G) Play.Reply α)
  | acts (a : ByteBlame.CorruptReply G) (e : Place root)
  | ends (a : α)
/-- The attacker's turn while the coordinator waits at a question with the links l. Its calls go to the game as in
MoulinMajority.OnBytes.meet, until it answers or ends. -/
def seg (k : Kit G) (root : Prog (OnBytes.Play G) Play.Reply α) (l : List ℕ) :
    (p : Prog (OnBytes.Play G) Play.Reply α) → Sub p root → OnBytes.Log G → Prog (Call G) Approvals.Reply (Halt G α root × OnBytes.Log G)
  | .ret a, _, s => .ret (.ends a, s)
  | .draw d g, h, s => .draw d fun b => seg k root l (g b) ((Sub.draw b .self).trans h) s
  | .ask (.inr a) g, h, s => .ret (.acts a (equivShrink _ ⟨.ask (.inr a) g, h⟩), s)
  | .ask (.inl x) g, h, s =>
    let go := Prog.ask x fun y => seg k root l (g y) ((Sub.ask (x := (Sum.inl x : OnBytes.Play G)) y .self).trans h) (s.after k x y)
    match x, g, h, go with
    | .inr z@(.reply ..), g, h, go | .inr z@(.abort _), g, h, go | .inr z@(.sign ..), g, h, go =>
      if Holds l z then seg k root l (g none) ((Sub.ask none .self).trans h) s else go
    | _, _, _, go => go
/-- The attacker has not started, waits at a place, or has ended. -/
inductive Wait (G : Setup) (α : Type) (root : Prog (OnBytes.Play G) Play.Reply α)
  | fresh
  | on (e : Place root)
  | done (a : α)
/-- The log of links after the coordinator's move x with the reply y. -/
def moved (k : Kit G) (s : OnBytes.Log G) (x : ByteMove G) (y : ByteMove.Reply x) : OnBytes.Log G :=
  { s.after k (.inr x) y with cut := s.cut ∪ univ.filter fun j => ∃ c ∈ s.dead, Holds [c] x ∧ s.parties[c]? = some j }
/-- The empty answer that the coordinator gets once the attacker has ended. -/
def idle : ByteBlame.CorruptReply G := ⟨fun _ => [], ∅, ⟨0, 0, 0, 0, 0⟩, [], [], 0, none, false, textSearch⟩
/-- The state behind the coordinator's answers: the attacker, the log of links and the state of the game. -/
abbrev EnvOn (k : Kit G) (level : ℕ) (root : Prog (OnBytes.Play G) Play.Reply α) :=
  Wait G α root × OnBytes.Log G × (whole k level).σ
/-- The answer to the question q, from the attacker's turn that starts at p. Parties whose links a restart has cut count
as silent. -/
def heard (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α) (q : Question G)
    (p : Prog (OnBytes.Play G) Play.Reply α) (h : Sub p root) (l : OnBytes.Log G) (t : (whole k level).σ) :
    PMF (ByteBlame.CorruptReply G × EnvOn k level root) :=
  (fixed (tabAns (tabW k level X)) ((seg k root q.1.1 p h l).serve (whole k level).host t)).map fun r =>
    match r.1.1 with
    | .acts a e => ({ a with mute := a.mute ∪ r.1.2.cut }, .on e, { r.1.2 with cut := ∅ }, r.2)
    | .ends a => (idle, .done a, r.1.2, r.2)
/-- How the attacker and the game answer the coordinator's moves at the tables X. Once the attacker has ended, the game's
state stays, each move but an oracle call gets no reply, and each question gets the empty answer. -/
def answersOn (k : Kit G) (level : ℕ) (X : Tables) (root : Prog (OnBytes.Play G) Play.Reply α) :
    (x : ByteMove G ⊕ Option (Question G)) → EnvOn k level root →
      PMF (Two ByteMove.Reply (Asks G) x × EnvOn k level root)
  | .inl (.ora z), s => PMF.pure (X.ora z, s)
  | .inl (.fn f), s => PMF.pure (X.call f, s)
  | .inl (.committee ..), (.done a, l, t) | .inl (.outside ..), (.done a, l, t) | .inl (.start ..), (.done a, l, t)
  | .inl (.reply ..), (.done a, l, t) | .inl (.abort _), (.done a, l, t) | .inl (.sign ..), (.done a, l, t)
  | .inl (.hedge ..), (.done a, l, t) | .inl (.refused ..), (.done a, l, t) => PMF.pure (none, .done a, l, t)
  | .inl x, (w, l, t) => (hostAt k level X (.inr x) t).map fun r => (r.1, w, moved k l x r.1, r.2)
  | .inr none, (w, l, t) => PMF.pure (l.parties.length, w, l, t)
  | .inr (some q), (.fresh, l, t) => heard k level X root q root .self l t
  | .inr (some q), (.on e, l, t) =>
    match ((equivShrink _).symm e : {p // Sub p root}) with
    | ⟨.ask (.inr _) g, h⟩ => heard k level X root q (g (some q)) ((Sub.ask (some q) .self).trans h) l t
    | ⟨p, h⟩ => heard k level X root q p h l t
  | .inr (some _), (.done a, l, t) => PMF.pure (idle, .done a, l, t)
/-- The chance at the tables X, with the model as coordinator, that the points which it asks meet Halts or clash. -/
def haltsOn (k : Kit G) (level n : ℕ) (A : CombinedAdversary G) (X : Tables) (Halts : List Point → Prop) : ℝ≥0∞ :=
  ((fixed (tabAns (tabW k level X)) ((whole k level).first ())).bind fun y =>
    (distOn (answersOn k level X (A y.1)) (logged (modelled k n) []) (.fresh, {}, y.2)).map (·.1)).toOuterMeasure
      {e | Halts e.2 ∨ Coordinator.Clash X e.2}
/-- The mean of haltsOn over the drawn tables, from above. -/
def stopOn (k : Kit G) (level n : ℕ) (A : CombinedAdversary G) (r : Rest) (Halts : Tables → List Point → Prop) : ℝ :=
  (upperE fun d => haltsOn k level n A (Tables.of k r d) (Halts (Tables.of k r d))).toReal

/-- The bound of the combined game on code. For each Y that bounds the MLWE and SelfTargetMSIS advantages of the game's
solvers for each key, and each Z that bounds the advantage on ML-KEM, chanceOn is at most MoulinMajority.OnBytes.bound at q,
d and h, plus stop. The solvers run over A with the game's own coordinator (MoulinMajority.OnBytes.front), and the term for
failures with no finding is n / 2^22.88 from level 2 on. No theorem bounds Y or Z. -/
def BoundOn (k : Kit G) (level n : ℕ) (C : Tables → Code G Aeneas.Std.Result) (r : Rest) (A : CombinedAdversary G) (q d h : ℕ)
    (stop : ℝ) : Prop :=
  ∀ Y Z : ℝ, let B := front k n A
  ManyKeys.advantage k ((safe k false).run ((probed k level).run B)) ≤ Z →
  (∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run
      ((simulator G).run (MoulinMajority.reduced (k := k) fun i => (·.2.1.2) <$> B i)))
    Chain.mlwe ((toMLWE G.caps).run D) + Shared.Gauss.selfTarget ((toSelfTarget G.caps).run D) ≤ Y) →
  chanceOn k level n C r A ≤ OnBytes.bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z + stop
/-- The combined bound at a level for the translated coordinator, plus stopOn at Bad points, under the premises that
ConcreteOnCoordinator lists. -/
def CombinedOnCoordinator (level : ℕ) : Prop := ∀ (G : Setup) (k : Kit G) (E : Tables → MoulinMajority.Rust.Ext) (j₀ : Party G) (n M : ℕ) (r : Rest),
    k.Ok → Caps k M → System.Platform.numBits = 64 → (∀ g, (E g).toTables = g) → (∀ g, moulin_majority_full.ring.HeldLaws (E g)) →
    let C := fun g => code (X := E g) j₀; let stop := fun A => stopOn k level n A r fun g log => ∃ z ∈ log, Bad g z
  (∀ (A : Quantum.Attacker (Party G → Bytes) (OnBytes.Play G) Play.Reply OnBytes.Aim) (q d h : ℕ), A.Caps Play.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h ≤ 2 ^ 180 → Common.Sends Play.isOra A.shadow M →
    BoundOn k level n C r A.shadow q d h (stop A.shadow)) ∧
  ∀ (A : CombinedAdversary G) h, (∀ i, Law.Calls Play.isOra (A i) h) → h ≤ 2 ^ 180 → Common.Sends Play.isOra A M →
    BoundOn k level n C r A 0 0 h (stop A)
end Refine.MoulinMajorityFull.Level
