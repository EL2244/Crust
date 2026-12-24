import MoulinMajority.Sealed.Adaptive.Late.Statement
import MoulinMajority.Adaptive.Static.Model.Steps
import MoulinMajority.Adaptive.Witness.Spec
/-! # Checks on the game with falls and late names

These claims tie the game to that of `Adaptive/Model/Game`, show a path that needs a late name, and give one fact on the patch at a fall. A table is a
fixed choice of all answers of the oracles. A path is a list of acts at one table, where each reply and next state is a possible outcome, so a path
bounds no chance from below.

The witness on names plays one run of a key generation among four parties. It shows a deal that was sent beside streams that do not give it, with a
name chosen from this deal. The game without late names has no such run of this party. As a control, the same test finds the run of that game on the old streams.
That game should reach the same state if it gives the name at the first reply, but then another deal is sent (read, not proved). In the proof f is 1,
the chosen name moves the kept deal, which the next message does not read, and the fixed shift lies on a pad of round 3. This shift leaves the deal as
it is, so an early name does as much. In a key generation among three parties each deal is 0, and the edit of the log is idle.

Limits. No step reads the logged deal, so the claim on it speaks of a value that serves the proofs alone. No witness stores a key or wins after a late
name, or names streams late in a resharing. The witness that wins is that of `Adaptive/Witness`, whose falls come last. The controls there on falls,
caps, signed messages and hints are not played again. -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open MoulinMajority.Correct (Tables)
open MoulinMajority.Adaptive.Witness (large script)
variable {G : Setup} {α : Type}

/-- The acts xs can lead from z to z' at the table g, in the game with late names. -/
inductive Path (g : Tables) : Stand G → List (Act G) → Stand G → Prop
  | nil (z : Stand G) : Path g z [] z
  | cons (x : Act G) (z : Stand G) (r : x.Reply) (y : Stand G) (xs : List (Act G)) (z' : Stand G) :
      (r, y) ∈ (fixed g (z.answerLate x)).support → Path g y xs z' → Path g z (x :: xs) z'
/-- On each path of the game without late names, no act gives a new name. -/
def EarlyOn : Prog (Act G) Act.Reply α → Stand G → Prop
  | .ret _, _ => True
  | .draw _ k, z => ∀ b, EarlyOn (k b) z
  | .ask x k, z => x.Early z ∧ Leaves (fun r : x.Reply × Stand G => EarlyOn (k r.1) r.2) (z.answer x)

/-- On an act that gives no new name both games give the same answer, and so do both simulators. Before the first fall no act gives one. -/
def SameWhenEarly : Prop := ∀ (G : Setup) (x : Act G) (z : Stand G),
  (x.Early z → z.answerLate x = z.answer x ∧ ∀ n, (simulatorFallsLate G).host x (z, n) = (simulatorFalls G).host x (z, n)) ∧ (z.falls = [] → x.Early z)
/-- An adversary that gives no new name on any path has the same chance in both games. -/
def SameGame : Prop := ∀ (G : Setup) (α : Type) (last : α → Stand G → X Bool) (A : Attacker G α),
  EarlyOn (A ()) .init → (gameFallsLate last).chance A = (gameFalls last).chance A
/-- The party has answered with a message. -/
def spoke : Response G → Bool | .sent _ => true | _ => false
/-- The adversary A, but for the names in each reply to a run that has answered an earlier reply with a message. The list holds these runs. -/
def once : Prog (Act G) Act.Reply α → List ℕ → Prog (Act G) Act.Reply α
  | .ret a, _ => .ret a
  | .draw p k, l => .draw p fun b => once (k b) l
  | .ask (.move (.reply c r p)) k, l => .ask (.move (.reply c r (if c ∈ l then { p with named := fun _ => none } else p))) fun y =>
      once (k y) (if spoke y then c :: l else l)
  | .ask x k, l => .ask x fun y => once (k y) l
/-- Each adversary of the game without late names has a counterpart with the same chance in the game with late names, under each verdict, and with
the same counts of classical oracle calls and of moves. Counts of calls in superposition are not covered. -/
def CoversFalls : Prop := ∀ (G : Setup) (α : Type) (A : Attacker G α), let B : Attacker G α := fun i => once (A i) []
  (∀ last, (gameFallsLate last).chance B = (gameFalls last).chance A) ∧
  (∀ n, (∀ i, Law.Calls Act.isOra (A i) n) → ∀ i, Law.Calls Act.isOra (B i) n) ∧ ∀ M, Sends Act.isOra A M → Sends Act.isOra B M
/-- On each path each message in the log of a run is what the values of the run give. So after a late name the deal in the log is the deal on
the new streams. -/
def DealIsExact : Prop := ∀ (G : Setup) g xs (z : Stand G), G.Fit → Path g .init xs z → @World.Seen (Bad.of z.fallen) G z.w
/-- The deal in the log of a run, which is its message of round 2. -/
def dealt (a : PrepRun G) : Option (Bool → Party G → Vals) := a.log.reverse[1]?.map (·.2.deal)
/-- The streams that run a reads in the state z. -/
def reads (z : Stand G) (a : PrepRun G) : Party G → PairStreams × PairStreams := (@World.own (Bad.of z.fallen) G z.w a).streams
/-- On no path of the game without late names, where the log holds what was sent, has party i sent the deal d in a run of the task t that reads the
streams s. -/
def NoTwin (g : Tables) (t : Task G) (i : Party G) (d : Bool → Party G → Vals) (s : Party G → PairStreams × PairStreams) : Prop :=
  ∀ xs z, Witness.Path g .init xs z → ∀ a ∈ z.w.runs, a.party = i → a.transcript.task = t → reads z a = s → dealt a ≠ some d
/-- A late name after a fall counts. In a key generation among four parties, i takes its first reply, which names nothing, and sends its deal d on the
streams T. At the streams T₀ the entry of d for k is not 0. Then j falls and shows its streams. The reply to round 2 offers a name x to all parties.
The run of i takes it for j alone. In the game without late names the run keeps the streams of T and the deal d, and NoTwin fails for these. If x is
the old streams plus the shift u, the next messages of i differ in the two games. From d and from what the fall showed, pick finds a name that gives
the first place of the entry for k any value v in the logged deal. If v is not the value that was sent, no run of i in the game without late names has sent
d and reads the new streams. -/
def NameAfterFallCounts : Prop := ∃ (G : Setup) (i j k : Party G) (r : Broadcast G) (T₀ : Table G) (u : PairStreams × PairStreams)
    (pick : Message G → Shown G → Twin → PairStreams × PairStreams), G.Fit ∧ G.n = 4 ∧ [i, j, k].Nodup ∧ ∀ g T,
  ∃ (z₁ z₀ : Stand G) (d : Message G) (I : SessionId G) (shown : Shown G), Path g .init [.move (.start i (.keygen 0))] z₁ ∧
    (Response.sent d, z₀) ∈ (fixed g (z₁.answerLate (.move (.reply 0 r ⟨fun _ => none, 0, ∅⟩)))).support ∧ z₀.falls = [] ∧ z₀.w.tables = [(I, T)] ∧
    (T = T₀ → d.deal true k 0 ≠ 0) ∧ z₀.answerLate (.fall j) = pure (some shown, z₀.without j) ∧ shown.rows = [(I, fun l => (T j l, T l j))] ∧
    ∀ x, let y : Act G := .move (.reply 0 r ⟨fun _ => some x, 0, ∅⟩); let only (s) : Names G := fun l => if l = j then some s else none
      ∃ (b b' : Message G) (z z' : Stand G) (a a' : PrepRun G),
        fixed g ((z₀.without j).answerLate y) = .pure (.sent b, z) ∧ z.w.runs = [a] ∧ a.wait.isSome ∧ a.own.1.named = only x ∧
        fixed g ((z₀.without j).answer y) = .pure (.sent b', z') ∧ z'.w.runs = [a'] ∧ a'.own.1.named = only (T i j, T j i) ∧ dealt a' = some d.deal ∧
        ¬ NoTwin g (.keygen 0) i d.deal (reads z' a') ∧ (x = (T i j, T j i) + u → b.sum ≠ b'.sum) ∧
        ∀ v, x = pick d shown v → (∃ e ∈ dealt a, e true k 0 = v) ∧ (v ≠ d.deal true k 0 → NoTwin g (.keygen 0) i d.deal (reads z a))
/-- At a fall the simulators search all runs for each committed session, and then test its committee. The test may come first, on the identifier
of the session, and the state is the same. -/
def CommitteeFirst : Prop := ∀ (G : Setup) (D : Finset (Party G)) (j : Party G) (z : Stand G × Notes G) (no : ℕ),
  ∀ I ∈ z.1.w.committed[no]?, ¬ (G.committee j = I.1.1.committee ∧ I.1.1.receivers = ∅) → Stand.patchAt D j z no = z
/-- At 128 parties an adversary makes moves, then lets 63 parties fall, and forges with a chance above 0. It meets the premise of the bounds at each
count from 2^13 up to 2^258 calls and 2^90 moves. It gives no late name. -/
def CanBeWon : Prop := ∃ (xs : List (Move large)) (l : List (Party large)) (o : Win),
  let A : Attacker large Win := fun _ => script o (xs.map .move ++ l.map .fall)
  (∀ n ∈ Icc (2 ^ 13) (2 ^ 258), ∀ M ∈ Icc (2 ^ 13) (2 ^ 90), CountedFalls large A n M) ∧
  Leaves (fun r => #r.2.fallen = 63) ((A ()).serve Stand.answerLate .init) ∧ 0 < (gameFallsLate (stock false false)).chance A
end MoulinMajority.Adaptive.Late
