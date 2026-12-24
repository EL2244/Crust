import MoulinUnaided.Requests.Statement.Joined
import MoulinUnaided.Refused.Joined.Statement
/-! # Requests that list attempts, under many keys

The parties of `Statement/Lists` on the resource of `Statement/ManyKeys`: up to `G` key generations, each with a key of its own, and requests that list attempts. A forgery under any key
counts, for the win of Model.bearing. The reduction first splits each request into single attempts, as in `Lists`, and then guesses the attacked key, as in `ManyKeys`.
The second part puts this scheme after the engine, as `JoinedMany` does for single attempts. The caps count over all keys. The board is ideal here, corruption is
static, and all else is as these files and `Requests/Statement/Joined` list it. Not restated: the tie of this chance at `G = 1` to that of `Lists`, `SameView`, and a witness over ideal parts. -/
noncomputable section
namespace MoulinUnaided.Lists.Keys
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)

/-! ## The scheme -/
@[reducible] def protocol' (G : ℕ) (Q : Caps) : Protocol τ' Oracle Oracle.Answer rounds' where
  In := In ⊕ Reply
  Out := (protocol Q).Out
  State := State
  Shared := Prep × Keys
  Ask := Ask
  Ans := Ask.Ans
  setup := do pure ((), fun _ => (.init, fun _ => none), .empty, ⟨.ofFn (← sample (each G fun _ => Stock.key)), 0⟩)
  card _ i := i
  coins := .pure ()
  step i n x _ s := step i n s x
  ideal := (manyProtocol G Q).ideal
  verify := (protocol Q).verify
abbrev lists (G : ℕ) (Q : Caps) : Scheme τ' Oracle Oracle.Answer := (protocol' G Q).onBoard
/-- The rules of `Lists.model'`. -/
def model' (G : ℕ) (Q : Caps) : Model (lists G Q) :=
  { Model.static fun c => c.T - 1 with
    allows w _ _ x := {y : ℕ × Slot | ∃ h S msg l, y.2 ∈ l ∧ let c : Command τ' := .sign ⟨h, S, msg, .inr (y.1, l)⟩
      x = .inl c ∨ ∃ i n, w.Started i n c}.encard ≤ Q.attempts }
/-- The chance of a forgery under any of the keys. -/
def forgery (G : ℕ) (Q : Caps) (C : Finset ℕ) (A : Adversary (lists G Q) (Forgery τ')) : ℝ :=
  (model' G Q).adv (.random Oracle.law) C ((model' G Q).bearing.unanswered 4) A

/-! ## The reduction to requests of one attempt, as in `Lists` -/
variable {G : ℕ} {Q : Caps}
abbrev Outer (G : ℕ) (Q : Caps) := Prog (Move (many G Q)) Move.Reply
def pass (x : Move (many G Q)) : Outer G Q x.Reply := call x
/-- What the reduction keeps, all of it public: the log, the requests, the spent attempts, and a board with the joint messages
at the value 0 and the order of all acts. -/
structure Seen (G : ℕ) (Q : Caps) where (log : Log (lists G Q)) (orders : ℕ → ℕ → Option Order) (spent : Set (ℕ × ℕ × Slot)) (board : Board rounds')
/-- A step in the game with single attempts and `G` keys, and the acts that it made. -/
def pushed (i k : ℕ) (x : Command τ ⊕ In) : Outer G Q ((Move.step (S := many G Q) i k x).Reply × List (Act rounds Unit Unit)) := do
  pure (← pass (.step i k x), (← pass (.ideal none (.inr (.inr .heads)))).getD [])
namespace Seen
variable (u : Seen G Q) (i n : ℕ)
def round (o : Order) (x : Slot → Command τ ⊕ In) (notes : List (Note τ')) : Outer G Q (((lists G Q).Out × List (Note τ')) × Seen G Q) := do
  let (l, _) ← turns (fun a _ => (fun r => (r.2, ())) <$> pushed i (run n a) (x a)) o.list ()
  pure <| match placeOf o (sends l) with
    | none => ((none, []), u)
    | some p =>
      let B := (follows l).elim u.board fun k => (u.board.act u.log.Corrupt i (.follow k)).2
      ((none, notes), ⟨u.log, update u.orders i (update (u.orders i) n o), u.spent ∪ {y | ∃ a ∈ sends l, y = (i, o.sid, a.1)},
        (B.act u.log.Corrupt i (.send p 0)).2⟩)
def aside (x : Command τ ⊕ In) : Outer G Q (((lists G Q).Out × List (Note τ')) × Seen G Q) := do
  let (y, l) ← pushed i (run n none) x; let y := y.getD (none, [])
  pure ((y.1, y.2.filterMap note), { u with board := { u.board with heads := u.board.heads ++ l.map (widen id) } })
def step : Command τ' ⊕ In ⊕ Reply → Outer G Q (((lists G Q).Out × List (Note τ')) × Seen G Q)
  | .inl (.sign ⟨h, S, msg, .inr (sid, l)⟩) => if ok : l.Nodup ∧ ∀ a ∈ l, (i, sid, a) ∉ u.spent then
      u.round i n ⟨sid, l, ok.1, msg, []⟩ (fun a => .inl (.sign ⟨hold h, S, msg, .attempt sid a⟩)) [.release []]
    else pure ((none, []), u)
  | .inl c => (plain c).elim (pure ((none, []), u)) fun c => u.aside i n (.inl c)
  | .inr (.inl x) => u.aside i n (.inr x)
  | .inr (.inr y) => (u.orders i n).elim (pure ((none, []), u)) fun o => u.round i n { o with view := y :: o.view } (fun a => .inr (y.at a)) []
/-- The sums of single attempts are read only once the joint message of each honest signer is in. -/
def look : (y : Look rounds') → Outer G Q (y.Ans × Seen G Q)
  | .sum (.inl p, S) => if p.attempt = none then (fun v => (v.join.map (·, 0), u)) <$> pass (.ideal none (.inr (.inr (.sum (p, S)))))
    else pure ((u.board.look u.log.Corrupt (.sum (Sum.inl p, S))).1, u)
  | .sum (.inr r, S) => let v := (u.board.look u.log.Corrupt (.sum (Sum.inr r, S))).1
    if v.isSome ∧ (honest u.log.Corrupt S).Nonempty then do
      let (l, _) ← turns (fun a _ => (fun v => ([v.join.getD 0], ())) <$> pass (.ideal none (.inr (.inr (.sum (r.single a))))))
        (r.order.list.filter (· ∈ r.alive)) ()
      pure (some (0, fun a => (l.lookup a).getD 0), u)
    else pure (v, u)
  | .check (.inl p, S) => (fun v => (v.join, u)) <$> pass (.ideal none (.inr (.inr (.check (p, S)))))
  | .offer j σ p => (fun _ => ((), u)) <$>
      pass (.ideal none (.inr (.inr (.offer j (σ.bind fun x => (narrow x.1).map (·, x.2)) (p.bind narrow)))))
  | y => pure ((u.board.look u.log.Corrupt y).1, { u with board := (u.board.look u.log.Corrupt y).2 })
end Seen
def listHost : (x : Move (lists G Q)) → Seen G Q → Outer G Q (x.Reply × Seen G Q)
  | .oracle z, u => (·, u) <$> pass (.oracle z)
  | .step i n x, u => if ¬ u.log.Corrupt i ∧ (model' G Q).allows u.log i n x ∧ (x.isLeft → ∀ c, ¬ u.log.Started i n c) then
      (fun r => (some r.1, { r.2 with log := u.log.add (.step i n x r.1.1 r.1.2) })) <$> u.step i n x
    else pure (none, u)
  | .corrupt _, u => pure (none, u)
  | .ideal c (.inl y), u => (·, u) <$> pass (.ideal c (.inl y))
  | .ideal c (.inr (.inl y)), u => pure (if ∀ i ∈ c, u.log.Corrupt i then some (Act.idle (τ := τ') y) else none, u)
  | .ideal c (.inr (.inr y)), u => if ∀ i ∈ c, u.log.Corrupt i then (fun r => (some r.1, r.2)) <$> u.look y else pure (none, u)
/-- The adversary against single attempts under `G` keys that the reduction makes of `A`. -/
def unlist (C : Finset ℕ) (A : Adversary (lists G Q) (Forgery τ')) : Adversary (many G Q) (Forgery τ) := fun _ =>
  (fun r => ⟨hold r.1.origin, r.1.msg, r.1.sig⟩) <$> (A ((), fun i => if i ∈ C then some (.init, fun _ => none) else none)).serve listHost
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ _ => none, ∅, .init _⟩

/-- A move against the scheme with one key, as the same move against this scheme. -/
def toMany : (x : Move (Lists.lists Q)) → Prog (Move (lists G Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := lists G Q) z)
  | .step i n x => call (Move.step (S := lists G Q) i n x)
  | .corrupt i => call (Move.corrupt (S := lists G Q) i)
  | .ideal c x => call (Move.ideal (S := lists G Q) c x)

/-! ## Claims -/
/-- **A forger under any key wins no more often than `G` adversaries against the core together**, one for each guess. -/
def ToCore : Prop := ∀ G Q C A, Q.names = 1 → forgery G Q C A ≤ ∑ g ∈ range G, (Core.game Q).chance (toCore Q C (atKey g C (unlist C A)))
/-- **Calls of the `G` forgers against the scheme with one key**, which `toCore` and `reduction` run, for `n` oracle calls and `M` other moves. -/
def Counted : Prop := ∀ G Q C (A : Adversary (lists G Q) (Forgery τ')) n M g, (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M →
  (∀ i, Law.Calls Move.isOracle (atKey g C (unlist C A) i) (n + 2497 * M)) ∧ Sends Move.isOracle (atKey g C (unlist C A)) (128 * M)
/-- **And so solvers for ML-DSA-65's own problems**, for each guess. -/
def Secure : Prop := ∀ G Q C (A : Adversary (lists G Q) (Forgery τ')) α n M, Q.names = 1 → IdealSigner.Range Q.signer α →
  (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 2497 * M + 558 * (128 * M) ≤ 2 ^ 256 →
  let B g := reduction Q C (atKey g C (unlist C A)); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (n + 2497 * M) (128 * M) ∧
  forgery G Q C A ≤ ∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (n + 2497 * M) (128 * M) / 2 ^ 512) +
    G * Q.extra (n + 2497 * M) (128 * M)
end MoulinUnaided.Lists.Keys

namespace MoulinUnaided.Requests.Many
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' lists)
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)

/-! ## After the engine -/
/-- A new session enters under the cap `G`, with the parties' parts drawn from `p` and the live attempts `L`. -/
def admit (sid : ℕ) (t : Task) (L : Slot → Prop) (p : PMF (ℕ → Fetched)) (w : (after Q Z C R).σ) :
    Prog Oracle Oracle.Answer (Option Unit × (after Q Z C R).σ) := let g := w.1.1; let b := g.shared.1.1
  if Joined.Many.Takes G Q C b sid t then (fun f => (some (), ({ g with shared := (({ Joined.Many.name G Q C b sid t with drawn := update b.drawn sid (some f) }, 0),
    g.shared.2) }, update w.1.2 sid L), w.2)) <$> sample p
  else pure (some (), w)
/-- The game after the final check. The functionality draws by `redrawn`. -/
def later : Engine.After (rest Q Z C R).face (Forgery τ') := { after Q Z C R with
  enter v e := admit G Q Z C R v.sid (taskOf v.key e.t) (Live e.t (unlisted e.told)) (handed v (Engine.honestPart e))
  answer := fun
    | .inr (some v, .final a u out), w => if Engine.Consistent layout w.2 a u out then
        admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (unlisted out.told)) (redrawn v a u out) w else pure (none, w)
    | x, w => (after Q Z C R).answer x w }
/-- The translator of `Requests`, under the same cap. -/
def translator : (x : (rest Q Z C R).Call) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (lists Q)) Move.Reply ((rest Q Z C R).Reply x × Lives × Tossed (Z.setup C R) × Prep)
  | .inr (some v, .final a u out), w => let t := taskOf v.key a.t
    if Engine.Consistent layout w.2.1 a u out then
      if Joined.Many.Takes G Q C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := lists Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (unlisted out.told)), w.2.1, Joined.Many.name G Q C w.2.2 v.sid t)
      else pure (some (), w)
    else pure (none, w)
  | x, w => Requests.translator Q Z C R x w
variable {Q Z C R}
def translate (B : (rest Q Z C R).I → Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ')) :
    Adversary (Lists.Keys.lists G Q) (Forgery τ') := fun i =>
  (Prod.fst <$> (B i).serve (translator G Q Z C R) (fun _ _ => False, [], .empty)).via Lists.Keys.toMany
/-- **The functionality shows no more than the preprocessing of the scheme with lists and many keys.** -/
def Translates : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (later G Q Z C R).ideal.chance B ≤ Lists.Keys.forgery G Q C (translate G B)
/-- **The game keeps the rules that the engine's theorem asks of it.** -/
def Ruled : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ), Z.Ok C → (later G Q Z C R).IdealRules layout
/-- **With one key generation this is the game of `Requests`.** -/
def One : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ), later 1 Q Z C R = drawn Q Z C R
end MoulinUnaided.Requests.Many
