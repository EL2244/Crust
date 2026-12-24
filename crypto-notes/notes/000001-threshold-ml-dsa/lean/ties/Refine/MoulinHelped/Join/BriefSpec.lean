import Refine.MoulinHelped.Join.Base
open MoulinMajority MoulinHelped
/-! # What a link of the game holds of a short phase that waits -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (K : Kem)

/-- The steps of a short phase from round n (from 0): no round has tags or lists, and only round 3 tests the message before it. -/
def Brisk : ℕ → PostCommit G Unit → Prop
  | n, .ask x k => (x matches .offsets ..) = true ∧ ∀ y, Brisk n (k y)
  | n, .send s k => (s.echo = ∅ ∧ s.lists = false ∧ s.spread = false ∧ (n < 3 → ∀ v, s.holds v) ∧ ∀ r l, k r l = k r 0) ∧
      ∀ r l, Brisk (n + 1) (k r l)
  | _, _ => True
/-- The step that round n (from 0) sends. -/
def StepAt : ℕ → Step → Prop | 0, .w .. | 1, .testValue _ | 2, .accept _ | 3, .release _ => True | _, _ => False
/-- The challenges that a step names. -/
def picksAt : Step → Bytes | .testValue y => Here.picksOf y | _ => []
/-- A challenge is short, and comes on an attempt of the phase alone. -/
def Fair : (x : Ask) → x.Ans → Prop
  | .offsets _ _ _ wt, y => ∀ τ, ∀ a ∈ y τ, wt τ ≠ none ∧ ∀ e, |a.c e| ≤ 1
  | _, _ => True
/-- From round n on, the steps on the game's points o, with what a link that owes e adds, show what they show on keep. pk holds
the challenges, and u and v are the last messages in full. -/
def Paid (t : MoulinHelped.Task G) (i : Party G) (e : Vals) (o keep : OutputShares) : ℕ → Bytes → Vals → Vals → PostCommit G Unit → Prop
  | n, pk, u, v, .ask x k => ∀ y, Fair x y → Paid t i e o keep n pk u v (k y)
  | n, pk, u, v, .send s k => StepAt n s.step ∧ (s.holds u ↔ s.holds v) ∧ (∀ r r', r.sum = r'.sum → k r 0 = k r' 0) ∧
      ∀ l : Link G, l.task = t → l.party = i → l.owed = e → (n = 2 → l.picks = pk) → ∀ x,
        let a := (s.body (additiveShares t i o)).sum + (x + l.owes s.step); let b := (s.body (additiveShares t i keep)).sum + x
        s.shown a = s.shown b ∧ ∀ r, Paid t i e o keep (n + 1) (picksAt s.step) a b (k r 0)
  | _, _, _, _, _ => True
/-- The link's digest is the context of the last pad, its d is that of the phase, and it names the attempts until the first reply. -/
def Guards (l : Link G) (H : Here G) : Prop := l.digest = H.context ∧ (∀ k < 2816, (l.masked k).1 = H.masked k) ∧
  l.picks = if l.n = l.start then H.asked else H.l.picks
/-- The end of a short phase's session. -/
def briefEnd : Last Unit → Last Bool | .done _ => .done false | .last m => .last m
def Paused.Short (p : Paused G (Last Bool)) (keep : OutputShares) (kf : Broadcast G → (Party G → Vals) → PostCommit G Unit) : Prop :=
  p.go = fun got => briefEnd <$> (Here.answer K false got >>= Here.onward fun r l => lateShort K keep (serve keep) (kf r l))
/-- Link c stands as the short phase p that waits. The steps keep its last message in full under its digest. -/
def MirrorS (s : OnState G) (c : ℕ) (p : Paused G (Last Bool)) (keep : OutputShares) : Prop :=
  ∃ l e a kf, s.1.1.links[c]? = some l ∧ Like l p.H.l ∧ Secrets s.2.1 l p.H ∧ l.runBelow = .inr e ∧ s.1.2.2.2.runs[e]? = some a ∧
    s.1.2.2.2.fast.waits.lookup e = some kf ∧ (∀ r, Paid l.task l.party l.owed a.own.2 keep (l.n - l.start + 1) p.H.l.picks
      ((s.1.2.2.2.fast.marks.lookup (a.party, a.transcript)).getD 0) p.H.full (kf r 0)) ∧ p.Short K keep kf ∧
    (l.fast = true ∧ l.isOpen = true ∧ l.task.Ok ∧ l.task.slots = 0 ∧ l.task.attempts ≠ 0 ∧ l.attempts ≠ 0 ∧ 3 ≤ l.start ∧ l.start ≤ l.n ∧ l.n < l.start + 3) ∧
    (a.party = l.party ∧ (Guards l p.H ∧ ∀ r r', r.sum = r'.sum → kf r 0 = kf r' 0) ∧ a.transcript.task = l.task ∧ a.result = none ∧ a.wait = none ∧ a.transcript.past ≠ []) ∧
    (p.H.echo = ∅ ∧ p.H.lists = false ∧ p.H.spread = false ∧ l.taken = p.H.l.taken) ∧
    (∀ y, (a.log.head?.elim .other (·.1.step)) = .testValue y → l.live = (List.range 32).countP (y · ≠ none)) ∧
    (p.H.l.picks = match a.log.head?.elim .other (·.1.step) with | .testValue y => Here.picksOf y | _ => []) ∧
    ∀ r lst, kf r lst = kf r 0 ∧ Brisk (l.n - l.start + 1) (kf r lst)
/-- What a step of the short phase with run number e, which was a, does to the game's steps: it adds the reply r, at most a
message under the new digest, and changes no other phase's steps. -/
structure Briefed (e : ℕ) (a : OnlineRun G) (r : Broadcast G) (z z' : State G) : Prop where
  (same : z'.tags = z.tags ∧ z'.stored = z.stored ∧ z'.reports = z.reports ∧ z'.sessions = z.sessions ∧ z'.attemptsSpent = z.attemptsSpent)
  runs : ∃ log, z'.runs = z.runs.set e { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := log }
  waits : ∀ e', e' ≠ e → z'.fast.waits.lookup e' = z.fast.waits.lookup e'
  marks : z'.fast.marks = z.fast.marks ∨ ∃ y, z'.fast.marks = ((a.party, ⟨a.transcript.task, r :: a.transcript.past⟩), y) :: z.fast.marks
end Refine.Helped
