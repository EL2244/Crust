import Refine.MoulinCore.Proof.Encode.Math
import Refine.MoulinCore.Proof.Field.Fp
import Refine.MoulinCore.Proof.Field.Fq
import Refine.MoulinCore.Proof.Fips.BitsMath
import Refine.MoulinCore.Proof.Stream.Kept
import Refine.MoulinMajority.Statement.Sessions
open Rust MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (K : Kem)

abbrev OnState (G : Setup) := (Wires G × (Unit × GameState G)) × (Safe G × KemState G)

structure Same (l l' : Link G) : Prop where
  (party : l.party = l'.party) (t : l.task = l'.task) (parts : l.parts = l'.parts) (nonce : l.nonce = l'.nonce) (rid : l.sid = l'.sid)
  (dg : l.digest = l'.digest) (nu : l.ditherSalt = l'.ditherSalt) (n : l.n = l'.n) (start : l.start = l'.start) (attempts : l.attempts = l'.attempts)
  (live : l.live = l'.live) (fields : l.fields = l'.fields) (last : l.last = l'.last) (audited : l.audited = l'.audited)
  (open' : l.isOpen = l'.isOpen) (side : l.runBelow.isLeft = l'.runBelow.isLeft) (picks : l.picks = l'.picks)

structure Secrets (s : Safe G) (l : Link G) (H : Here G) : Prop where
  (sent : ∀ j, (l.sent j).1 = (H.sent j).1 ∧
    (s.kems.getD (l.sent j).2 [] = List.ofFn (H.sent j).2 ∨ l.sent j = ([], 0) ∧ H.sent j = ([], 0)))
  (seeds : l.seeds.map (s.names.getD · []) = H.seeds) (seedsIn : ∀ c ∈ l.seeds, c < s.names.length)
  (audited : l.party ∈ l.task.rounders → ∀ c ∈ l.audited, c < l.seeds.length)
  (keys : ∀ j ∈ l.task.partyList ++ l.task.receiverList, j ≠ l.party → (1 ≤ l.n ∨ l.party ∈ l.task.parties ∧ j ∈ l.task.parties ∧ ¬ l.task matches .keygen _) →
    s.pairs.getD (l.keys j) [] = H.keys j ∧ l.keys j < s.pairs.length)
  (runs : 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, s.names.getD (l.runs j) [] = H.runs j)

/-- The value of a program whose calls have fixed answers. -/
def Tables.valueOf {Q : Type} {R : Q → Type} {α : Type} (answer : (q : Q) → R q) : Prog Q R α → α
  | .ret a => a
  | .draw p k => valueOf answer (k p.support_nonempty.some)
  | .ask q k => valueOf answer (k (answer q))
/-- A step that sends no message ends with its value, and one that waits stops. -/
inductive Exit (α : Type) | ok (a : α) | stop
def exec (X : Tables) {α : Type} (p : Prog Query Query.Ans α) (l : Line) : Exit α × Line :=
  match next X p l with | .done a l' => (.ok a, l') | .wait _ _ l' => (.stop, l')
def Line.leave (l : Line) (m : Option Bytes) : Line := { l with left := some m }
def Host.dec (h : Host) (X : Tables) (ct : Bytes) : Coins := X.K.dec (X.K.gen h.seed).2 ct
abbrev Line.past (_ : Line) : List Unit := []
abbrev Line.stopped (_ : Line) : Bool := false
abbrev Here.bare (_ : Here G) : Bool := false

structure Paused (G : Setup) (β : Type) where (H : Here G) (go : Got → Run G β)
def Paused.prog (p : Paused G β) (got : Got) : Prog Query Query.Ans (Except Halt (β × Here G)) := ((p.go got).run p.H).run
def Paused.Early (p : Paused G β) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (lock : Bool)
    (rest : Last (PrepResult G) → Run G β) : Prop :=
  p.go = fun got => Here.answer K lock got >>= Here.onward (fun r l => early K (kf r l)) >>= rest
def Paused.Late (p : Paused G β) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)
    (kf : Broadcast G → (Party G → Vals) → PostCommit G γ) (lock : Bool) (rest : Last γ → Run G β) : Prop :=
  p.go = fun got => Here.answer K lock got >>= Here.onward (fun r l => late K keep serve (kf r l)) >>= rest

structure EarlyHolds (a : PrepRun G) (H : Here G) : Prop where
  (party : a.party = H.l.party) (named : a.own.1.named = H.named) (handed : a.own.1.received = H.handed) (dith : a.own.2 = H.dith)
  (sent : ∃ y, a.log.head? = some y ∧ y.1.echo = H.echo ∧ y.1.lists = H.lists ∧ y.1.spread = H.spread ∧ y.2 = H.l.last)
  (past : a.transcript.past.length = H.past.length) (count : a.transcript.past.length = H.l.n) (task : a.transcript.task = H.l.task)
  (replies : ∀ n, (a.transcript.reply n).sid = (H.reply n).sid ∧ (a.transcript.reply n).word = (H.reply n).word)
  (passLists : H.l.task.slots ≠ 0 → H.l.party ∈ H.l.task.signers → H.l.n < 18 ∧ (H.l.n + 1 = 18 → H.lists = false))
  (first : H.l.n = 0 → H.lists = false ∧ H.echo = ∅)
  (rid : 1 ≤ H.l.n → (H.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64)
structure LateIs (a : OnlineRun G) (H : Here G) (keep : OutputShares) : Prop where
  (party : a.party = H.l.party) (keep : a.own.2 = keep) (task : a.transcript.task = H.l.task)
  (sent : ∃ y, a.log.head? = some y ∧ y.1.echo = H.echo ∧ y.1.lists = H.lists ∧ y.1.spread = H.spread ∧ y.2 = H.l.last)
  (picks : H.l.picks = match a.log.head?.elim .other (·.1.step) with | .testValue y => Here.picksOf y | _ => [])
  (k0 : H.l.task.slots = 0)
  (rid : (a.transcript.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ a.transcript.past ≠ [])

def LastAt (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) : Bool :=
  (t.rounds.getD n []).any fun | .echo w _ to' .. => decide (i ∉ to' ∧ (t.slots = 0 ∨ w = "locked")) | _ => false
def NoLast (t : MoulinMajority.Task G) (i : Party G) : ℕ → PreCommit G γ → Prop
  | n, .send s k => LastAt t i n = false ∧ (s.step matches .testValue _) = false ∧ ∀ r l, NoLast t i (n + 1) (k r l)
  | _, _ => True
def PassAt (t : MoulinMajority.Task G) (i : Party G) : ℕ → PreCommit G γ → Prop
  | n, .done _ => 2 ≤ n ∧ (t matches .keygen _ → n = 23) ∧ ¬ (i ∈ t.parties \ t.signers) ∧ (t.slots ≠ 0 → n = 18)
  | n, .fail => ¬ (t.slots ≠ 0 ∧ i ∈ t.signers ∧ n = 18)
  | n, .send s k => (t.slots ≠ 0 → i ∈ t.signers → n < 18 ∧ (n + 1 = 18 → s.lists = false)) ∧ ∀ r l, PassAt t i (n + 1) (k r l)
  | _, _ => True

def MirrorE (s : OnState G) (c : ℕ) (p : Paused G β) (rest : Last (PrepResult G) → Run G β) : Prop :=
  ∃ l e a kf lock, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ Secrets s.2.1 l p.H ∧ l.runBelow = .inl e ∧
    s.1.2.2.1.runs[e]? = some a ∧ EarlyHolds a p.H ∧ a.wait = some kf ∧ p.Early K kf lock rest ∧
    lock = (a.log.head?.any fun y => y.1.step matches .commit) ∧
    (l.n = 0 → ∀ r lst ν, kf { r with nonces := ν } lst = kf r lst) ∧ (∀ r lst, NoLast l.task l.party (l.n + 1) (kf r lst) ∧ PassAt l.task l.party (l.n + 1) (kf r lst)) ∧
    l.task.Ok ∧ l.isOpen = true ∧ l.attempts = 0 ∧ p.H.bare = false ∧ (l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧
    l.party ∈ l.task.partyList ++ l.task.receiverList ∧
    (l.n = 0 → ∀ j ∈ (l.fields.filter (l.party ∈ ·.senders l.task)).flatMap (·.targets l.task l.party),
      s.2.1.kems.getD (l.sent j).2 [] = List.ofFn (p.H.sent j).2)
def MirrorL (s : OnState G) (c : ℕ) (p : Paused G β) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)
    (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) : Prop :=
  ∃ l e a kf lock, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ Secrets s.2.1 l p.H ∧ l.runBelow = .inr e ∧
    s.1.2.2.2.runs[e]? = some a ∧ LateIs a p.H keep ∧ a.wait = some (fun r lst => kf r lst >>= fin) ∧
    p.Late K keep serve kf lock rest ∧ lock = (a.log.head?.any fun y => y.1.step matches .commit) ∧
    l.task.Ok ∧ l.isOpen = true ∧ 2 ≤ l.n ∧ (l.task matches .keygen _ → 23 ≤ l.n) ∧ p.H.bare = false ∧ l.taken = p.H.l.taken ∧
    (l.n = 2 → l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧
    ∀ y, (a.log.head?.elim .other (·.1.step)) = .testValue y → l.live = (List.range 32).countP (y · ≠ none)

def entered (H : Here G) (κ : PrepResult G) : PostCommit G (Option ReadyBatch) := match H.l.task with
  | .keygen _ => (fun _ => none) <$> keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0
  | .batch _ key _ => some <$> openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed
  | .reshare _ key ρ => (fun _ => none) <$> resharing H.l.task H.l.party key ρ 0
end Refine.Moulin
