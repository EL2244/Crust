import Refine.MoulinMajorityFull.Proof.LocalRuns
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (K : Kem)

abbrev OnState (G : Setup) := (Wires G × (Unit × GameState G)) × (Safe G × KemState G)

structure Same (l l' : Link G) : Prop where
  (party : l.party = l'.party) (t : l.task = l'.task) (parts : l.parts = l'.parts) (nonce : l.nonce = l'.nonce) (sid : l.sid = l'.sid)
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

inductive Next (α : Type) | done (a : α) (l : Line) | wait (m : Option Bytes) (k : Got → Prog Query Query.Ans α) (l : Line)
  | stop (l : Line) | spent
def next (X : Tables) {α : Type} : Prog Query Query.Ans α → Line → Next α
  | .ret a, l => .done a l
  | .draw p k, l => next X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .trade m, k => .wait m k l
    | .fn f, k => next X (k (X.call f)) l
    | .ora z, k => next X (k (X.ora z)) l
    | .leave m, k => next X (k ()) (l.leave m)
    | .fresh pu, k => match l.fresh pu with | (some (.fresh y), l') => next X (k (y.map X.source)) l' | (_, l') => .stop l'
    | .lacks a, k => match l.lacks a with | (some (.lacks b), l') => next X (k b) l' | (_, l') => .stop l'
    | .create a x, k => match l.create a x with | (some (.create b), l') => next X (k b) l' | (_, l') => .stop l'
    | .filled e, k => match l.filled e with | (some (.sound b), l') => next X (k b) l' | (_, l') => .stop l'
    | .dec ct, k => match l.dec X ct with | (some (.dec c), l') => next X (k c) l' | (_, l') => .stop l'
    | .spent, _ => .spent

structure Paused (G : Setup) (β : Type) where (H : Here G) (go : Got → Run G β)
def Paused.prog (p : Paused G β) (got : Got) : Prog Query Query.Ans (Except Halt (β × Here G)) := ((p.go got).run p.H).run
def Here.answer (lock : Bool) (got : Got) : Run G (Last (Broadcast G × (Party G → Vals))) := match got with
  | none => Here.ended lock
  | some (common, private', _) => Last.done <$> Here.take K common private'
def Here.onward {γ : Type} (go : Broadcast G → (Party G → Vals) → Run G (Last γ)) : Last (Broadcast G × (Party G → Vals)) → Run G (Last γ)
  | .last m => pure (.last m)
  | .done (r, l) => go r l
def Paused.Early (p : Paused G β) (kf : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)) (lock : Bool)
    (rest : Last (PrepResult G) → Run G β) : Prop :=
  p.go = fun got => Here.answer K lock got >>= Here.onward (fun r l => early K (kf r l)) >>= rest
def Paused.Late (p : Paused G β) (keep : OutputShares) (serve : (x : Ask) → Run G x.Ans)
    (kf : Broadcast G → (Party G → Vals) → PostCommit G γ) (lock : Bool) (rest : Last γ → Run G β) : Prop :=
  p.go = fun got => Here.answer K lock got >>= Here.onward (fun r l => late K keep serve (kf r l)) >>= rest

structure EarlyIs (a : PrepRun G) (H : Here G) : Prop where
  (party : a.party = H.l.party) (named : a.own.1.named = H.streams) (received : a.own.1.received = H.received) (dither : a.own.2 = H.dither)
  (sent : ∃ y, a.log.head? = some y ∧ y.1.echo = H.echo ∧ y.1.lists = H.lists ∧ y.1.spread = H.spread ∧ y.2 = H.l.last)
  (past : a.transcript.past.length = H.past.length) (count : a.transcript.past.length = H.l.n) (task : a.transcript.task = H.l.task)
  (replies : ∀ n, (a.transcript.reply n).sid = (H.reply n).sid ∧ (a.transcript.reply n).word = (H.reply n).word)
  (passLists : H.l.task.slots ≠ 0 → H.l.party ∈ H.l.task.signers → H.l.n < 18 ∧ (H.l.n + 1 = 18 → H.lists = false))
structure LateIs (a : OnlineRun G) (H : Here G) (keep : OutputShares) : Prop where
  (party : a.party = H.l.party) (keep : a.own.2 = keep) (task : a.transcript.task = H.l.task)
  (sent : ∃ y, a.log.head? = some y ∧ y.1.echo = H.echo ∧ y.1.lists = H.lists ∧ y.1.spread = H.spread ∧ y.2 = H.l.last)
  (picks : H.l.picks = match a.log.head?.elim .other (·.1.step) with | .testValue y => Here.picksOf y | _ => [])
  (k0 : H.l.task.slots = 0)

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
    s.1.2.2.1.runs[e]? = some a ∧ EarlyIs a p.H ∧ a.wait = some kf ∧ p.Early K kf lock rest ∧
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
def EndsE (t : MoulinMajority.Task G) (share : Vals) (d : Duty G) (rest : Last (PrepResult G) → Run G β)
    (tail : Last (Option ReadyBatch) → Run G β) : Prop :=
  ∀ κ (H : Here G), H.l.task = t → (rest (.done κ)).run H =
    (do let keep ← pass κ share; let H ← get; late K keep (serve d keep) (entered H κ) >>= tail).run H
end Refine.MoulinMajorityFull
