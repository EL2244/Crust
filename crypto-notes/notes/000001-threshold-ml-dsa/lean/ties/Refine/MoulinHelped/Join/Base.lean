import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Sessions
import MoulinHelped.Proof.LinkShape
open Rust MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (K : Kem)

/-- The form of n pairs of elements, and the rounds of the tag test. -/
def tagForm (n : ℕ) : Form := (List.replicate n [(false, 8), (true, 16)]).flatten
theorem testing_eq (s : List (Party G)) (n : ℕ) : tagTestRounds s n = [[.echo "coin" s s (tagForm 1)], [.echo "tag key" s s (tagForm n)],
    [.echo "tag gap" s s (tagForm 1)], [.echo "tag test" s s (tagForm 1)]] := rfl
abbrev OnState (G : Setup) := (Wires G × (Unit × GameState G)) × (Safe G × KemState G)

structure Same (l l' : Link G) : Prop where
  (party : l.party = l'.party) (t : l.task = l'.task) (parts : l.parts = l'.parts) (nonce : l.nonce = l'.nonce) (rid : l.sid = l'.sid)
  (dg : l.digest = l'.digest) (nu : l.ditherSalt = l'.ditherSalt) (n : l.n = l'.n) (start : l.start = l'.start) (attempts : l.attempts = l'.attempts)
  (live : l.live = l'.live) (fields : l.fields = l'.fields) (last : l.last = l'.last) (audited : l.audited = l'.audited)
  (open' : l.isOpen = l'.isOpen) (side : l.runBelow.isLeft = l'.runBelow.isLeft) (picks : l.picks = l'.picks)
  («short» : l.fast = l'.fast)

/-- The link has the fields of l', but for the digest and the challenges, which a four-round phase keeps in another form. -/
abbrev Like (l l' : Link G) : Prop := Same { l with digest := l'.digest, picks := l'.picks } l'
theorem Same.like {l l' : Link G} (h : Same l l') : Like l l' := { h with dg := rfl, picks := rfl }
/-- The link stands after the last reply of a batch. -/
abbrev _root_.MoulinHelped.Link.Loaded (l : Link G) : Prop := l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0
theorem facts_long {l : Link G} (h : l.fast = false ∨ l.attempts = 0) (x s common) : l.facts x s common = pure none :=
  if_neg fun u => h.elim (fun e => by simp [e] at u) u.2
theorem owing_idle {l : Link G} (h : l.fast = false ∨ l.attempts = 0) (hn : ¬ l.Loaded) (r) : l.owing r = pure l :=
  (if_neg hn).trans (if_neg fun u => h.elim (fun e => by simp [e] at u) u.2)
theorem deposits_idle {l : Link G} (hn : ¬ l.Loaded) (y : Response G) : l.deposits y = y := by
  cases y <;> first | rfl | exact congrArg Response.sent (if_neg hn)
theorem marked_list (o : Option Bytes) (r : Broadcast G) : (marked o r).list = r.list := by cases o <;> rfl
theorem marked_online (o : Option Bytes) (r : Broadcast G) : (marked o r).request = r.request := by cases o <;> rfl
theorem marked_sum (o : Option Bytes) (r : Broadcast G) : (marked o r).sum = r.sum := by cases o <;> rfl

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
  (passLists : H.l.task.slots ≠ 0 → H.l.party ∈ H.l.task.holders → H.l.n < 18 ∧ (H.l.n + 1 = 18 → H.lists = false))
  (first : H.l.n = 0 → H.lists = false ∧ H.echo = ∅)
  (rid : 1 ≤ H.l.n → (H.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64) (long : H.l.fast = false)
  (before : H.l.n < Linking.passAt H.l.task)
/-- A batch passes its commit point before reply 19. -/
theorem EarlyHolds.idle {a : PrepRun G} {H : Here G} (h : EarlyHolds a H) {l : Link G} (hS : Same l H.l) : ¬ (l.n + 1 = 19 ∧ l.task.attempts ≠ 0) := fun u => by
  have := h.before
  rw [← hS.t, ← hS.n] at this
  rcases e : l.task with _ | ⟨S, key, K⟩ | _ <;> rw [e] at this u <;> first | exact u.2 rfl | skip
  unfold Linking.passAt at this; dsimp only at this; split at this <;> omega
structure LateIs (a : OnlineRun G) (H : Here G) (keep : OutputShares) : Prop where
  (party : a.party = H.l.party) (keep : a.own.2 = keep) (task : a.transcript.task = H.l.task)
  (sent : ∃ y, a.log.head? = some y ∧ y.1.echo = H.echo ∧ y.1.lists = H.lists ∧ y.1.spread = H.spread ∧ y.2 = H.l.last)
  (picks : H.l.picks = match a.log.head?.elim .other (·.1.step) with | .testValue y => Here.picksOf y | _ => [])
  (k0 : H.l.task.slots = 0)
  (rid : (a.transcript.reply 1).sid = fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ a.transcript.past ≠ []) (long : H.l.fast = false)

def LastAt (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) : Bool :=
  (t.rounds.getD n []).any fun | .echo w _ to' .. => decide (i ∉ to' ∧ (t.slots = 0 ∨ w = "locked")) | _ => false
def NoLast (t : MoulinHelped.Task G) (i : Party G) : ℕ → PreCommit G γ → Prop
  | n, .send s k => LastAt t i n = false ∧ (s.step matches .testValue _) = false ∧ ∀ r l, NoLast t i (n + 1) (k r l)
  | _, _ => True
def PassAt (t : MoulinHelped.Task G) (i : Party G) : ℕ → PreCommit G γ → Prop
  | n, .done _ => 2 ≤ n ∧ (t matches .keygen _ → n = 23) ∧ ¬ (i ∈ t.parties \ t.holders) ∧ (t.slots ≠ 0 → n = 18) ∧ n = Linking.passAt t
  | n, .fail => ¬ (t.slots ≠ 0 ∧ i ∈ t.holders ∧ n = 18)
  | n, .send s k => ((t.slots ≠ 0 → i ∈ t.holders → n < 18 ∧ (n + 1 = 18 → s.lists = false)) ∧ n < Linking.passAt t) ∧ ∀ r l, PassAt t i (n + 1) (k r l)
  | _, _ => True

/-- Steps that end with a pool end after reply 19 of a batch, where q holds. -/
def Lands (q : Prop) : ℕ → PostCommit G (Option ReadyBatch) → Prop
  | n, .done b => b ≠ none → q ∧ n = 19
  | _, .fail => True
  | n, .send _ k => ∀ r l, Lands q (n + 1) (k r l)
  | n, .ask _ k => ∀ y, Lands q n (k y)
def maskedAt (t : MoulinHelped.Task G) (attempts n : ℕ) (m : Vals) (y : Party G → Vals) : Vals := if n = 19 ∧ attempts = 0 ∧ t.attempts ≠ 0 then decoded t y else m
/-- The link holds the d of the batch x. -/
def Masks (m : Vals) (x : Option ReadyBatch) : Prop := x.elim True fun y => ∀ k < 2816, (m k).1 = y.maskedKey k
/-- Steps that end with a batch end with the d that the link holds, which is m after n replies, and send nothing after its last reply. -/
def Loads (t : MoulinHelped.Task G) (attempts : ℕ) : ℕ → Vals → PostCommit G (Option ReadyBatch) → Prop
  | _, m, .done x => Masks m x
  | _, _, .fail => True
  | n, m, .ask _ k => ∀ y, Loads t attempts n m (k y)
  | n, m, .send s k => ¬ (n = 19 ∧ attempts = 0 ∧ t.attempts ≠ 0) ∧
      ∀ r y, (s.spread = false → y = r.list) → Loads t attempts (n + 1) (maskedAt t attempts (n + 1) m r.list) (k r y)
theorem loads_none {t : MoulinHelped.Task G} {attempts : ℕ} (ht : attempts ≠ 0 ∨ t.attempts = 0) {g : γ → PostCommit G (Option ReadyBatch)} (hg : ∀ b, g b = .done none ∨ g b = .fail)
    (F : PostCommit G γ) : ∀ n m, Loads t attempts n m (F >>= g) := by
  induction F with
  | done b => intro n m; show Loads t attempts n m (g b); rcases hg b with e | e <;> rw [e] <;> trivial
  | fail => exact fun _ _ => trivial
  | ask x k ih => exact fun n m y => ih y n m
  | send s k ih => exact fun n m => ⟨fun u => ht.elim (· u.2.1) u.2.2, fun r y _ => ih r y _ _⟩
theorem loads_loading {t : MoulinHelped.Task G} (h : t.attempts ≠ 0) (i key word told m) : Loads t 0 17 m (some <$> openMaskedKey t i key word told) := by
  refine ⟨by simp, fun r y _ => ?_⟩
  show Loads t 0 18 _ (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f y) _) _) _)
  unfold fitted
  rcases fit G.point t.parties t.f y with _ | own
  · trivial
  refine ⟨by simp, fun r' y' e => ?_⟩
  cases e rfl
  show Loads t 0 19 _ (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted t.parties t.f r'.list) _) _) _)
  unfold fitted maskedAt decoded
  rw [if_pos ⟨rfl, rfl, h⟩]
  rcases fit G.point t.parties t.f r'.list with _ | c
  · trivial
  exact fun A k hk => (if_pos hk).symm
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
    (∀ y, (a.log.head?.elim .other (·.1.step)) = .testValue y → l.live = (List.range 32).countP (y · ≠ none)) ∧
    ∀ r lst, Lands (l.attempts = 0 ∧ l.task.attempts ≠ 0 ∧ l.party ∈ l.task.parties) (l.n + 1) (kf r lst >>= fin) ∧ ((p.H.spread = false → lst = r.list) →
      Loads l.task l.attempts (l.n + 1) (maskedAt l.task l.attempts (l.n + 1) l.masked r.list) (kf r lst >>= fin))

def entered (H : Here G) (κ : PrepResult G) : PostCommit G (Option ReadyBatch) := match H.l.task with
  | .keygen _ => (fun _ => none) <$> keygenFinish H.l.task H.l.party (H.reply 1).sid 0 0
  | .batch _ key _ => some <$> openMaskedKey H.l.task H.l.party key (H.reply 4).word κ.revealed
  | .reshare _ key ρ => (fun _ => none) <$> resharing H.l.task H.l.party key ρ 0
end Refine.Helped
