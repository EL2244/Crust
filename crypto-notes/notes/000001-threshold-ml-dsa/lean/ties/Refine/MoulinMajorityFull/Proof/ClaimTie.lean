import Refine.MoulinMajorityFull.Proof.ClaimFed
import Refine.MoulinMajorityFull.Proof.ClaimTieBytes
import Refine.MoulinMajorityFull.Proof.ClaimTieReports
import Refine.MoulinMajorityFull.Proof.ClaimTieWrites
import Refine.MoulinMajorityFull.Proof.GrantCount
import Refine.MoulinMajorityFull.Proof.JoinHelperBase
import Refine.MoulinMajorityFull.Proof.JoinPlanReads
import Refine.MoulinMajorityFull.Proof.JoinShortBase
import Refine.MoulinMajorityFull.Proof.PartyBounds
import Refine.MoulinMajorityFull.Proof.PartyGate
import Refine.MoulinMajorityFull.Proof.PartyQ
import Refine.MoulinMajorityFull.Proof.PartyTakesCalls
import Refine.MoulinMajorityFull.Proof.RelayFins
import Refine.MoulinMajorityFull.Proof.RelayLayer
/-! # The relation between a model of the party's calls and the game beside it

Keeps (Proof.ClaimFollow) asks for a relation between the world of a program and the state of the game beside it. Tied
is that relation for the model partyQ (Proof.PartyQ) at the relay of Proof.RelayLayer. The state beside holds the
states of the relay, of the layer of approvals and of the game on bytes. Tied says that host keys and committees
agree, that each process agrees with the relay's copy and with the layer's approvals, that each waiting run stands for
its link below, that the disks agree with the relay's list and the layer's reports, that the counts agree, and that
the world is not broken. The modules Proof.ClaimKeeps… show that each kind of move keeps it. -/
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β B W : Type}

/-- The relay of Proof.RelayLayer with the last step fin, as a relay with no oracles of its own. -/
def relayPlain (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) : PlainRelay G α β :=
  ⟨St G, fun pk => pure (pk, { pk := pk }), St.host k N, fin⟩
theorem relayPlain_layer (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) : (relayPlain k N fin).layer = relay k N fin := rfl

/-- The state of the game beside the code, at that relay. -/
abbrev Beside (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) := (beside k (relayPlain k N fin) out last).σ
section
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
  {last : LayerOutput G β → State G → Box.X Bool}
def Beside.st (t : Beside k N fin out last) : St G := t.1
def Beside.held (t : Beside k N fin out last) : Hosts G := t.2.1
def Beside.below (t : Beside k N fin out last) : OnState G := ((t.2.2.1.1, t.2.2.1.2), t.2.2.2)
def Beside.wires (t : Beside k N fin out last) : Wires G := t.2.2.1.1
end

structure CommitteesTied (X : Tables) (hist : List Point) (ws : List (ℕ × Bytes)) (s : St G) (d : Hosts G) : Prop where
  world : s.committees.map (fun x => (x.1, x.2.1)) = ws
  hashes : ∀ x ∈ s.committees, x.2.2 = hashOf X x.2.1
  duty : d.committees = s.committees.map fun x => (x.1, x.2.2)
  laid : ∀ x ∈ s.committees, ∀ n, 1 ≤ n → n ≤ committeeSize x.2.1 → ∃ j, partyAt (G := G) x.1 n = some j
  bytes : ∀ x ∈ s.committees, Laid G x.1 x.2.1
  inj : ∀ x ∈ s.committees, ∀ x' ∈ s.committees, x.2.2 = x'.2.2 → x = x'
  seen : ∀ x ∈ s.committees, (Sum.inr (Fun.hash (encode [label "cohort", x.2.1])) : Point) ∈ hist
/-- Each reply that the line holds is short enough for the code's words: eight times the length of each part plus 64, and
the number of the round, fit a word. -/
def ShortPast (l : Line) : Prop := ∀ c p n, Answer.got (some (c, p, n)) ∈ l.past →
  8 * c.length + 64 ≤ Aeneas.Std.Usize.max ∧ 8 * p.length + 64 ≤ Aeneas.Std.Usize.max ∧ n ≤ Aeneas.Std.Usize.max
/-- How an error of the model reads as a halt of a run on bytes: a disclosure as disclosed, a failed echo as a complaint
or a failure, a name that is taken or an error of the disk as disk, a failed source as source, and each other error as
a failure. -/
def endKindQ {B : Type} : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Halt → Prop
  | .Err .shown, e => e = .disclosed
  | .Err (.failed 4), e => e = .complaint ∨ e = .fail
  | .Err (.failed 11), e => e = .disk
  | .Err .disk, e => e = .disk
  | .Err .source, e => e = .source
  | .Err _, e => e = .fail
  | .Ok _, _ => False
theorem endKindQ_err {B : Type} : ∀ (t : Aeneas.Std.core.result.Result (DoneQ B) EndQ) e, endKindQ t e → ∃ y, t = .Err y
  | .Err y, _, _ => ⟨y, rfl⟩
  | .Ok _, _, h => h.elim
/-- The bytes list the attempts ts with their count. The list is not empty, rises, and holds only attempts that the ready
batch has left. -/
def AttemptsOk (pool : ReadyBatch) (attempts : Bytes) (ts : List ℕ) : Prop :=
  attempts = counted (attempts.tail.map (·.val)) ∧ ts = attempts.tail.map (·.val) ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧
    ∀ τ ∈ ts, pool.image τ ≠ none
/-- The model's ready batch rb stands for the game's. On each approved message and list of attempts whose lengths fit a
word, Attempts::take returns, succeeds just where AttemptsOk holds, and leaves a batch that stands for the game's with
these attempts used. -/
def ReadyAs (ops : ReadyOps B W) (rb : B) (pool : ReadyBatch) : Prop :=
  ∃ Inv : B → ReadyBatch → Prop, Inv rb pool ∧ ∀ b pl, Inv b pl → ∀ attempts msg, msg.length ≤ Aeneas.Std.Usize.max →
    attempts.length ≤ Aeneas.Std.Usize.max → (ops.take b true attempts msg).isSome ∧
    ((∃ w b', ops.take b true attempts msg = some (.ok (w, b'))) ↔ ∃ ts, AttemptsOk pl attempts ts) ∧
    ∀ w b' ts, ops.take b true attempts msg = some (.ok (w, b')) → AttemptsOk pl attempts ts →
      Inv b' { pl with image := fun x => if x ∈ ts then none else pl.image x }
def ViewOf {γ : Type} (pq : QParts B W) (X : Tables) (r : RunOf G)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop) (view : γ → Ending) : Prop :=
  ∀ o L b, R (.Ok o) L b → match o with
    | .key rep => view b.1 = .report rep
    | .reshared l => view b.1 = .reshared l
    | .online l => view b.1 = .online l
    | .batch rb => ∃ pool keep, view b.1 = .ready pool keep ∧ ReadyAs (pq.ops X) rb pool ∧ (pq.ops X).sid rb = b.2.l.sid ∧
        List.ofFn ((pq.ops X).keyShare rb) = r.parts.getD 5 [] ∧ ∃ dL, pq.readyIs X rb b.2 keep dL pool
    | .helped l => view b.1 = .reshared l
def JoinedAny {β : Type} (K : Kem) (view : β → Ending) (d : Duty G) (s : OnState G) (c : ℕ) (p : Paused G β) : Prop :=
  (¬ Linking.Helper p.H.l.task p.H.l.party ∧ Joined K view d s c p) ∨
    (Linking.Helper p.H.l.task p.H.l.party ∧ ∃ rest, MirrorEH K s c p rest ∧ RestQuiet rest ∧ ∀ m (H : Here G), ∃ v H',
      ((rest (.last m)).run H).run = pure (.ok (v, H')) ∧ (some (view v).shown).getD [] = m)
theorem JoinedAny.of_joined {β : Type} {K : Kem} {view : β → Ending} {d : Duty G} {s : OnState G} {c : ℕ} {p : Paused G β}
    (hh : ¬ Linking.Helper p.H.l.task p.H.l.party) (h : Joined K view d s c p) : JoinedAny K view d s c p := .inl ⟨hh, h⟩
def ChainTied (pq : QParts B W) (K : Kem) (X : Tables) (rs : List (ℕ × Bytes × Bytes)) (os : OnState G) (r : RunOf G)
    (ch : Chain (DutyQ B W)) :
    Prop :=
  ∃ (γ : Type) (P : Prg (γ × Here G)) (p : Paused G γ)
    (R : Aeneas.Std.core.result.Result (DoneQ B) EndQ → Line → γ × Here G → Prop)
    (view : γ → Ending) (d : Duty G) (t : MoulinMajority.Task G),
    (∀ t L b, R t L b → ∃ o, t = .Ok o) ∧
    (∀ past h, ShortPast (Line.start past (some h)) → Meets X id endKindQ (pq.run X ch.duty (Line.start past (some h))) P (Line.start past (some h)) R) ∧
    ChainAt X P ch p ∧
    JoinedAny K view d os r.c p ∧
    (Linking.Helper p.H.l.task p.H.l.party → r.kind = 2 ∧ r.slots ≠ 0 ∧ r.passed = false ∧ r.round + 1 ≤ packedPassAt) ∧
    (∀ z ∈ pointsAsked X P.run (Line.start ch.tape none), Risky z → ¬ Bad X z) ∧
    NoSpent P.run ∧ ShortWords P.run ∧ RoundPlanAll X view d t r p.prog ∧ r.At t p.H ∧
    (r.kind = 1 ∨ r.kind = 4 → r.round ≤ storesAt r.kind → StoresIn X r.storedUnder (storesAt r.kind - r.round) p.prog) ∧
    r.ListedAll rs t ∧ ShortPast (Line.start ch.tape none) ∧ ViewOf pq X r R view ∧ r.Writes rs d t
def RunsTied (pq : QParts B W) (K : Kem) (X : Tables) (rs : List (ℕ × Bytes × Bytes)) (os : OnState G) (p : Proc G) (q : PartyQ (DutyQ B W) B ApprovalsQ) :
    Prop :=
  ∀ c o f ch, q.waiting c = some (o, f, ch) → ∃ r ∈ p.runs, r.1 = c ∧ r.2.owner = o ∧ r.2.wire = f ∧ ChainTied pq K X rs os r.2 ch
def TraceOf (τ : Trace G) (r : RunOf G) : Prop :=
  τ.live = true ∧ τ.party = r.party ∧ (r.kind = 5 → τ.joins = false) ∧
    (r.kind ≠ 5 → τ.parts = r.parts ∧ τ.n + 1 = r.wire ∧ τ.digest = r.transcript ∧ τ.makes = decide (r.kind = 1) ∧
      (τ.joins = true ↔ r.kind = 1 ∨ r.kind = 4)) ∧
    (r.kind = 1 ∨ r.kind = 4 → τ.new = r.storedUnder ∧ τ.r.rho = r.rho ∧ τ.r.t = r.t ∧ τ.r.name = r.origin) ∧ (r.kind = 2 → τ.r.name = r.parts.getD 5 [])
structure ProcTied (pq : QParts B W) (K : Kem) (X : Tables) (s : St G) (d : Hosts G) (os : OnState G) (h : Party G) (p : Proc G)
    (q : SignerQ B W) : Prop where
  mem : PartyTie X s h p q.party
  grants : ∃ n ≤ p.calls, GrantsAre X h d.grants n q.party.approvals
  runs : RunsTied pq K X s.committees os p q.party
  number : q.number = p.number
  started : q.party.started = p.started
  closed : ∀ e ∈ p.runs, q.party.waiting e.1 = none → (∀ l, os.1.1.links[e.2.c]? = some l → l.isOpen = false) ∧
    (∀ c o f ch, q.party.waiting c = some (o, f, ch) → c ≠ e.2.owner ∧ o ≠ e.2.owner) ∧ q.party.ready e.2.owner = none
  cleared : q.party.host.sound = false → (∀ c, q.party.waiting c = none) ∧ ∀ b, q.party.ready b = none
  nodup : (p.runs.map Prod.fst).Nodup
  fresh : ∀ e ∈ p.runs, e.1 ≤ p.started
  qcalls : q.calls = p.calls
  traced : ∀ e ∈ p.runs, (q.party.waiting e.1).isSome → ∃ τ ∈ d.traces[e.2.c]?, TraceOf τ e.2
  keyed : (d.grants.filter fun g => g.host = h ∧ g.r.name = []).length = p.keygens ∧
    ∀ g ∈ d.grants, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X p.committee ∧ g.apart ∧ g.r = ⟨[], [], 0, 0, []⟩
  seeded : q.party.host.seed = os.2.2.1 h ∧ q.party.host.hedge = p.hedge
  startedLe : p.started ≤ s.links
  owners : ∀ e ∈ p.runs, e.2.owner ≤ p.started
  rounds : ∀ e ∈ p.runs, e.2.round ≤ p.calls
  joinRep : ∀ nm y e, nm.length = 64 → p.joining.lookup (nm, y) = some e → ∀ g ∈ d.grants, g.host = h → g.joins = true → g.r.name = nm →
    g.new = y → g.r.committee = e.2.2.committee ∧ g.r.name = e.2.2.name ∧ g.r.rho = e.2.2.rho ∧ g.r.t = e.2.2.t
theorem keyed_weak {X : Tables} {h : Party G} {gs : List (Grant G)} {kg : ℕ} {ro : Bytes}
    (hk : (gs.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart ∧ g.r = ⟨[], [], 0, 0, []⟩) :
    (gs.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart :=
  ⟨hk.1, fun g hg a b => let o := hk.2 g hg a b; ⟨o.1, o.2.1, o.2.2.1⟩⟩
theorem keyed_strong {X : Tables} {h : Party G} {gs : List (Grant G)} {kg : ℕ} {ro : Bytes}
    (hk : (gs.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart)
    (hr : ∀ g ∈ gs, g.host = h → g.r.name = [] → g.r = ⟨[], [], 0, 0, []⟩) :
    (gs.filter fun g => g.host = h ∧ g.r.name = []).length = kg ∧
      ∀ g ∈ gs, g.host = h → g.r.name = [] → g.joins = true ∧ g.new = hashOf X ro ∧ g.apart ∧ g.r = ⟨[], [], 0, 0, []⟩ :=
  ⟨hk.1, fun g hg a b => let o := hk.2 g hg a b; ⟨o.1, o.2.1, o.2.2, hr g hg a b⟩⟩

def diskKeyShare (X : Tables) (ek : Bytes) (disk : Dig → Option Bytes) (y nm : Bytes) : Option (Saved × Bytes) :=
  match disk (digOf y) with
  | none => none
  | some b => match savedIn X nm b with
    | none => none
    | some r => match partyOf r.committee ek with
      | some s => if s = r.party then some (r, b) else none
      | none => some (r, b)
theorem keyShareOf_disk {X : Tables} {D B' J : Type} (q : PartyQ D B' J) (y nm : Bytes) :
    q.keyShareOf X y nm = diskKeyShare X (q.host.ek X) q.host.files y nm := rfl
structure DiskTied (k : Kit G) (X : Tables) (s : St G) (d : Hosts G) (h : Party G) (disk : Dig → Option Bytes) : Prop where
  toStored : ∀ a b, disk a = some b → ∃ e ∈ s.stored, e.host = h ∧ k.host e.party = h ∧ e.committee = List.ofFn a ∧ ∃ r,
    savedIn X e.called b = some r ∧ hashOf X r.committee = e.committee ∧ r.rho = e.rho ∧ r.t = e.t ∧ (e.party, r.report X) ∈ d.disk
  ofStored : ∀ e ∈ s.stored, e.host = h → ∃ a b, List.ofFn a = e.committee ∧ disk a = some b
  ofDuty : ∀ y ∈ d.disk, k.host y.1 = h → ∃ e ∈ s.stored, e.party = y.1 ∧ e.committee = y.2.committee ∧ e.host = h
  keyShares : ∀ y nm, y.length = 64 → nm.length = 64 → ((diskKeyShare X (s.pk h) disk y nm).map Prod.fst).map
    (fun r => (r.party, r.rho, r.t)) = (s.stored.find? fun e => e.committee = y ∧ e.called = nm ∧ e.host = h).map
      fun e => (G.point e.party, e.rho, e.t)
  committees : ∀ y nm r b, y.length = 64 → diskKeyShare X (s.pk h) disk y nm = some (r, b) → ∃ ρ, s.committeeBy y = some (ρ, r.committee)

def Beside.state {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → Approvals.D G (Bool × Win)}
    {last : LayerOutput G β → State G → Box.X Bool} (t : Beside k N fin out last) : State G := t.below.1.2.2.2
def ReportKey (k : Kit G) (X : Tables) {P : Program G} (st : State G) (w : World P X) (rep : Report) (key : KeyInfo) : Prop :=
  key.rho = rep.rho ∧ key.t = rep.t ∧ (∃ xr ∈ w.committees, xr.1 = key.committee ∧ hashOf X xr.2 = rep.committee) ∧
    ∀ y ∈ st.stored, y.2.1 = key → y.1 ∉ G.corrupt → ∃ a r, w.HoldsShare k (k.host y.1) a r ∧ r.report X = rep ∧ r.party = G.point y.1 ∧
      r.share = y.2.2
abbrev ReadyRuns {P : Program G} {X : Tables} (s : St G) (w : World P X) : Prop :=
  ∀ h p, s.procs h = some p → ∀ b rd, p.ready.lookup b = some rd →
    ∃ d, (h, (w.started h).1, (p.number, b), d) ∈ w.ledger.runs ∧ decodeParts d = some rd.parts ∧
      (∀ d', (h, (w.started h).1, (p.number, b), d') ∈ w.ledger.runs → d' = d) ∧ rd.named = rd.parts.getD 5 [] ∧
      ∃ x ∈ s.committees, x.1 = G.committee rd.party ∧ x.2.2 = rd.parts.getD 3 []
structure LedgerTied (k : Kit G) (X : Tables) {P : Program G} (s : St G) (d : Hosts G) (st : State G) (w : World P X) :
    Prop where
  opened : ∀ j m, (j, m) ∈ d.opened → ∃ y ∈ w.committees, y.1 = G.committee j ∧ (k.host j, hashOf X y.2, m) ∈ w.ledger.opened
  spent : ∀ j gr, (j, gr) ∈ d.spent →
    (k.host j, (⟨gr.joins, gr.r.name, gr.r.committee, gr.new, gr.r.rho, gr.r.t⟩ : Grant')) ∈ w.ledger.spent
  vouched : ∀ j rep, (j, rep) ∈ d.vouched → (k.host j, rep) ∈ w.ledger.vouched
  recs : s.stored.length = st.stored.length ∧ ∀ (i : ℕ) (e : KeptShare G), s.stored[i]? = some e →
    ∃ y : Party G × KeyInfo × Vals, st.stored[i]? = some y ∧ y.1 = e.party ∧ y.2.1.rho = e.rho ∧ y.2.1.t = e.t
  shares : ∀ h a r, w.HoldsShare k h a r → ∃ y : Party G × KeyInfo × Vals, st.stored[s.placeOf h a]? = some y ∧ y.2.2 = r.share ∧ y.2.1.rho = r.rho ∧ y.2.1.t = r.t
  phases : ∀ y ∈ st.sessions, ∃ x ∈ w.ledger.sessions, ∃ dd, (x.1, x.2.1, x.2.2.1, dd) ∈ w.ledger.runs ∧ x.2.2.2 = y.2.2.1 ∧
    (∀ j, w.SignsIn dd j ↔ j ∈ y.2.1.task.parties) ∧ ∃ a' rec, w.HoldsShare k x.1 a' rec ∧
      (∃ q ∈ decodeParts dd, List.ofFn a' = q.getD 3 [] ∧ rec.called = q.getD 5 []) ∧
      ∃ z : Party G × KeyInfo × Vals, st.stored[s.placeOf x.1 a']? = some z ∧ z.2.1.keyNo = y.1
  committeesOnce : ∀ x ∈ w.committees, ∀ x' ∈ w.committees, (x.1 = x'.1 ∨ x.2 = x'.2) → x = x'
  filed : ∀ h a b, w.disk h a = some b → ∃ p y, w.ledger.wrote h a = some (p, some y)
  made : ∀ h a r, w.HoldsShare k h a r → r.origin = [] → ∀ x ∈ w.committees, x.2 = r.committee → ∃ e ∈ st.runs, e.transcript.task = .keygen x.1
  reshared : ∀ h a r p y dd, w.HoldsShare k h a r → r.origin ≠ [] → w.ledger.wrote h a = some (p, some y) →
    (h, p, y, dd) ∈ w.ledger.runs → ∃ e ∈ st.runs, ∃ S key ρ, e.transcript.task = .reshare S key ρ ∧ (∀ j, j ∈ S ↔ w.SignsIn dd j) ∧
      key.rho = r.rho ∧ key.t = r.t ∧ (∃ x ∈ w.committees, x.1 = key.committee ∧ ∃ q ∈ decodeParts dd, hashOf X x.2 = q.getD 3 []) ∧
      ∃ x ∈ w.committees, x.1 = ρ ∧ x.2 = r.committee
  keyGrants : ∀ j (gr : Grant G), (j, gr) ∈ d.spent → gr.r.name = [] → gr.joins = true
  dutyRec : ∀ j rep, (j, rep) ∈ d.disk → ∃ a r, w.HoldsShare k (k.host j) a r ∧ r.report X = rep
  storedRep : ∀ e ∈ s.stored, ∃ rep, (e.party, rep) ∈ d.disk ∧ rep.committee = e.committee ∧ rep.name = e.called ∧ rep.rho = e.rho ∧
    rep.t = e.t ∧ (G.committee e.party, e.committee) ∈ d.committees
  diskNames : ∀ y ∈ d.disk, ∀ y' ∈ d.disk, y.2.committee = y'.2.committee → y.2.name = y'.2.name → y.2 = y'.2
  oneReport : ∀ h a r h' a' r', w.HoldsShare k h a r → w.HoldsShare k h' a' r' → r.called = r'.called → r.report X = r'.report X
  approved : ∀ h p, s.procs h = some p → ∀ nm m, (nm, m) ∈ p.approved → (h, (w.started h).1, nm, m) ∈ w.ledger.approved
  readyRuns : ReadyRuns s w
  disks : w.ledger.disks = w.disk
  grants : ∀ h, w.proc h ≠ none → (w.ledger.grants.filter fun x => x.1 = h ∧ x.2.1 = (w.started h).1).map (·.2.2) =
    (d.grants.filter (·.host = h)).map fun g => (⟨g.joins, g.r.name, g.r.committee, g.new, g.r.rho, g.r.t⟩ : Grant')

def ReadyTied (X : Tables) (pq : QParts B W) (d : Hosts G) (os : OnState G) (p : Proc G) (q : SignerQ B W) : Prop :=
  (∀ b rb, q.party.ready b = some rb → ∃ rd, p.ready.lookup b = some rd ∧ rd.sid = (pq.ops X).sid rb ∧
    rd.named = List.ofFn ((pq.ops X).keyShare rb) ∧ (∃ H keep pool, EndedL os rd.c H keep (some pool) ∧ H.l.party = rd.party ∧
      H.l.sid = rd.sid ∧ ReadyAs (pq.ops X) rb pool ∧ (∃ S key K, H.l.task = .batch S key K) ∧
      (∀ S key K, H.l.task = .batch S key K → key = pool.key) ∧ H.l.party ∈ H.l.task.parties ∧
      (∀ τ, 32 ≤ τ → pool.image τ = none) ∧ ∃ dL : Duty G, pq.readyIs X rb H keep dL pool) ∧
    ∃ τ ∈ d.traces[rd.c]?, τ.live = true ∧ τ.joins = false ∧ τ.party = rd.party ∧ τ.r.name = rd.named) ∧
  ∀ b rd, p.dead = false → p.ready.lookup b = some rd → (q.party.ready b).isSome

structure StoredTied (X : Tables) (s : St G) : Prop where
  keys : ∀ e ∈ s.stored, e.key = X.keyHash e.rho e.t
  once : ∀ e ∈ s.stored, ∀ e' ∈ s.stored, e.host = e'.host → e.committee = e'.committee → e = e'
  honest : ∀ e ∈ s.stored, e.party ∉ G.corrupt

structure ApprovedTied (X : Tables) (hist : List Point) (d : Hosts G) (h : Party G) (p : Proc G) (q : SignerQ B W) : Prop where
  names : ∀ x ∈ p.approved, x.1.length = 64
  pairs : ∀ x ∈ p.approved, (q.messages (X.hashOf "approval" [x.1, x.2])).isSome
  held : ∀ a v, q.messages a = some v → ∃ m, (List.ofFn v.1, m) ∈ p.approved ∧ a = X.hashOf "approval" [List.ofFn v.1, m] ∧
    (v.2 = none ∧ m.take 1 ≠ [255] ∨ v.2 = some m ∧ m.take 1 = [255])
  party : ∀ a, q.party.messages a = (q.messages a).isSome
  duty : ∀ nm m, (nm, m) ∈ p.approved ↔ (h, nm, m) ∈ d.approved
  seen : ∀ x ∈ p.approved, (Sum.inr (Fun.hash (encode [label "approval", x.1, x.2])) : Point) ∈ hist
  inj : ∀ x ∈ p.approved, ∀ x' ∈ p.approved, X.hashOf "approval" [x.1, x.2] = X.hashOf "approval" [x'.1, x'.2] → x = x'
  phases : ∀ r a, q.party.phases r = some a → (q.party.waiting r).isSome →
    ∃ e ∈ p.runs, e.1 = r ∧ e.2.kind = 5 ∧ a = X.hashOf "approval" [e.2.named, e.2.msg]
  lens : ∀ x ∈ p.approved, x.2.length < 2 ^ 100
  size : p.approved.length ≤ p.calls
  phasesHeld : ∀ r a, q.party.phases r = some a → (q.party.waiting r).isSome →
    ∀ e ∈ p.runs, e.1 = r → e.2.kind = 5 → (e.2.named, e.2.msg) ∈ p.approved

  runsOnline : ∀ e ∈ p.runs, e.2.kind = 5 → (q.party.waiting e.1).isSome → (q.party.phases e.1).isSome
structure WireTied (s : St G) (d : Hosts G) (ws : Wires G) : Prop where
  committees : ws.committees = s.committees
  links : ws.links.length = s.links
  traces : d.traces.length = s.links
  recs : ∀ e ∈ s.stored, ∃ y ∈ ws.stored, y.1 = e.party ∧ y.2.1 = e.called ∧ y.2.2.1.rho = e.rho ∧ y.2.2.1.t = e.t ∧
    ∃ x ∈ s.committees, x.2.2 = e.committee ∧ y.2.2.1.committee = x.1
  recsOf : ∀ y ∈ ws.stored, ∃ e ∈ s.stored, y.1 = e.party ∧ y.2.1 = e.called ∧ y.2.2.1.rho = e.rho ∧ y.2.2.1.t = e.t ∧
    ∃ x ∈ s.committees, x.2.2 = e.committee ∧ y.2.2.1.committee = x.1

structure GrantFacts (k : Kit G) (rosters : List (ℕ × Bytes × Bytes)) (grants : List (Grant G))
    (disk : List (Party G × Report)) : Prop where
  apart : ∀ g ∈ grants, g.r.name ≠ [] → ∀ x ∈ rosters, ∀ y ∈ rosters, x.2.2 = g.r.committee → y.2.2 = g.new →
    (g.apart ↔ labelOf x.2.1 ≠ labelOf y.2.1)
  own : ∀ g ∈ grants, g.joins = false → g.r.name ≠ [] → ∃ y ∈ disk, k.host y.1 = g.host ∧ y.2 = g.r
  names : ∀ y ∈ disk, ∀ y' ∈ disk, k.host y.1 = k.host y'.1 → y.2.name = y'.2.name → y.2 = y'.2
theorem GrantFacts.mono {k : Kit G} {rosters : List (ℕ × Bytes × Bytes)} {gs gs' : List (Grant G)}
    {disk : List (Party G × Report)} (hf : GrantFacts k rosters gs disk) (hsub : ∀ g ∈ gs', g.r.name ≠ [] → g ∈ gs) :
    GrantFacts k rosters gs' disk :=
  ⟨fun g hg hn => hf.apart g (hsub g hg hn) hn, fun g hg hj hn => hf.own g (hsub g hg hn) hj hn, hf.names⟩

def ReportsKeyed (k : Kit G) (X : Tables) {P : Program G} (st : State G) (w : World P X) : Prop :=
  ∃ κ : Report → Option (Party G × KeyInfo),
    (∀ rep, w.Reported rep → ∃ x, κ rep = some x ∧ x ∈ st.reports ∧ ReportKey k X st w rep x.2) ∧
    ∀ rep rep' x x', w.Reported rep → w.Reported rep' → Linked rep rep' → κ rep = some x → κ rep' = some x' → x.2.keyNo = x'.2.keyNo

def RunsIn (os : OnState G) : Prop :=
  ∀ (c : ℕ) (l : Link G), os.1.1.links[c]? = some l → 1 ≤ l.n → ∀ j ∈ l.task.partners l.party, l.runs j < os.2.1.names.length

structure BelowTied (k : Kit G) (s : St G) (os : OnState G) (st : State G) (wpk : Party G → Bytes) : Prop where
  runs : os.1.2.2.1.runs.length ≤ s.links
  leads : ∀ c, (os.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
    if c = 0 then s.keysLed else if c = 2 then s.resharingsLed else s.links
  recs : ∀ y ∈ os.1.1.stored, ∃ z ∈ st.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1
  ring : os.2.2.2.length ≤ 256 * s.keygen ∧ 256 * s.keygen ≤ k.m
  pk : os.2.1.pk = wpk

theorem EndedL.parts {os : OnState G} {c : ℕ} {H : Here G} {keep : OutputShares} {pool : ReadyBatch} (h : EndedL os c H keep (some pool)) :
    ∃ l e a, os.1.1.links[c]? = some l ∧ l.runBelow = .inr e ∧ os.1.2.2.2.runs[e]? = some a ∧ a.result = some (some pool) ∧
      a.transcript.task = H.l.task ∧ l.n = H.l.n := by
  obtain ⟨l, e, a, hl, hS, -, hat, ha, -, -, ht, hk, -⟩ := h
  exact ⟨l, e, a, hl, hat, ha, by simpa using hk, ht, hS.n⟩

def onlineRunOf (rd : ReadyOf G) : RunOf G :=
  { c := 0, party := rd.party, kind := 5, owner := 0, parts := rd.parts, slots := rd.slots, w := rd.w, passed := rd.passed }

structure Tied (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (X : Tables) (pq : QParts B W) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) X) (t : Beside k N fin out last) : Prop where
  pk : t.st.pk = w.pk ∧ t.held.pk = w.pk ∧ ∀ h, (k.K.gen (w.seeds h)).1 = w.pk h
  committees : CommitteesTied X hist w.committees t.st t.held
  procs : ∀ h, (w.proc h = none ↔ t.st.procs h = none) ∧
    ∀ q p, w.proc h = some q → t.st.procs h = some p → ProcTied pq k.K X t.st t.held t.below h p q ∧ w.calls h = p.calls ∧
      q.keyGens ≤ n ∧ q.party.keyGens ≤ n ∧ q.party.host.files = w.disk h
  ready : ∀ h q p, w.proc h = some q → t.st.procs h = some p → ReadyTied X pq t.held t.below p q
  disks : ∀ h, DiskTied k X t.st t.held h (w.disk h)
  made : t.st.made = w.made
  broke : w.broke = false
  count : t.held.traces.length ≤ 2 * n ∧ t.st.links ≤ 2 * n ∧ t.state.attemptsSpent ≤ 32 * n
  ledger : LedgerTied k X t.st t.held t.state w
  stored : StoredTied X t.st
  wire : WireTied t.st t.held t.wires
  titles : ∀ g ∈ t.held.grants, g.r.name ≠ [] → ∀ x ∈ t.st.committees, ∀ y ∈ t.st.committees, x.2.2 = g.r.committee → y.2.2 = g.new →
    titleOf x.2.1 = titleOf y.2.1
  grantFacts : GrantFacts k t.st.committees t.held.grants t.held.disk
  recPairs : ∀ y ∈ t.wires.stored, ∀ e ∈ t.st.stored, y.1 = e.party → y.2.1 = e.called → ∀ a b (rc : Saved),
    w.disk e.host a = some b → List.ofFn a = e.committee → savedIn X e.called b = some rc → ∀ i ∈ G.members y.2.2.1.committee, i ≠ y.1 →
      t.below.2.1.pairs.getD (y.2.2.2 i) [] = rc.pair (G.point i) ∧ y.2.2.2 i < t.below.2.1.pairs.length
  recShare : ∀ y ∈ t.wires.stored, ∀ z ∈ t.state.stored, z.1 = y.1 → z.2.1 = y.2.2.1 → ∀ e ∈ t.st.stored, y.1 = e.party →
    y.2.1 = e.called → ∀ a b (rc : Saved), w.disk e.host a = some b → List.ofFn a = e.committee → savedIn X e.called b = some rc →
      z.2.2 = rc.share
  keysSeen : ∀ e ∈ t.st.stored,
    (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn e.rho, packT e.t, X.imageOf e.rho e.t]))) : Point) ∈ hist
  joinSeen : ∀ h q, w.proc h = some q → ∀ a e, q.party.approvals.new a = some e →
    ∃ (rho : Shared.Gauss.Key) (T : Vec 6 Fq), e.1.key = List.ofFn rho ++ packT T ∧
      (Sum.inr (Fun.hash (encode (label "key" :: [List.ofFn rho, packT T, X.imageOf rho T]))) : Point) ∈ hist
  committeeKeys : ∀ x ∈ t.st.committees, ∀ j ∈ G.members x.1, (j ∈ G.corrupt → ∀ i, hostAt x.2.1 (G.point j - 1) ≠ t.st.pk (k.host i)) ∧
    (j ∉ G.corrupt → hostAt x.2.1 (G.point j - 1) = t.st.pk (k.host j))
  noClash : ¬ Clash k w.seeds
  caps : t.st.keygen = (w.log.filter fun e => decide e.Keygen).length ∧
    t.st.keysLed = (w.log.filter fun e => decide (w.LedRun k [1] e)).length ∧
    t.st.resharingsLed = (w.log.filter fun e => decide (w.LedRun k [3] e)).length
  fit : ∀ h, Fit (w.disk h)
  reports : ReportsNamed k t.below t.held w
  named : ∀ h q p, w.proc h = some q → t.st.procs h = some p → ∀ e ∈ p.runs, (q.party.waiting e.1).isSome →
    RunNamed t.below t.held e.2
  numbered : (∀ e ∈ w.log, e.proc < w.made) ∧ ∀ h, w.proc h ≠ none → (w.started h).1 < w.made
  hosted : ∀ h p, t.st.procs h = some p → (∀ e ∈ p.runs, k.host e.2.party = h) ∧
    ∀ b rd, p.ready.lookup b = some rd → k.host rd.party = h
  honestParties : ∀ h p, t.st.procs h = some p → (∀ e ∈ p.runs, e.2.party ∉ G.corrupt) ∧
    ∀ b rd, p.ready.lookup b = some rd → rd.party ∉ G.corrupt
  wired : t.wires.pk = w.pk ∧ t.wires.barred = []
  startsHeld : ∀ e ∈ w.log, ∀ d, e.call = .start d → ∃ p ∈ decodeParts d, w.Holds (p.getD 3 [])
  takes : ∀ h q, w.proc h = some q → q.Takes X
  grantBytes : GrantBytes X hist t.st.committees t.held.grants
  approvalBytes : ∀ h q, w.proc h = some q → ApprovalBytes X hist q.party.approvals
  started : ∀ h q, w.proc h = some q → (w.started h).2 = q.party.committee
  approvals : ∀ h q p, w.proc h = some q → t.st.procs h = some p → ApprovedTied X hist t.held h p q
  good : ∀ z ∈ hist, ¬ Bad X z
  below : BelowTied k t.st t.below t.state w.pk
  coreBare : CoreBare t.below
  apart : Apart t.below
  linksOnce : (∀ h p, t.st.procs h = some p → (∀ e ∈ p.runs, e.2.c < t.st.links) ∧ ∀ b rd, p.ready.lookup b = some rd → rd.c < t.st.links) ∧
    (∀ h p h' p', t.st.procs h = some p → t.st.procs h' = some p' → ∀ e ∈ p.runs, ∀ e' ∈ p'.runs, e.2.c = e'.2.c → h = h' ∧ e = e') ∧
    (∀ h p h' p', t.st.procs h = some p → t.st.procs h' = some p' → ∀ e ∈ p.runs, ∀ b rd, p'.ready.lookup b = some rd → e.2.c ≠ rd.c)
  readyOnce : ∀ h p h' p' b rd b' rd', t.st.procs h = some p → t.st.procs h' = some p' → p.ready.lookup b = some rd →
    p'.ready.lookup b' = some rd' → rd'.c = rd.c → h' = h ∧ b' = b
  readyPhases : ∀ h p b rd, t.st.procs h = some p → p.ready.lookup b = some rd → ∀ l e a pool,
    t.below.1.1.links[rd.c]? = some l → l.runBelow = .inr e → t.below.1.2.2.2.runs[e]? = some a → a.result = some (some pool) →
    (∃ d0, (h, (w.started h).1, (p.number, b), d0) ∈ w.ledger.runs ∧ (∀ j, w.SignsIn d0 j ↔ j ∈ a.transcript.task.parties) ∧
      ∃ a' rec, w.HoldsShare k h a' rec ∧ List.ofFn a' = rd.parts.getD 3 [] ∧ rec.called = rd.parts.getD 5 [] ∧
        ∃ z : Party G × KeyInfo × Vals, t.state.stored[t.st.placeOf h a']? = some z ∧ z.2.1.keyNo = pool.key.keyNo) ∧
    3 ≤ l.n ∧ (onlineRunOf rd).ListedAll t.st.committees a.transcript.task
  runsIn : RunsIn t.below
  ringSeeds : t.below.2.2.1 = w.seeds
  bounded : ∀ h q, w.proc h = some q → q.party.Bounded
  wroteFresh : ∀ h q a P y, w.proc h = some q → w.ledger.wrote h a = some (P, some y) → P = (w.started h).1 →
    y.2 ≤ q.party.started
  homes : ∀ h p, t.st.procs h = some p → ∀ e ∈ p.runs, (e.2.kind = 1 ∨ e.2.kind = 4) → e.2.storedUnder.length = 64
end Refine.MoulinMajorityFull
