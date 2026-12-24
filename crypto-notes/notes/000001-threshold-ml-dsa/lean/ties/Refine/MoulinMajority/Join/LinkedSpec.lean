import Refine.MoulinMajority.Join.HelperBase
import Refine.MoulinMajority.Join.SettleEarlySeamLate
import Refine.MoulinMajority.Join.Step
import MoulinMajority.Proof.LinkShape
open MoulinMajority
/-! # What a link of the game holds of a session that waits -/
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type}

/-- What a session shows at its end. -/
def shown : Last δ → Option Bytes | .last m => some m | .done _ => none
/-- The committee under which a session stores its share. -/
def newHome : MoulinMajority.Task G → Option ℕ | .keygen ρ | .reshare _ _ ρ => some ρ | .batch .. => none
/-- Resharing keeps the number of the key. -/
def KeepsOf (t : MoulinMajority.Task G) (key : KeyInfo) : Prop := ∀ S key₀ ρ, t = .reshare S key₀ ρ → key.keyNo = key₀.keyNo ∧ key.rho = key₀.rho ∧ key.t = key₀.t
/-- The numbers of a record that party i stores in the session with number no among those that passed their commit point. -/
def Stamp (ps : List (SessionId G × (Party G → OutputShares))) (t : MoulinMajority.Task G) (i : Party G) (no : ℕ) (key : KeyInfo) : Prop :=
  key.runNo = no ∧ no < ps.length ∧ (∀ ρ, t = .keygen ρ → key.keyNo = (ps.take no).countP (·.1.1 matches .keygen _)) ∧
    ∀ S key₀ ρ, t = .reshare S key₀ ρ → i ∈ G.members ρ
def Reports (key : KeyInfo) (k : Broadcast G → (Party G → Vals) → PostCommit G γ) : Prop := ∀ r l, ∃ k', k r l = .ask (.report key) k'
/-- Each store names a key of the new committee that meets P, a round and the report follow it, and the steps start no
online phase. Their value meets E. -/
def Tidy (t : MoulinMajority.Task G) (P : KeyInfo → Prop) (E : γ → Prop) : PostCommit G γ → Prop
  | .ask x k => (∀ key sh, x = .store key sh → newHome t = some key.committee ∧ ∀ y, ∃ m k', k y = .send m k' ∧ Reports key k' ∧
      (KeepsOf t key ∧ P key) ∧ ∀ o, cut (2944, 1280) (sh o) = sh o) ∧
      (∀ y, Tidy t P E (k y)) ∧ ∀ key A m, x ≠ .spend key A m
  | .send _ k => ∀ r l, Tidy t P E (k r l)
  | .done b => E b
  | .fail => True
/-- Only a batch ends with attempts. -/
def Poolless (t : MoulinMajority.Task G) (b : Option ReadyBatch) : Prop := newHome t ≠ none → b = none
def Tidied (ps : List (SessionId G × (Party G → OutputShares))) (z : State G) : Prop :=
  ∀ a ∈ z.runs, ∀ k ∈ a.wait, ∀ r l, Tidy a.transcript.task (Stamp ps a.transcript.task a.party a.own.1) (Poolless a.transcript.task) (k r l)
/-- The game's steps have drawn no table of streams and added nothing to outputs, and the steps that wait are tidy. -/
def CoreBare (s : OnState G) : Prop := (s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) ∧
  Tidied s.1.2.2.1.committed s.1.2.2.2
def Next.line {α : Type} : Next α → Line | .done _ l | .wait _ _ l => l
/-- The end of the steps past the commit point: a last message shows as it is, a value comes only at the end of the steps,
and a ready batch holds the points keep and the attempts that the game keeps. -/
def EndsBy (ready : δ → Option (OutputShares × ReadyBatch)) (t : MoulinMajority.Task G) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G (Last δ)) : Prop :=
  EndsL shown fin rest ∧ (∀ e H v H', ((rest e).run H).run = pure (.ok (.done v, H')) →
    H' = H ∧ ∃ b, e = .done b ∧ ∀ kp y, ready v = some (kp, y) → kp = keep ∧ fin b = .done (some y)) ∧
    ∀ b y H, newHome t = none → fin b = .done (some y) → ∃ v, ((rest (.done b)).run H).run = pure (.ok (.done v, H)) ∧ ready v ≠ none
/-- The rest leaves the line as it was up to its first message, and gives a last message back as it is. -/
def RestQuiet (rest : Last (PrepResult G) → Run G (Last δ)) : Prop :=
  (∀ X e H l, (next X (Run.prog (rest e) H) l).line = l) ∧ ∀ m, rest (.last m) = pure (.last m)
/-- The rest of a session on the task t passes the commit point with this share. -/
def Seam (K : Kem) (ready : δ → Option (OutputShares × ReadyBatch)) (t : MoulinMajority.Task G) (share : Vals) (rest : Last (PrepResult G) → Run G (Last δ)) : Prop :=
  RestQuiet rest ∧ ∃ tail, EndsK K t share rest tail ∧ ∀ keep, EndsBy ready t keep PartySteps.done (tail keep)
/-- Link c stands as the session p that waits: before its commit point, past it, or at a party of a packed batch that holds
no output. -/
def Joined (K : Kem) (ready : δ → Option (OutputShares × ReadyBatch)) (s : OnState G) (c : ℕ) (p : Paused G (Last δ)) : Prop :=
  (∃ rest share, MirrorE K s c p rest ∧ s.1.2.2.2.share p.H.l.task p.H.l.party = some share ∧ Seam K ready p.H.l.task share rest) ∨
    (∃ (γ : Type) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G (Last δ)),
      MirrorL K s c p keep (serve keep) fin rest ∧ EndsBy ready p.H.l.task keep fin rest) ∨
    ∃ rest share, Linking.Helper p.H.l.task p.H.l.party ∧ MirrorEH K s c p rest ∧ Seam K ready p.H.l.task share rest
/-- The steps that link c points at past its commit point keep no batch. -/
def Unkept (c : ℕ) (s : OnState G) : Prop :=
  ∀ l n a, s.1.1.links[c]? = some l → l.runBelow = .inr n → s.1.2.2.2.runs[n]? = some a → a.result = none
/-- The steps that link c points at wait for the reply on which they report this key. -/
def Reporting (c : ℕ) (s : OnState G) (key : KeyInfo) : Prop :=
  ∃ l n a k, s.1.1.links[c]? = some l ∧ l.runBelow = .inr n ∧ s.1.2.2.2.runs[n]? = some a ∧ a.wait = some k ∧ Reports key k
/-- Where the session ends with a ready batch, link c stands as that batch. -/
def ReadyAt (ready : δ → Option (OutputShares × ReadyBatch)) (c : ℕ) (s : OnState G) (v : Last δ) (H : Here G) : Prop :=
  ∀ u keep y, v = .done u → ready u = some (keep, y) → EndedL s c H keep (some y)
/-- The move is a reply at a link past its commit point. -/
def LateReply (s : OnState G) : ByteMove G → Prop
  | .reply c .. => ∃ l e, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e
  | _ => False
/-- The pair keys that a party stores, by index. -/
def Here.stores (H : Here G) (p : ℕ) : Bytes :=
  if h : ∃ j ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point j = p then H.keys h.choose else List.replicate 64 0
/-- What a reply at link c adds to the game's records is what the session's step e stores. -/
def Filed (s s' : OnState G) (c : ℕ) (p : Paused G β) (e : Next (Except Halt (β × Here G))) : Prop :=
  match e.line.stored with
  | none => s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ s'.1.1.stored = s.1.1.stored
  | some x => ∃ key l n a, s.1.1.links[c]? = some l ∧ l.runBelow = .inr n ∧ s.1.2.2.2.runs[n]? = some a ∧
    s'.1.2.2.2.stored = (p.H.l.party, key, x.share) :: s.1.2.2.2.stored ∧
    s'.1.1.stored = (p.H.l.party, x.view, key, l.keys) :: s.1.1.stored ∧ key.rho = x.rho ∧ key.t = x.T ∧
    newHome p.H.l.task = some key.committee ∧ KeepsOf p.H.l.task key ∧ Stamp s.1.2.2.1.committed p.H.l.task p.H.l.party a.own.1 key ∧
    Reporting c s' key ∧ cut (2944, 1280) x.share = x.share ∧ x.keys = p.H.stores ∧ ∀ i ∈ p.H.l.task.partyList ++ p.H.l.task.receiverList, i ≠ p.H.l.party →
      s.2.1.pairs.getD (l.keys i) [] = p.H.keys i ∧ l.keys i < s.2.1.pairs.length
/-- What a reply at link c does to the game's records, batches and reports, beside the session's step e. -/
def Booked (ready : δ → Option (OutputShares × ReadyBatch)) (s s' : OnState G) (c : ℕ) (p : Paused G (Last δ))
    (e : Next (Except Halt (Last δ × Here G))) : Prop :=
  Filed s s' c p e ∧ (Unkept c s → Unkept c s' ∨ (∃ L, e = .done (.error .spent) L) ∨
    ∃ v H L, e = .done (.ok (.done v, H)) L ∧ ready v ≠ none) ∧
  ∀ key, Reporting c s key → (∃ v L, e = .done (.ok v) L) → (p.H.l.party, key) ∈ s'.1.2.2.2.reports
end Refine.Moulin
