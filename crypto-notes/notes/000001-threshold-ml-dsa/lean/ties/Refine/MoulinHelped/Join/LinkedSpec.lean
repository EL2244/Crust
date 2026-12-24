import Refine.MoulinHelped.Join.BriefSpec
import Refine.MoulinHelped.Join.HelperBase
import Refine.MoulinHelped.Join.LinkedBase
import Refine.MoulinHelped.Join.MsgLength
import Refine.MoulinHelped.Join.SettleEarlySeamLate
import Refine.MoulinHelped.Join.Step
open MoulinMajority MoulinHelped
/-! # What a link of the game holds of a session that waits -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ δ : Type}

/-- What a session shows at its end. -/
def shown (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) : Last δ → Option Bytes | .last m => some m | .done v => (ready v).map (·.2.2)
def Next.line {α : Type} : Next α → Line | .done _ l | .wait _ _ l => l
/-- The end of the steps past the commit point: a last message shows as it is, a value comes only at the end of the steps,
and a ready batch holds the points keep and the attempts that the game keeps. -/
def EndsBy (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (t : MoulinHelped.Task G) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G (Last δ)) : Prop :=
  (EndsL (shown ready) keep fin rest ∧ ∀ X, ShowsLast X (shown ready) rest) ∧ (∀ X e H v H', Yields X (rest e) H (.done v) H' →
    H' = H ∧ ∃ b, e = .done b ∧ ∀ kp y z, ready v = some (kp, y, z) → kp = readied X H keep (some y) ∧ fin b = .done (some y)) ∧
    ∀ X b y H, newHome t = none → fin b = .done (some y) → ∃ v, Yields X (rest (.done b)) H (.done v) H ∧ ready v ≠ none
/-- The rest leaves the line as it was up to its first message, and gives a last message back as it is. -/
def RestQuiet (rest : Last (PrepResult G) → Run G (Last δ)) : Prop :=
  (∀ X e H l, (next X (Run.prog (rest e) H) l).line = l) ∧ ∀ m, rest (.last m) = pure (.last m)
/-- The rest of a session on the task t passes the commit point with this share. -/
def Seam (K : Kem) (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (t : MoulinHelped.Task G) (share : Vals) (rest : Last (PrepResult G) → Run G (Last δ)) : Prop :=
  RestQuiet rest ∧ ∃ tail, EndsK K t share rest tail ∧ ∀ keep, EndsBy ready t keep PartySteps.done (tail keep)
/-- Link c stands as the session p that waits: before its commit point, past it, at a party of a packed batch that holds
no output, or in a short phase. -/
def Joined (K : Kem) (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (s : OnState G) (c : ℕ) (p : Paused G (Last δ)) : Prop :=
  (∃ rest share, MirrorE K s c p rest ∧ s.1.2.2.2.share p.H.l.task p.H.l.party = some share ∧ Seam K ready p.H.l.task share rest) ∨
    (∃ (γ : Type) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G (Last δ)),
      MirrorL K s c p keep (serve keep) fin rest ∧ EndsBy ready p.H.l.task keep fin rest) ∨
    (∃ rest share, Linking.Leaver p.H.l.task p.H.l.party ∧ MirrorEH K s c p rest ∧ Seam K ready p.H.l.task share rest) ∨
    ∃ (e : δ = Bool) (keep : OutputShares), ready = (fun _ => none) ∧ MirrorS K s c (e ▸ p) keep
/-- The steps that link c points at wait for the reply on which they report this key. -/
def Reporting (c : ℕ) (s : OnState G) (key : KeyInfo) : Prop :=
  ∃ l n a k, s.1.1.links[c]? = some l ∧ l.runBelow = .inr n ∧ s.1.2.2.2.runs[n]? = some a ∧ a.wait = some k ∧ Reports key k
/-- Where the session ends with a ready batch, link c stands as that batch. -/
def ReadyAt (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (c : ℕ) (s : OnState G) (v : Last δ) (H : Here G) : Prop :=
  ∀ u keep y z, v = .done u → ready u = some (keep, y, z) → EndedL s c H keep (some y)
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
    Reporting c s' key ∧ cut (5912, 2608) x.share = x.share ∧ x.keys = p.H.stores ∧ ∀ i ∈ p.H.l.task.partyList ++ p.H.l.task.receiverList, i ≠ p.H.l.party →
      s.2.1.pairs.getD (l.keys i) [] = p.H.keys i ∧ l.keys i < s.2.1.pairs.length
/-- What a reply at link c does to the game's records, batches and reports, beside the session's step e. -/
def Booked (ready : δ → Option (OutputShares × ReadyBatch × Bytes)) (s s' : OnState G) (c : ℕ) (p : Paused G (Last δ))
    (e : Next (Except Halt (Last δ × Here G))) : Prop :=
  Filed s s' c p e ∧ (Unkept c s → Unkept c s' ∨ (∃ L, e = .done (.error .spent) L) ∨
    ∃ v H L, e = .done (.ok (.done v, H)) L ∧ ready v ≠ none) ∧
  ∀ key, Reporting c s key → (∃ v L, e = .done (.ok v) L) → (p.H.l.party, key) ∈ s'.1.2.2.2.reports
end Refine.Helped
