import Refine.MoulinMajorityFull.Proof.JoinPlanSpec
import Refine.MoulinMajorityFull.Proof.JoinSettleEarlySeamLate
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type}

def outOf (view : β → Ending) (v : β) : Option Bytes := some (view v).shown
def newHome : MoulinMajority.Task G → Option ℕ | .keygen ρ | .reshare _ _ ρ => some ρ | .batch .. => none
def KeepsOf (t : MoulinMajority.Task G) (key : KeyInfo) : Prop := ∀ S key₀ ρ, t = .reshare S key₀ ρ → key.keyNo = key₀.keyNo
def Reports (key : KeyInfo) (k : Broadcast G → (Party G → Vals) → PostCommit G γ) : Prop := ∀ r l, ∃ k', k r l = .ask (.report key) k'
def Tidy (t : MoulinMajority.Task G) : PostCommit G γ → Prop
  | .ask x k => (∀ key sh, x = .store key sh → newHome t = some key.committee ∧ ∀ y, ∃ m k', k y = .send m k' ∧ Reports key k' ∧ KeepsOf t key ∧
      ∀ o, cut (2944, 1280) (sh o) = sh o) ∧
      (∀ y, Tidy t (k y)) ∧ ∀ key A m, x ≠ .spend key A m
  | .send _ k => ∀ r l, Tidy t (k r l)
  | _ => True
def CoreBare (s : OnState G) : Prop := (s.1.2.2.1.tables = [] ∧ ∀ x ∈ s.1.2.2.1.committed, x.2 = 0) ∧
  ∀ a ∈ s.1.2.2.2.runs, ∀ k ∈ a.wait, ∀ r l, Tidy a.transcript.task (k r l)
def Next.line {α : Type} : Next α → Option Line | .done _ l | .wait _ _ l | .stop l => some l | .spent => none
def EndsBy (view : β → Ending) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) : Prop :=
  EndsL (outOf view) fin rest ∧ ∀ e H v H' y kp, ((rest e).run H).run = pure (.ok (v, H')) → view v = .ready y kp →
    kp = keep ∧ H' = H ∧ ∃ b, e = .done b ∧ fin b = .done (some y)
def RestQuiet (rest : Last (PrepResult G) → Run G β) : Prop :=
  ∀ X e H l, l.past = [] → (∀ z ∈ pointsAsked X (Run.prog (rest e) H) l, ¬ Risky z) ∧ (next X (Run.prog (rest e) H) l).line = some l
def Seam (K : Kem) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (share : Vals) (rest : Last (PrepResult G) → Run G β) : Prop :=
  RestQuiet rest ∧ ∃ tail, EndsK K t share d rest tail ∧ ∀ keep, EndsBy view keep PartySteps.done (tail keep)
def Joined (K : Kem) (view : β → Ending) (d : Duty G) (s : OnState G) (c : ℕ) (p : Paused G β) : Prop :=
  (∃ rest share, MirrorE K s c p rest ∧ s.1.2.2.2.share p.H.l.task p.H.l.party = some share ∧ Seam K view d p.H.l.task share rest) ∨
    ∃ (γ : Type) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β),
      MirrorL K s c p keep (serve d keep) fin rest ∧ EndsBy view keep fin rest
def ReadyAt (view : β → Ending) (c : ℕ) (s : OnState G) (v : β) (H : Here G) : Prop :=
  ∀ y keep, view v = .ready y keep → EndedL s c H keep (some y)
def LateReply (s : OnState G) : ByteMove G → Prop
  | .reply c .. => ∃ l e, s.1.1.links[c]? = some l ∧ l.runBelow = .inr e
  | _ => False
def Filed (X : Tables) (d : Duty G) (s s' : OnState G) (c : ℕ) (p : Paused G β) (common : Bytes) (h : Host)
    (e : Next (Except Halt (β × Here G))) : Prop :=
  (s'.1.2.2.2.stored = s.1.2.2.2.stored ∧ s'.1.1.stored = s.1.1.stored ∧ ∀ L ∈ e.line, ∃ h' ∈ L.host, h'.files = h.files) ∨
  ∃ key share l, ∃ H : Here G, s.1.1.links[c]? = some l ∧ s'.1.2.2.2.stored = (p.H.l.party, key, share) :: s.1.2.2.2.stored ∧
    s'.1.1.stored = (p.H.l.party, H.l.digest, key, l.keys) :: s.1.1.stored ∧ newHome p.H.l.task = some key.committee ∧
    H.l.party = p.H.l.party ∧ H.keys = p.H.keys ∧ H.l.digest = List.ofFn (X.hashOf "view" [p.H.l.digest, common]) ∧
    let r := storedAt X d key share H
    if h.Refuses r.rh then ∃ L, e = .done (.error .disk) L
    else ∃ L ∈ e.line, L.host = some { h with files := Function.update h.files (Rust.fix 64 r.rh) (some r.keyShare) }
end Refine.MoulinMajorityFull
