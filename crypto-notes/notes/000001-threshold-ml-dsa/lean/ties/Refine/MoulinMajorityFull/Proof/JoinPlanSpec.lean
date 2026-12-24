import Refine.MoulinMajorityFull.Proof.JoinRefused
import Refine.MoulinMajorityFull.Proof.RelaySteps
/-! # What each reply to a run can lead to, beside the relay's view of the run -/
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type}

namespace RunOf
variable (r : RunOf G)
def Stores : Prop := (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind
def Reports : Prop := (r.kind = 1 ∨ r.kind = 4) ∧ r.round = storesAt r.kind + 1
def Wide : Prop := r.kind = 1 ∧ r.round = wideAt
def Tested : Prop := r.kind = 2 ∧ r.round = readyAt ∨ r.kind = 5 ∧ (r.round = 3 ∨ r.round = 5)
def Final : Prop := r.Reports ∨ r.kind = 2 ∧ r.round = readyAt ∨ (r.kind = 3 ∨ r.kind = 5) ∧ r.round = 5
def Fit (t : MoulinMajority.Task G) (common private' : Bytes) : Prop :=
  Fits' t r.party (r.round - 1) (if r.kind = 5 then r.attempts else 0) (if r.kind = 5 then r.live else 0) common private'
def heard (X : Tables) (common private' : Bytes) : RunOf G := if r.kind = 5 then r else
  let rid := if r.round = 1 then List.ofFn (X.hashOf "rid" (r.parts ++ pieces (.replicate (common.length / 64) 64) common)) else r.sid
  ({ r with sid := rid, transcript := List.ofFn (X.hashOf "view" [if r.round = 1 then rid else r.transcript, common]) } : RunOf G).keyed common private'
def kept (t : MoulinMajority.Task G) (m : Bytes) : RunOf G := if r.Stores then { r with round := r.round + 1, named := r.transcript } else
  if t.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt then { r with round := packedPassAt, passed := true } else
  { (if r.kind = 5 ∧ r.round = 3 then { r with live := liveOf t r.party m } else r) with round := r.round + 1 }
def Reads (s : St G) (t : MoulinMajority.Task G) : Prop := r.kind = 2 ∨ r.kind = 5 →
  ∃ S key K, t = .batch S key K ∧ r.task s = some (.batch S ⟨0, 0, key.committee, 0, 0⟩ K)
def At (t : MoulinMajority.Task G) (H : Here G) : Prop := H.l.task = t ∧ H.l.party = r.party ∧ (r.kind ≠ 5 → H.l.attempts = 0 ∧ H.l.n + 1 = r.round)
def Readied (t : MoulinMajority.Task G) (H : Here G) (y : ReadyBatch) : Prop :=
  H.l.task = t ∧ H.l.party = r.party ∧ r.party ∈ t.parties ∧ 3 ≤ H.l.n ∧ ∀ S key K, t = .batch S key K → y.key = key
end RunOf

/-- How a run ends well: with a report, a ready batch, a last message outside a signing session, or the end of a signing
session with its last message or none. -/
inductive Ending | report (b : Bytes) | ready (p : ReadyBatch) (keep : OutputShares) | reshared (m : Bytes) | online (m : Option Bytes)
def Ending.shown : Ending → Bytes | .reshared m => m | .online m => m.getD [] | _ => []
/-- The ending of a key generation, resharing or join: its report, or its last message. -/
def keyView : Last Bytes → Ending | .done b => .report b | .last m => .reshared m
/-- The ending of a batch: the ready batch, or a last message. -/
def poolView : Last (ReadyBatch × OutputShares) → Ending | .done p => .ready p.1 p.2 | .last m => .reshared m
/-- The ending of a signing session: its last message, or none. -/
def onlineView : Last Bool → Ending | .done _ => .online none | .last m => .online (some m)
abbrev stepLine (h : Host) : Line := ⟨[], some h, [], none, none, false⟩
def Viewed (X : Tables) (q : Prog Query Query.Ans α) (l : Line) : Prop :=
  ∃ y, (.inr (.hash (encode (label "view" :: y))) : Point) ∈ pointsAsked X q l
def Host.Draws (X : Tables) (h : Host) : Prop :=
  (∃ i, h.tape 0 i ≠ 0) ∧ ¬ Blank (X.source (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls]))
def Wrote (X : Tables) (d : Duty G) (r : RunOf G) (h h₁ : Host) : Prop := ¬ h.Refuses r.storedUnder ∧ ∃ key share, ∃ H : Here G,
  key.rho = r.rho ∧ key.t = r.t ∧ H.l.digest = r.transcript ∧ H.l.party = r.party ∧ (storedAt X d key share H).rh = r.storedUnder ∧
  h₁ = { h with files := Function.update h.files (Rust.fix 64 r.storedUnder) (some (storedAt X d key share H).keyShare) }
abbrev Cont (G : Setup) (β : Type) := Got → Prog Query Query.Ans (Except Halt (β × Here G))
def Turn (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (I : RunOf G → Cont G β → Prop) (r : RunOf G) (k : Cont G β)
    (common private' : Bytes) (φ : ℕ) (h : Host) : Prop :=
  let r' := r.heard X common private'
  let on (p : Bytes) (h : Host) := next X (k (some (common, p, φ))) (stepLine h)
  let sends (h : Host) := ∃ m k' l', on private' h = .wait (some m) k' l'
  match on private' h with
  | .wait m k' l' => I (r'.kept t (m.getD [])) k' ∧ ¬ r.Final ∧ (m.getD []).length ≠ 1 ∧
      (r.kind = 5 ∨ r.Stores ∨ r.Wide → m.getD [] ≠ []) ∧ ∃ h₁, l'.host = some h₁ ∧
      if r.Stores then h.fault 2 = true ∧ Wrote X d r' h h₁ else if r.Wide then h.Gives ∧ h₁ = (h.aim 3).fresh.2 else h₁ = h
  | .done (.ok (v, H')) l' => l'.host = some h ∧ (view v).shown.length ≠ 1 ∧ (r.Tested → r.Fit t common private') ∧
      match view v with
      | .report b => r.Reports ∧ b = r'.report.write
      | .ready y _ => r.kind = 2 ∧ r.round = readyAt ∧ H'.l.sid = r'.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ r.Readied t H' y
      | .reshared _ => r.kind = 3 ∧ r.round = resharedAt
      | .online m => r.kind = 5 ∧ (r.round = 3 ∧ m = none ∨ r.round = 5)
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (Viewed X (k (some (common, private', φ))) (stepLine h) →
      (r.Tested → ¬ r.Fit t common private') ∧ (r.Reports → ∃ p v l'', on p h = .done (.ok v) l''))
  | .done (.error .complaint) l' => l'.host = some h ∧ (r.kind = 2 ∨ r.kind = 5) ∧ ∃ b, l'.left = some (some [b])
  | .done (.error .source) l' => r.Wide ∧ ¬ (h.Gives ∧ h.Draws X) ∧ (∀ h', h'.Gives → h'.Draws X → sends h') ∧
      ∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed
  | .done (.error .disk) l' => r.Stores ∧ (¬ h.Refuses r.storedUnder → h.fault 2 = false ∧ sends { h with fault := fun _ => true } ∧
      ∃ h₁, l'.host = some h₁ ∧ Wrote X d r' h h₁)
  | _ => False
def RoundPlan (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (r : RunOf G) (k : Cont G β) : Prop :=
  ∃ I : RunOf G → Cont G β → Prop, I r k ∧ ∀ r k, I r k → (match t with
    | .keygen _ => r.kind = 1 | .batch .. => r.kind = 2 ∨ r.kind = 5 | .reshare .. => r.kind = if r.party ∈ t.parties then 3 else 4) ∧
    ∀ common private' φ h, h.sound = true → Turn X view d t I r k common private' φ h

def TurnAll (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (I : RunOf G → Cont G β → Prop) (r : RunOf G) (k : Cont G β)
    (common private' : Bytes) (φ : ℕ) (h : Host) : Prop :=
  let r' := r.heard X common private'
  let on (p : Bytes) (h : Host) := next X (k (some (common, p, φ))) (stepLine h)
  let sends (h : Host) := ∃ m k' l', on private' h = .wait (some m) k' l'
  match on private' h with
  | .wait m k' l' => I (r'.kept t (m.getD [])) k' ∧ ¬ r.Final ∧ (m.getD []).length ≠ 1 ∧
      (r.kind = 5 ∨ r.Stores ∨ r.Wide → m.getD [] ≠ []) ∧ ∃ h₁, l'.host = some h₁ ∧
      if r.Stores then h.fault 2 = true ∧ Wrote X d r' h h₁ else if r.Wide then h.Gives ∧ h₁ = (h.aim 3).fresh.2 else h₁ = h
  | .done (.ok (v, H')) l' => l'.host = some h ∧ (view v).shown.length ≠ 1 ∧
      (r.Tested → r.Fit (if r.passed then t.afterCommit else t) common private') ∧
      match view v with
      | .report b => r.Reports ∧ b = r'.report.write
      | .ready y _ => r.kind = 2 ∧ r.round = readyAt ∧ H'.l.sid = r'.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ r.Readied t.afterCommit H' y
      | .reshared _ => r.kind = 3 ∧ r.round = resharedAt ∨ r.kind = 2 ∧ t.slots ≠ 0 ∧ r.party ∉ t.signers ∧ r.round + 1 = packedPassAt
      | .online m => r.kind = 5 ∧ (r.round = 3 ∧ m = none ∨ r.round = 5)
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (Viewed X (k (some (common, private', φ))) (stepLine h) →
      (r.Tested → ¬ r.Fit (if r.passed then t.afterCommit else t) common private') ∧ (r.Reports → ∃ p v l'', on p h = .done (.ok v) l''))
  | .done (.error .complaint) l' => l'.host = some h ∧ (r.kind = 2 ∨ r.kind = 5) ∧ ∃ b, l'.left = some (some [b])
  | .done (.error .source) l' => r.Wide ∧ ¬ (h.Gives ∧ h.Draws X) ∧ (∀ h', h'.Gives → h'.Draws X → sends h') ∧
      ∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed
  | .done (.error .disk) l' => r.Stores ∧ (¬ h.Refuses r.storedUnder → h.fault 2 = false ∧ sends { h with fault := fun _ => true } ∧
      ∃ h₁, l'.host = some h₁ ∧ Wrote X d r' h h₁)
  | _ => False
def RoundPlanAll (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (r : RunOf G) (k : Cont G β) : Prop :=
  ∃ I : RunOf G → Cont G β → Prop, I r k ∧ ∀ r k, I r k → (match t with
    | .keygen _ => r.kind = 1 | .batch .. => r.kind = 2 ∨ r.kind = 5 | .reshare .. => r.kind = if r.party ∈ t.parties then 3 else 4) ∧
    ∀ common private' φ h, h.sound = true → TurnAll X view d t I r k common private' φ h

abbrev Moved (G : Setup) := Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed
def Closed (c : ℕ) (g : Moved G) : Prop := ∀ l, g.2.1.1.links[c]? = some l → l.isOpen = false
def Fine (X : Tables) (c : ℕ) (p : Paused G β) (common private' : Bytes) (φ : ℕ) (h : Host) (g : Moved G) : Prop :=
  (∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' → Closed c g ∧ (g.1 = some [] →
    Viewed X (p.prog (some (common, private', φ))) (stepLine h) ∧
    (p.H.l.task.attempts = 0 → 2 ≤ p.H.l.n → p.H.l.n ≠ 22 → (∃ w A B, p.H.l.fields = [.echo w A B]) →
      ∀ q v l'', next X (p.prog (some (common, q, φ))) (stepLine h) ≠ .done (.ok v) l''))) ∧
  ∀ l, g.2.1.1.links[c]? = some l → l.isOpen = true →
    l.task = p.H.l.task ∧ l.party = p.H.l.party ∧ l.attempts = p.H.l.attempts ∧ l.n = p.H.l.n + 1
def FineAll (X : Tables) (c : ℕ) (p : Paused G β) (common private' : Bytes) (φ : ℕ) (h : Host) (g : Moved G) : Prop :=
  (∀ l', next X (p.prog (some (common, private', φ))) (stepLine h) = .done (.error .fail) l' → Closed c g ∧ (g.1 = some [] →
    Viewed X (p.prog (some (common, private', φ))) (stepLine h) ∧
    (p.H.l.task.attempts = 0 → 2 ≤ p.H.l.n → p.H.l.n ≠ 22 → (∃ w A B, p.H.l.fields = [.echo w A B]) →
      ∀ q v l'', next X (p.prog (some (common, q, φ))) (stepLine h) ≠ .done (.ok v) l''))) ∧
  ∀ l, g.2.1.1.links[c]? = some l → l.isOpen = true → l.party = p.H.l.party ∧ l.attempts = p.H.l.attempts ∧
    (l.task = p.H.l.task ∧ l.n = p.H.l.n + 1 ∨ p.H.l.task.slots ≠ 0 ∧ l.task = p.H.l.task.afterCommit ∧ l.n = 17 ∧ l.runBelow.isRight = true)
theorem fineAll_of_fine {X : Tables} {c : ℕ} {p : Paused G β} {common private' : Bytes} {φ : ℕ} {h : Host} {g : Moved G}
    (hF : Fine X c p common private' φ h g) : FineAll X c p common private' φ h g :=
  ⟨hF.1, fun l hl ho => let e := hF.2 l hl ho; ⟨e.2.1, e.2.2.1, .inl ⟨e.1, e.2.2.2⟩⟩⟩

theorem fine_of_fineAll {X : Tables} {c : ℕ} {p : Paused G β} {common private' : Bytes} {φ : ℕ} {h : Host} {g : Moved G}
    (hk0 : p.H.l.task.slots = 0) (hF : FineAll X c p common private' φ h g) : Fine X c p common private' φ h g :=
  ⟨hF.1, fun l hl ho => let e := hF.2 l hl ho; e.2.2.elim (fun a => ⟨a.1, e.1, e.2.1, a.2⟩) (fun a => absurd hk0 a.1)⟩
structure Entered (X : Tables) (f : Fault) (r : RunOf G) (h : Host) : Prop where
  (sound : h.sound = true) (lasts : 0 < h.lasts ↔ f.fails = false) (confirms : h.fault 2 = f.confirms)
  (draws : r.Wide → h.Draws X) (store : r.Stores → ¬ h.Refuses r.storedUnder)
def St.storing (s : St G) (j : Party G) (r : RunOf G) (key : Bytes) : St G :=
  { s with stored := ⟨r.party, r.storedUnder, r.transcript, j, r.rho, r.t, key⟩ :: s.stored }
def Settles (X : Tables) (view : β → Ending) (d : Duty G) (t : MoulinMajority.Task G) (s : St G) (j : Party G) (p : Proc G) (n : ℕ)
    (r : RunOf G) (key : Bytes) (h : Host) (closed : Prop) (a : Shown × St G) : Next (Except Halt (β × Here G)) → Prop
  | .wait m _ l' => ∃ h₁, l'.host = some h₁ ∧ h₁.sound = true ∧ h₁.seed = h.seed ∧
      (if r.Stores then Wrote X d r h h₁ else h₁.files = h.files) ∧ a = (.sent (leaving (m.getD [])),
        (if r.Stores then s.storing j r key else s).put j { p with runs := assoc p.runs n (r.kept t (m.getD [])) })
  | .done (.ok (v, H')) l' => l'.host = some h ∧ match view v with
      | .report b => (r.kind = 1 ∨ r.kind = 4) ∧ a = (if h.fault 2 then .report b else .sent none, s.put j (p.dropOwner r.owner))
      | .ready y _ => r.kind = 2 ∧ H'.l.sid = r.sid ∧ (∀ τ, 32 ≤ τ → y.image τ = none) ∧ a = (.sent none, s.put j { p with
          runs := drop' p.runs n, ready := (n, ⟨r.c, r.sid, r.parts.getD 5 [], r.party, r.parts, r.slots, r.w, r.passed⟩) :: p.ready }) ∧ r.Readied t H' y
      | .reshared m => (r.kind = 3 ∨ r.kind = 2 ∧ r.slots ≠ 0 ∧ r.passed = false ∧ r.round + 1 = packedPassAt ∧ r.party ∉ t.signers) ∧
          a = (.sent (leaving m), s.put j (p.dropOwner r.owner))
      | .online m => r.kind = 5 ∧ a = (.sent (m.bind leaving), s.put j { p with runs := drop' p.runs n })
  | .done (.error .fail) l' => l'.host = some h ∧ l'.left = none ∧ (a = (.sent none, s.put j (p.dropOwner r.owner)) ∨
      closed ∧ r.kind ≠ 5 ∧ a = (.sent none, s.put j { p with runs := assoc p.runs n { r with round := r.round + 1 } }))
  | .done (.error .complaint) l' => l'.host = some h ∧ ∃ b, l'.left = some (some [b]) ∧
      a = (.sent (some [b]), s.put j (p.dropOwner r.owner))
  | .done (.error .source) l' => (∃ h₁, l'.host = some h₁ ∧ h₁.sound = false ∧ h₁.files = h.files ∧ h₁.seed = h.seed) ∧
      a = (.sent none, s.put j { p with dead := true, runs := [], ready := [] })
  | .done (.error .disk) l' => (∃ h₁, l'.host = some h₁ ∧ Wrote X d r h h₁) ∧
      a = (.sent none, (s.storing j r key).put j (p.dropOwner r.owner))
  | _ => False
end Refine.MoulinMajorityFull
