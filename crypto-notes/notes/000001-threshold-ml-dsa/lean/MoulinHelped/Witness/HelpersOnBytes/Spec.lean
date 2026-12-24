import MoulinHelped.Model.Bytes.Approvals
import MoulinHelped.Witness.OnBytes.Spec
open MoulinHelped.Approvals MoulinHelped.ByteMove.Wit
noncomputable section
namespace MoulinHelped.Fast.RealW
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit
variable {G : Setup}

def OldTask : Prop := ∀ (G : Setup) (k : Kit G) (g : ByteMove.Wit.Tab k) (s : St k) (j : Party G) (data v : Bytes) (kind K : Fin 256)
  (roster seats name : Bytes) (more : List Bytes), decodeParts data = some (v :: [kind] :: [K] :: roster :: seats :: name :: more) →
  v ≠ text "moulin-h-1" → ∀ r s', Answers k g s (.start j data) r s' → r = none ∧ s' = s
def OldRoster : Prop := ∀ (G : Setup) (k : Kit G) (g : ByteMove.Wit.Tab k) (s : St k) (ρ : ℕ) (data : Bytes) (c : ℕ),
  data[2]? = some (.ofNat 256 c) → c ∈ [56, 97, 152] → ∀ r s', Answers k g s (.committee ρ data) r s' → r = none ∧ s' = s
def OldOpening : Prop := ∀ (G : Setup) (k : Kit G) (g : ByteMove.Wit.Tab k) (s : St k) (c : ℕ) (data a b m : Bytes),
  decodeParts data = some [a, b, m] → ∀ r s', Answers k g s (.sign c data) r s' → r = none ∧ s' = s

def FewKeepers : Prop := ∀ (G : Setup) (k : Kit G) (g : ByteMove.Wit.Tab k) (s : St k) (j : Party G) (data v K y seats name T : Bytes)
  (kind : Fin 256) (more : List Bytes), decodeParts data = some (v :: [kind] :: K :: y :: seats :: name :: T :: more) →
  (kind = 2 ∨ kind = 4) → (∀ x ∈ s.1.1.committees, x.2.2 = y → ¬ (T.tail.length = G.threshold x.1 ∧ ∀ p ∈ T.tail, p ∈ seats.tail)) →
  ∀ r s', Answers k g s (.start j data) r s' → r = none ∧ s' = s

def Keeper (τ : Trace G) : Prop := (.ofNat 256 (G.point τ.party) : Fin 256) ∈ (τ.parts.getD 6 []).tail
def KeeperRefuses : Prop := ∀ (G : Setup) (k : Kit G) (d : Hosts G) (c : ℕ) (τ : Trace G) (data a b m x : Bytes),
  d.traces[c]? = some τ → Keeper τ → decodeParts data = some [a, b, m, x] → (k.host τ.party, τ.r.name, m) ∉ d.approved →
  Approvals.answer k (.inr (.sign c data)) d = .ret (none, d)
def KeeperPasses : Prop := ∀ (G : Setup) (k : Kit G) (d : Hosts G) (c : ℕ) (τ : Trace G) (data a b m : Bytes),
  d.traces[c]? = some τ → τ.live → ¬ τ.joins → Keeper τ → decodeParts data = some [a, b, m, [1]] →
  (k.host τ.party, τ.r.name, m) ∈ d.approved → ∃ f, Approvals.answer k (.inr (.sign c data)) d = .ask (.sign c data) f ∧
    ∀ y, ∃ d', f y = .ret (y, d') ∧ (τ.party, m) ∈ d'.opened
def HelperPasses : Prop := ∀ (G : Setup) (k : Kit G) (d : Hosts G) (c : ℕ) (τ : Trace G) (data a b m x : Bytes),
  d.traces[c]? = some τ → τ.live → ¬ τ.joins → ¬ Keeper τ → decodeParts data = some [a, b, m, x] →
  ∃ f, Approvals.answer k (.inr (.sign c data)) d = .ask (.sign c data) f ∧ ∀ y, ∃ d', f y = .ret (y, d') ∧ d'.opened = d.opened
def HelperShort : Prop := ∀ (G : Setup) (k : Kit G) (g : ByteMove.Wit.Tab k) (s : St k) (c e : ℕ) (l : Link G) (data a b m : Bytes),
  s.1.1.links[c]? = some l → l.runBelow = .inr e → (∀ x ∈ s.1.2.2.2.runs[e]?, x.party = l.party ∧ x.transcript.task = l.task) →
  l.party ∉ l.task.signers → decodeParts data = some [a, b, m, [1]] → ∀ r s', Answers k g s (.sign c data) r s' → r = none ∧ s' = s

def depositForm (t : Task G) : Form := [(false, 512 + 2788 * t.attempts), (true, (8 + 8 * #t.signers) * t.attempts)]
/-- In a batch that is not packed, the wire keeps a party's link open after each message that it sends but the one of round 20 (n counts
from 0), which for a helper has the form of a deposit. -/
def Deposit : Prop := ∀ (G : Setup) (l : Link G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (b : Message G),
  l.task = .batch S key K → K.slots = 0 → K.attempts ≠ 0 → l.attempts = 0 → l.fast = false → l.party ∈ S →
  (∀ c, l.put c (.sent b) = do
    modify fun s => { s with links := s.links.set c { l with last := b, isOpen := l.n ≠ 19 } }
    l.message b) ∧
  (l.n = 19 → l.message b = pure (if l.party ∈ l.task.signers then [] else pack (depositForm l.task) b.sum))
/-- When a batch becomes ready, a helper sends its share of the deposit and a signer sends nothing. That this falls in round 20 is not shown. -/
def Deposits : Prop := ∀ (G : Setup) (a : OnlineRun G) (p : ReadyBatch), a.deposit (some p) = if a.party ∈ a.transcript.task.signers then .quiet
  else .sent { sum := depositShare a.transcript.task a.party p a.own.2 }

def All : Prop := OldTask ∧ OldRoster ∧ OldOpening ∧ FewKeepers ∧ KeeperRefuses ∧ KeeperPasses ∧ HelperPasses ∧
  HelperShort ∧ Deposit ∧ Deposits
end MoulinHelped.Fast.RealW
