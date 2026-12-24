import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.JoinEval
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables)

structure Fits (k : Kit G) (X : Tables) : Prop where
  (K : X.K = k.K)
structure HostIs (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) : Prop where
  (seed : h.seed = b.2.2.1 (k.host j)) (hedge : b.2.1.hedge.1 = h.hedge ∧ (f.u.length = 3 → b.2.1.hedge.2 = upTo 3 h.calls))
  (reads : ∀ n < f.u.length, f.u[n]! = h.tape n)
structure HostAt (p : ℕ) (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) : Prop where
  (seed : h.seed = b.2.2.1 (k.host j)) (hedge : b.2.1.hedge = (h.hedge, upTo p h.calls))
  (reads : ∀ n < f.u.length, f.u[n]! = h.tape n)
def joined (w : Wires G × GameState G × Safe G × KemState G) : OnState G := ((w.1, (), w.2.1), w.2.2)

def Agree (out : β → Option Bytes) (tries : ℕ) (h : Host) (M : OnState G → Paused G β → Prop) (D : OnState G → β → Here G → Prop)
    (g : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed) (e : Next (Except Halt (β × Here G))) : Prop :=
  match e with
  | .wait m k' l' => g.1 = some (m.getD []) ∧ ∃ (p' : Paused G β), k' = p'.prog ∧ M (joined g.2.1) p' ∧
      HostIs k (l'.host.getD h) p'.H.l.party g.2.1.2 g.2.2
  | .done (.error .fail) _ => g.1 = none ∨ g.1 = some [] ∨ tries = 0 ∧ ∃ b, g.1 = some [b]
  | .done (.error .complaint) l' => ∃ m, l'.left = some (some m) ∧ g.1 = some m
  | .done (.error .disclosed) l' => ∃ m, l'.left = some (some m) ∧ g.1 = some m
  | .done (.error _) _ => True
  | .done (.ok (v, H')) _ => g.1 = some ((out v).getD []) ∧ D (joined g.2.1) v H'
  | .stop _ => True
  | .spent => True

def EndsL {γ : Type} (out : β → Option Bytes) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) : Prop :=
  (∀ b, (∃ x, fin b = .done x) ∨ fin b = .fail) ∧ ∀ e (H : Here G), ∃ v H', ((rest e).run H).run = pure (.ok (v, H')) ∧
    (out v).getD [] = match e with | .done _ => [] | .last m => m

def EndedL (s : OnState G) (c : ℕ) (H : Here G) (keep : OutputShares) (x : Option ReadyBatch) : Prop :=
  ∃ l e a, s.1.1.links[c]? = some l ∧ Same { l with isOpen := true } H.l ∧ Secrets s.2.1 l H ∧ l.runBelow = .inr e ∧
    s.1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ a.own.2 = keep ∧ a.transcript.task = H.l.task ∧ a.result = x.map some ∧
    l.task.Ok ∧ 2 ≤ l.n ∧ (l.task matches .keygen _ → 23 ≤ l.n) ∧ H.bare = false ∧ l.taken = H.l.taken ∧
    (l.n = 2 → l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧ H.l.task.slots = 0
def EndsAt {γ : Type} (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) (c : ℕ) (keep : OutputShares)
    (s : OnState G) (v : β) (H' : Here G) : Prop :=
  ∃ e0 Hb, ((rest e0).run Hb).run = pure (.ok (v, H')) ∧ ∀ b x, e0 = .done b → fin b = .done x → EndedL s c Hb keep x

end Refine.MoulinMajorityFull
