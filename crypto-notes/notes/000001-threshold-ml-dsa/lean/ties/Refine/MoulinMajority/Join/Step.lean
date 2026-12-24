import Refine.MoulinMajority.Join.Base
import Refine.MoulinMajority.Join.Eval
open MoulinMajority
noncomputable section
namespace Refine.Moulin
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {β : Type} (k : Kit G) (X : Tables)

structure Fits (k : Kit G) (X : Tables) : Prop where
  (K : X.K = k.K)
structure HostIs (h : Host) (j : Party G) (b : GameState G × Safe G × KemState G) (f : Feed) : Prop where
  (seed : h.seed = b.2.2.1 (k.host j)) (hedge : b.2.1.hedge = ([], h.calls)) (reads : ∀ n < f.u.length, f.u[n]! = h.tape n)
def joined (w : Wires G × GameState G × Safe G × KemState G) : OnState G := ((w.1, (), w.2.1), w.2.2)

/-- Link c takes no further reply, or does not exist. -/
def ShutAt (c : ℕ) (w : Wires G) : Prop := ∀ l, w.links[c]? = some l → l.isOpen = false
/-- What the game shows where a session halts. An audit draw that finds no byte is left to the relay. -/
def Shows (g : Option Bytes) (l : Line) : Halt → Prop
  | .refused | .malformed | .changed | .over => g = none
  | .failed _ => g = some []
  | .falseTag => ∃ b, g = some [b]
  | .blame | .shown => ∃ m, l.left = some (some m) ∧ g = some m
  | .spent => True
/-- A move g of the game at link c and a step e of the session agree: the same bytes, and then a link that mirrors the
session that waits (M), or a closed link. D holds where the session ends with a value. -/
def Agree (out : β → Option Bytes) (c : ℕ) (M : OnState G → Paused G β → Prop) (D : OnState G → β → Here G → Prop)
    (g : Option Bytes × (Wires G × GameState G × Safe G × KemState G) × Feed) (e : Next (Except Halt (β × Here G))) : Prop :=
  match e with
  | .wait m k' l' => g.1 = some (m.getD []) ∧ ∃ (p' : Paused G β), k' = p'.prog ∧ M (joined g.2.1) p' ∧
      HostIs k l'.host p'.H.l.party g.2.1.2 g.2.2
  | .done (.error h) l' => Shows g.1 l' h ∧ (h ≠ .spent → ShutAt c g.2.1.1)
  | .done (.ok (v, H')) _ => g.1 = some ((out v).getD []) ∧ D (joined g.2.1) v H' ∧ ShutAt c g.2.1.1

def EndsL {γ : Type} (out : β → Option Bytes) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) : Prop :=
  (∀ b, (∃ x, fin b = .done x) ∨ fin b = .fail) ∧ ∀ e (H : Here G), ∃ v H', ((rest e).run H).run = pure (.ok (v, H')) ∧
    (out v).getD [] = match e with | .done _ => [] | .last m => m

def EndedL (s : OnState G) (c : ℕ) (H : Here G) (keep : OutputShares) (x : Option ReadyBatch) : Prop :=
  ∃ l e a, s.1.1.links[c]? = some l ∧ Same { l with isOpen := true } H.l ∧ Secrets s.2.1 l H ∧ l.runBelow = .inr e ∧
    s.1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ a.own.2 = keep ∧ a.transcript.task = H.l.task ∧ a.result = x.map some ∧
    l.task.Ok ∧ 2 ≤ l.n ∧ (l.task matches .keygen _ → 23 ≤ l.n) ∧ H.bare = false ∧ l.taken = H.l.taken ∧
    (l.n = 2 → l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧ H.l.task.slots = 0 ∧
    ((a.transcript.reply 1).sid = Rust.fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ a.transcript.past ≠ [])
def EndsAt {γ : Type} (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) (c : ℕ) (keep : OutputShares)
    (s : OnState G) (v : β) (H' : Here G) : Prop :=
  ∃ e0 Hb, ((rest e0).run Hb).run = pure (.ok (v, H')) ∧ ∀ b x, e0 = .done b → fin b = .done x → EndedL s c Hb keep x

end Refine.Moulin
