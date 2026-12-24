import Refine.MoulinHelped.Join.Base
import Refine.MoulinHelped.Join.Eval
import Refine.MoulinHelped.Proof.Eval
import MoulinHelped.Model.Bytes.DepositPad
open Moulin MoulinMajority MoulinHelped MoulinHelped.DepositPad
noncomputable section
namespace Refine.Helped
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

/-- The context of the deposit's pad on the masked key d, and what that pad has above the pad on the session identifier. -/
def ctxOf (sid : Bytes) (d : ℕ → Fp) : Bytes :=
  List.ofFn (X.hashOf "mask" [sid, MoulinHelped.pack [(false, 2816)] (ofP fun n => slot d (n / 256) (n % 256))])
def owedOf (H : Here G) (d : ℕ → Fp) : Vals := H.padsOnAt X H.l.task.parties (ctxOf X H.l.sid d) - H.padsOnAt X H.l.task.parties H.l.sid
/-- The points o with e added to the pad, once the batch p is ready. -/
def repaid (t : MoulinHelped.Task G) (j : Party G) (p : ReadyBatch) (o : OutputShares) (e : Vals) : OutputShares := ready t j p (Function.update o .pad (o .pad + e))
/-- The points of a batch that ends with the pool x. -/
def readied (H : Here G) (keep : OutputShares) (x : Option ReadyBatch) : OutputShares := x.elim keep fun p => repaid H.l.task H.l.party p keep (owedOf X H p.maskedKey)
/-- The game's run holds o where the session holds keep: on a ready batch the link owes the difference of their pads. -/
def Owes (l : Link G) (o keep : OutputShares) : Option ReadyBatch → Prop
  | none => o = keep
  | some p => Masks l.masked (some p) ∧ ∃ o₀, o = ready l.task l.party p o₀ ∧ keep = repaid l.task l.party p o₀ l.owed
/-- The state after reply 19 of a batch. -/
def Landed (H : Here G) : Prop := (H.l.attempts = 0 ∧ H.l.task.attempts ≠ 0 ∧ H.l.party ∈ H.l.task.parties) ∧ H.l.n = 19 ∧ H.l.task.slots = 0
/-- What a helper tells as its batch ends. -/
def told (H : Here G) (keep : OutputShares) : PostCommit G (Option ReadyBatch) → Bytes
  | .done (some p) => if H.l.party ∈ H.l.task.signers then [] else
      MoulinHelped.pack [(false, 512 + 2788 * H.l.task.attempts), (true, (8 + 8 * #H.l.task.signers) * H.l.task.attempts)] (readied X H keep (some p) .part)
  | _ => []
/-- The step x ends with the value v in the state H', and leaves the line as it is. -/
def Yields (X : Tables) (x : Run G β) (H : Here G) (v : β) (H' : Here G) : Prop :=
  ∀ L, next X ((x.run H).run) L = .done (.ok (v, H')) L
def EndsL {γ : Type} (out : β → Option Bytes) (keep : OutputShares) (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) : Prop :=
  (∀ b, (∃ x, fin b = .done x) ∨ fin b = .fail) ∧ ∀ X e (H : Here G), ∃ v H', Yields X (rest e) H v H' ∧
    ((∀ b p, e = .done b → fin b = .done (some p) → Landed H) →
      (out v).getD [] = match e with | .done b => told X H keep (fin b) | .last m => m)

def EndedL (s : OnState G) (c : ℕ) (H : Here G) (keep : OutputShares) (x : Option ReadyBatch) : Prop :=
  ∃ l e a, s.1.1.links[c]? = some l ∧ Same { l with isOpen := true, last := H.l.last } H.l ∧ Secrets s.2.1 l H ∧ l.runBelow = .inr e ∧
    s.1.2.2.2.runs[e]? = some a ∧ a.party = H.l.party ∧ Owes l a.own.2 keep x ∧ a.transcript.task = H.l.task ∧ a.result = x.map some ∧
    l.task.Ok ∧ 2 ≤ l.n ∧ (l.task matches .keygen _ → 23 ≤ l.n) ∧ H.bare = false ∧ l.taken = H.l.taken ∧
    (l.n = 2 → l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧ H.l.task.slots = 0 ∧
    ((a.transcript.reply 1).sid = Rust.fix 64 H.l.sid ∧ H.l.sid.length = 64 ∧ a.transcript.past ≠ [])
def EndsAt {γ : Type} (fin : γ → PostCommit G (Option ReadyBatch)) (rest : Last γ → Run G β) (c : ℕ) (keep : OutputShares)
    (s : OnState G) (v : β) (H' : Here G) : Prop :=
  ∃ X e0 Hb, Yields X (rest e0) Hb v H' ∧ ∀ b x, e0 = .done b → fin b = .done x →
    EndedL s c Hb (readied X Hb keep x) x

end Refine.Helped
