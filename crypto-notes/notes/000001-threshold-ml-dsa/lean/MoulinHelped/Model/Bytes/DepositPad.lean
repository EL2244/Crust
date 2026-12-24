import MoulinHelped.Model.Bytes.Wire
import MoulinHelped.Proof.Fast.TidyPieces
/-! # The two pads of the deposit cancel

The steps hold a pad on the session identifier, and the wire adds the pad on the deposit's own context less that one.
These facts on values say that the messages are then those of a deposit under the second pad alone. That a run holds the
first pad, and that a link holds the challenges of its session, are premises. The context is a free field of the link
here, and no clause says that pads cancel over the parties. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.DepositPad
open Classical Finset Function Shared.Games Moulin.Proof Common
open Shared.Gauss (Chal)
variable {G : Setup}

abbrev Answers (G : Setup) := (x : StepCall G ⊕ SecretCall G) → Beneath G x
def stream (f : Answers G) (n : ℕ) (y : List Bytes) : Fin (2 ^ 21) → Twin :=
  fun k => (((f (.inr (.onlinePad n y false)) k : ℕ) : Moulin.Fp), ((f (.inr (.onlinePad n y true)) k : ℕ) : Fq))
def padOn (f : Answers G) (l : Link G) (y : Bytes) : Vals := padOver l.party l.task.parties (fun j =>
  (fun _ => stream f (l.keys j) [y, l.task.part l.party, l.task.part j], fun _ => stream f (l.keys j) [y, l.task.part j, l.task.part l.party])) .online
def size (t : Task G) : ℕ × ℕ := (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts)
def picksOf (c : ℕ → Option Chal) : Bytes :=
  (List.range 32).flatMap fun τ => (c τ).elim [] fun c => List.ofFn fun e => .ofNat 256 (c e % 3).toNat
def ready (t : Task G) (i : Party G) (p : ReadyBatch) (o : OutputShares) : OutputShares := update o .part (depositShare t i p o)

/-- The pad that the steps hold is the pad on the session identifier. -/
def Named : Prop := ∀ (G : Setup) (f : Answers G) (l : Link G),
  (∀ o i j, ∃ A, fixed f (l.streamsFor o i j) = PMF.pure A ∧ A .online = stream f (l.keys o) [l.sid, l.task.part i, l.task.part j]) ∧
  ∀ keys : Party G → PairStreams × PairStreams, (∀ j, (keys j).1 .online = stream f (l.keys j) [l.sid, l.task.part l.party, l.task.part j] ∧
    (keys j).2 .online = stream f (l.keys j) [l.sid, l.task.part j, l.task.part l.party]) → padOver l.party l.task.parties keys .online = padOn f l l.sid
/-- The vault gives the pad on the deposit's context less the pad on the session identifier. -/
def Repads : Prop := ∀ (G : Setup) (f : Answers G) (l : Link G), l.party ∈ l.task.parties →
  fixed f ((Vault.owed l).answer false) = PMF.pure (padOn f l l.ctx - padOn f l l.sid)
/-- A helper's deposit, as values and as bytes, is its term under the pad y alone. -/
def Deposits : Prop := ∀ (G : Setup) (l : Link G) (p : ReadyBatch) (o : OutputShares), let F : Form := [(false, (size l.task).1), (true, (size l.task).2)]
  (∀ e, pack F (depositShare l.task l.party p o + e) = pack F (depositShare l.task l.party p (update o .pad (o .pad + e)))) ∧
  ∀ y, l.n = 19 ∧ l.attempts = 0 ∧ l.task.attempts ≠ 0 → l.owed = y - o .pad → let v := depositShare l.task l.party p (update o .pad y)
    ∃ b, l.deposits (.sent { sum := ready l.task l.party p o .part }) = .sent b ∧ cut (size l.task) b.sum = v ∧ pack F b.sum = pack F v
def Same (l : Link G) (n : ℕ × ℕ) (s : Outgoing G OutputShares) (o o' : OutputShares) : Prop :=
  let a := (s.body (additiveShares l.task l.party o)).sum + l.owes s.step; let b := (s.body (additiveShares l.task l.party o')).sum
  cut n a = b ∧ ∀ x, s.shown (a + x) = s.shown (b + x)
def Wave (ts : List ℕ) (c : ℕ → Option Chal) : Prop :=
  ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, τ < 32) ∧ (∀ τ, c τ ≠ none → τ ∈ ts) ∧ ∀ τ, ∀ a ∈ c τ, ∀ e, |a e| ≤ 1
def Rounds (l : Link G) (p : ReadyBatch) (ts : List ℕ) (c : ℕ → Option Chal) (w x z : Vals) (o o' : OutputShares) : Prop :=
  let t := l.task; let i := l.party; let live := ts.filter (c · ≠ none); let n := live.length
  Same l (0 * ts.length, 1536 * ts.length) (sentW p.A ts (p.on ts)) o o' ∧ Same l (1 * n, 8 * n) (sentGv t p.maskedKey c ts live w) o o' ∧
  (l.picks = picksOf c → Same l (4 * n, 8 * #t.signers * n) (sentAcc t i c live x) o o' ∧ ∀ v,
    ((sentShut t i c live x z).holds (((sentAcc t i c live x).body (additiveShares t i o)).sum + l.owes (.accept (gvOf live x)) + v) ↔
      (sentShut t i c live x z).holds (((sentAcc t i c live x).body (additiveShares t i o')).sum + v))) ∧
  Same l (1280 * n, 0 * n) (sentShut t i c live x z) o o'
/-- What the wire adds to a field is what the change of the pad adds as a part of the term. -/
def Parts : Prop := ∀ (G : Setup) (l : Link G) p ts c w x z (o : OutputShares), Wave ts c →
  Rounds l p ts c w x z o (update o .part (o .part + l.owed))
/-- A signer sends the fields of a signer whose term has the pad y alone. -/
def Fields : Prop := ∀ (G : Setup) (l : Link G) p ts c w x z (o : OutputShares) (y : Vals), Wave ts c → (∀ τ ∈ ts, τ < l.task.attempts) →
  l.owed = y - o .pad → Rounds l p ts c w x z (ready l.task l.party p o) (ready l.task l.party p (update o .pad y))
/-- In round 2 the addition reads only which attempts have a challenge. -/
def Listed : Prop := ∀ (G : Setup) (l : Link G) (c c' : ℕ → Option Chal), (∀ τ, c τ ≠ none ↔ c' τ ≠ none) → l.owes (.testValue c) = l.owes (.testValue c')
/-- Where the steps hold the first pad and the link holds the vault's answer, y is the pad on the deposit's context. -/
def Joined : Prop := ∀ (G : Setup) (f : Answers G) (l : Link G) (o : OutputShares), l.party ∈ l.task.parties → o .pad = padOn f l l.sid →
  l.owed ∈ (fixed f ((Vault.owed l).answer false)).support → l.owed = padOn f l l.ctx - o .pad
def Cancels : Prop := Named ∧ Repads ∧ Deposits ∧ Parts ∧ Fields ∧ Listed ∧ Joined
end MoulinHelped.DepositPad
