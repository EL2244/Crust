import Sylvanite.Spec.Tokens.Client
import Sylvanite.Proof.Impl.Tokens.View
import Sylvanite.Spec.Tokens.Text
import Sylvanite.Gen.Tokens.Record
/-!
Many client objects (tabs, processes) of one user, interleaved in any order over one store. The store keeps the
wallets and the failure count honestly; everything else, the other records included, is answered arbitrarily.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Shared
open machine Runs Impl

/-- The wallets (record 2), numbered, and record 3. -/
structure Store where
  wallet : ℕ → Bytes
  failures : Bytes

def Store.get (s : Store) (k : ℕ) (r : U8) : Bytes := if r = 2#u8 then s.wallet k else s.failures
def Store.put (s : Store) (k : ℕ) (r : U8) (b : Bytes) : Store :=
  if r = 2#u8 then { s with wallet := Function.update s.wallet k b } else { s with failures := b }

def Kept (r : U8) : Prop := r = 2#u8 ∨ r = 3#u8

/-- The answer to an action on wallet `k`, and the store after it. A call may fail, and a swap that
fails may have taken place. A crash is an object that is not moved again. -/
inductive Answers (k : ℕ) (s : Store) : Action → Event → Store → Prop
  | fail (a e) : Answers k s a (.Failed e) s
  | read {r b} : Kept r → bytesV b.val = s.get k r → Answers k s (.Read r) (.Bytes b) s
  | swap {r old new ev} : Kept r → bytesV old.val = s.get k r → ev = .Flag true ∨ (∃ e, ev = .Failed e) →
      Answers k s (.Swap r old new) ev (s.put k r (bytesV new.val))
  | miss {r old new} : bytesV old.val ≠ s.get k r → Answers k s (.Swap r old new) (.Flag false) s
  | other {a} (ev) : (∀ r, a = .Read r → ¬ Kept r) → (∀ r old new, a = .Swap r old new → ¬ Kept r) → Answers k s a ev s

/-- The log holds each move with its object after it, newest first. -/
structure World where
  store : Store
  obj : ℕ → Run
  log : List (ℕ × Move × Run) := []

def World.play (w : World) (i : ℕ) (mv : Move) (o : Run) (s : Store) : World :=
  ⟨s, Function.update w.obj i o, (i, mv, o) :: w.log⟩

/-- Object `i` has the configuration `c i`. The wallets start empty, and each move may use any of them. -/
inductive Reach (c : ℕ → accept.Config) : World → Prop
  | init {m} (failures) : (∀ i, accept.config_ok (c i) = .ok true) → memory = .ok m →
      Reach c ⟨⟨fun _ => [], failures⟩, fun _ => { mem := m }, []⟩
  | begin {w i op field origin now o} : Reach c w → (w.obj i).move (c i) (.begin op field origin now) = some o →
      Reach c (w.play i (.begin op field origin now) o w.store)
  | got {w i ev s o k} : Reach c w → Answers k w.store (w.obj i).act ev s →
      (w.obj i).move (c i) (.got ev) = some o → Reach c (w.play i (.got ev) o s)

/-- The Authorization values that were handed out. -/
def World.shown (w : World) : List Bytes :=
  w.log.filterMap fun r => match r.2.2.act with | .Header h => some (bytesV h.val) | _ => none

/-- The answers of the random generator, in pieces of 32 bytes. -/
def World.drawn (w : World) : List Bytes :=
  w.log.flatMap fun r => match r.2.1, r.2.2.cur with
    | .got _, (.Random _, .Bytes b) :: _ => (List.range (b.length / 32)).map fun i => ((bytesV b.val).drop (32 * i)).take 32
    | _, _ => []

/-- `x` is what the code reads from wallet `k`. -/
def World.Holds (w : World) (k : ℕ) (x : record.Wallet) : Prop :=
  ∃ b, bytesV b.val = w.store.wallet k ∧ record.read_wallet b = .ok (some x)

/-- Each random piece is the nonce of at most one token that is shown or still stored in a wallet that the code can
read. So, if the pieces differ, no value is shown twice and a shown token has left the wallets. -/
def ShowOnce : Prop :=
  ∀ c w, Reach c w → (w.drawn.Nodup → w.shown.Nodup) ∧
    ∃ ts : List (Token × Bytes), (∀ x ∈ ts, x.1.WF) ∧ w.shown = ts.map (fun x => headerOf x.1 x.2) ∧
      ∀ l : List (ℕ × record.Wallet), (l.map Prod.fst).Nodup → (∀ y ∈ l, w.Holds y.1 y.2) →
        (ts.map (·.1.nonce) ++ l.flatMap fun y => y.2.held.val.map (bytesV ·.token.nonce.val)).Subperm w.drawn

open Classical in
/-- The start times of the operations in which Blind or Finalize failed. -/
noncomputable def World.failed (c : ℕ → accept.Config) (w : World) : List ℕ :=
  w.log.filterMap fun r => match r.2.1, r.2.2.cur with
    | .got _, x :: _ => if Failure (c r.1) x then some r.2.2.now.val else none
    | _, _ => none

/-- For each attempt to raise the failure count (a swap of record 3 before the nonces are drawn), the time read at
the start of its operation; in the order of the attempts, newest first. -/
def World.begun (w : World) : List ℕ :=
  w.log.filterMap fun r => match r.2.1, r.2.2.cur with
    | .got _, (.Swap r' .., _) :: l => if r' = 3#u8 ∧ ¬ l.any (isRandom ·.1) then some r.2.2.now.val else none
    | _, _ => none

/-- Let every object allow at most `n` failures, and let `δ` be at most an hour. If no attempt carries a time more than
`δ` before that of an earlier attempt, then among the operations that start within `86400 - δ` seconds at most `n`
have failed or are calling Blind or Finalize (the objects `I`). A clock that goes back further, or an operation that
stalls for longer than `δ` while others go on, voids the bound. -/
def Budget : Prop :=
  ∀ c w (n δ : ℕ), Reach c w → (∀ i, (c i).failures.val ≤ n) → δ ≤ 3600 →
    w.begun.Pairwise (fun later earlier => earlier ≤ later + δ) →
    ∀ (I : List ℕ) t, I.Nodup → (∀ i ∈ I, isBlind (w.obj i).act ∨ isFinalize (w.obj i).act) →
      ((w.failed c ++ I.map fun i => (w.obj i).now.val).filter fun u => t ≤ u ∧ u + δ < t + 86400).length ≤ n

end Sylvanite.Tok.Shared
