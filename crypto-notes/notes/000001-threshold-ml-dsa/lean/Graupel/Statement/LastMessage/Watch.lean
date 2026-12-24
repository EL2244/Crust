import Graupel.Statement.Reductions.Imitate
open Graupel.Proof Graupel.Proof.Two.Whole.Wide
/-! # Graupel: a layer that withholds forgeries on messages whose signing was finished

The layer passes every call on. From the calls and the replies it keeps the signing runs that were opened, and the
attempts on which a party sent its last message. It drops the adversary's output if the μ of the forged message is that
of an attempt on which all honest signers sent their last message with the same inputs. -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide
open Graupel (Key)
open Common (Layer Nothing)
open Graupel.Proof.Sign (Caps Output)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Rosters)
variable {E : Engine} {S : Setup E} (R : Rosters S) (C : Caps)

/-- The public key, as far as the digest of a message reads it. -/
def key (rho : Key) (T : Vec 6 Fq) : PK := ⟨rho, 0, high T⟩
/-- What a party has seen at the first step of a signing run: the task, the identifier of the batch, the reply to B4,
the attempts and μ. -/
structure SigningRun where (task : Two.Whole.Wide.Task) (rid : Dig) (reply : Up.Totals) (tries : Finset (Fin 56)) (mu : Bytes)
/-- A last message: the run, the openers and the values that the party was sent, and the attempt. -/
abbrev Last := SigningRun × Seeds × Ls × Fin 56
/-- The party and the task of each run, the reply to B4, the signing run of each attempt, the openers on which a challenge
was picked, the W1 steps (`opened`) and the last messages (`closed`). -/
structure Watched where
  (run : ℕ → Option (Party × Two.Whole.Wide.Task)) (reply : ℕ → Up.Totals) (signing : ℕ → Fin 56 → Option (Party × SigningRun))
  (seeds : ℕ → Fin 56 → Seeds) (opened : List (Party × SigningRun)) (closed : List (Party × Last))
/-- mu is that of an opened attempt on which each honest signer sent its last message with the same inputs. -/
def Watched.Finished (s : Watched) (mu : Bytes) : Prop := ∃ e ∈ s.opened, e.2.mu = mu ∧ ∃ d ∈ s.closed,
  d.2.1.rid = e.2.rid ∧ d.2.2.2.2 ∈ e.2.tries ∧ ∀ k ∈ d.2.1.task.hon R, (k, d.2) ∈ s.closed
/-- Programs that make requests of the game on single attempts. -/
abbrev Passing (C : Caps) (S : Setup E) := Prog (Call C S ⊕ Empty) (Two Call.Reply Nothing)
variable {C} in
/-- The digest μ of a message, by two calls of H below. -/
def muBelow (pk : PK) (m : Bytes) : Passing C S Bytes :=
  digest (hashing fun z => call (R := Two (Call.Reply (C := C) (S := S)) Nothing) (Sum.inl (Call.ora (.inl z)))) pk m
variable {C} in
/-- The record after the call x with its reply. -/
def Watched.after (s : Watched) (pk : PK) : (x : Call C S) → x.Reply → Passing C S Watched
  | .b1 j U _, some y => pure { s with run := update s.run y.1 (some (j, U)) }
  | .ready n x, true => pure { s with reply := update s.reply n x }
  | .w1 n I m, some rid => (s.run n).elim (pure s) fun u => (fun mu => let e : Party × SigningRun := (u.1, ⟨u.2, rid, s.reply n, I, mu⟩)
      { s with signing := update s.signing n fun i => if i ∈ I then some e else s.signing n i, opened := e :: s.opened }) <$>
      muBelow pk m
  | .steer n i x, some (some _) => pure { s with seeds := update s.seeds n (update (s.seeds n) i x) }
  | .close n i ls, some _ => pure { s with
      closed := ((s.signing n i).toList.map fun e => (e.1, e.2, s.seeds n i, ls, i)) ++ s.closed }
  | _, _ => pure s
/-- The layer stands below `toWide` and above `control`. It passes the input, each request and each reply on unchanged,
and it updates its record. It computes μ at each W1 request that is granted, and once more for the forged message. It
drops the forgery if `Finished` holds of that μ, and else returns it unchanged. It holds no secret and draws nothing. -/
def watch : Layer (Given S) (Call.Reply (C := C) (S := S)) Output (Given S) (Call.Reply (C := C) (S := S)) Output where
  σ := PK × Watched
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, key i.1.rho i.1.T, ⟨fun _ => none, fun _ _ => (0, fun _ => none), fun _ _ => none, fun _ _ _ _ => none, [], []⟩)
  host x s := call (R := Two Call.Reply Nothing) (Sum.inl x) >>= fun r => (r, s.1, ·) <$> s.2.after s.1 x r
  last o s := o.elim (pure none) fun f => (fun mu => if s.2.Finished R mu then none else some f) <$> muBelow s.1 f.1
end Graupel.LastMessage
