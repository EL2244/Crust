import Graupel.Statement.OneMore.Tally
import Graupel.Statement.Strong.Game
open Graupel.Proof
/-! # Graupel: the layers that withhold a signature with an excused commitment hash

The layer marking notes the hash that each attempt picked, and drops a signature whose hash is that of a finished attempt
with its μ. The layer guard notes, below the parties' secret steps, the point at which each attempt picked its challenge,
and drops a signature at the point of an attempt that was closed. A try is an attempt. Its moment is the last honest opening of w
in step W1, which fixes the pick, and it is closed or finished once the last messages of step W3 are sent. -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
open Graupel.Proof.Sign (Caps Name)

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) in
/-- The reduction to the PRF, with the test on marks as its verdict. -/
def toPrfMarked : Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  { Graupel.toPrf F T N .answered C with
    last := fun f g => (fun b : Prop => decide b) <$>
      (unmarked F T N f g.1).via fun z => call (R := Two PrfCall.Ans Oracle.Ans) (Sum.inr z) }
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.LastMessage
variable {E : Two.Sign.Engine} {S : Setup E} (R : Two.Up.Held.Rosters S) (C : Caps)
/-- The hash that each try picked, and the last messages with the hash of their try. -/
structure Picked where (pick : ℕ → Fin 56 → Option Seed) (sent : List ((Party × Last) × Seed))
variable {C} in
/-- The notes after the call x with its reply, where s is the record before the call. -/
def Picked.next (p : Picked) (s : Watched) : (x : Two.Whole.Wide.Call C S) → x.Reply → Picked
  | .steer n i _, some (some o) => { p with pick := update p.pick n (update (p.pick n) i (some o.1)) }
  | .close n i ls, some _ => { p with sent := ((s.signing n i).toList.flatMap fun e =>
      (p.pick n i).toList.map fun c => ((e.1, e.2, s.seeds n i, ls, i), c)) ++ p.sent }
  | _, _ => p
/-- All honest signers sent the last message d.1 on a run with this μ, and its try picked the hash ct. -/
def Picked.Excuses (p : Picked) (s : Watched) (mu ct : Bytes) : Prop := ∃ d ∈ p.sent, d.1.2.1.mu = mu ∧ List.ofFn d.2 = ct ∧
  ∀ k ∈ d.1.2.1.task.hon R, (k, d.1.2) ∈ s.closed
/-- The layer `watch` with notes on picked hashes. It drops a signature whose hash is excused. -/
def marking : Layer (Two.Up.Given S) (Two.Whole.Wide.Call.Reply (C := C) (S := S)) Sign.Output
    (Two.Up.Given S) (Two.Whole.Wide.Call.Reply (C := C) (S := S)) Sign.Output where
  σ := (PK × Watched) × Picked
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun y => (y.1, y.2, ⟨fun _ _ => none, []⟩)) <$> (watch R C).first i
  host x s := (fun r => (r.1, r.2, s.2.next s.1.2 x r.1)) <$> (watch R C).host x s.1
  last o s := o.elim (pure none) fun f =>
    (fun mu => if s.2.Excuses R s.1.2 mu f.2.ct then none else some f) <$> muBelow s.1.1 f.1
/-- Code that passes calls on to the game on sums. -/
abbrev Guarded (S : Setup E) := Prog (Held.Ask S ⊕ Empty) (Two Held.Ask.Reply Nothing)
/-- A call of an oracle through the game on sums. -/
def askTop (z : Sign.Top) : Guarded S (z.Ans E) := call (Sum.inl (Held.Ask.sum (.ora z) 0 0))
/-- A call of the hash through the game on sums. -/
def askHash (y : Bytes) : Guarded S Out := askTop (.inl (.inl (.inl (.h y))))
/-- The notes after the call x with its reply. -/
def guarding (pk : PK) (s : Tally) : (x : Held.Ask S) → x.Reply → Guarded S Tally
  | .sum (.moment y) .., some w => if s.count < C.tries then y.m.elim (pure s) fun m => do
      let p := rankedPoints pk.A (← digest askHash pk m) (round14 (w + y.uo) + y.sh)
      let c ← Sign.balls askHash (← each 16 fun j => askHash (p j))
      pure { s with count := s.count + 1, picks := update s.picks y.τ ((firstGood c).map p) }
    else pure s
  | .sum (.close τ _) .., some _ => pure { s with locked := τ :: s.locked }
  | _, _ => pure s
/-- Notes the point that each attempt picked, and drops a signature at the point of a closed attempt. -/
def guard (S : Setup E) : Layer (Two.Up.Given S) (Held.Ask.Reply (S := S)) Sign.Output
    (Two.Up.Given S) (Held.Ask.Reply (S := S)) Sign.Output where
  σ := PK × Tally
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun A => (i, ⟨i.1.rho, A, high i.1.T⟩, .start)) <$> askTop (.inr (.a i.1.rho))
  host x s := call (R := Two Held.Ask.Reply Nothing) (Sum.inl x) >>= fun r => (r, s.1, ·) <$> guarding C s.1 s.2 x r
  last o s := o.elim (pure none) fun f => (fun r =>
    if ¬ s.2.Spent (r.1 ++ w1Encode r.2.1) ∧ weight f.2.h ≤ 55 then some f else none) <$> recompute askHash s.1 f.1 f.2
end Graupel.OneMore
