import Graupel.Statement.LastMessage.Watch
import Graupel.Statement.OneMore.Pack
open Graupel.Proof
/-! # Graupel: three layers that choose one signature from the packed list

The layer counting drops a list that is no longer than the number of finished attempts. The layer sift notes the point at
which each attempt picked its challenge, and chooses a signature at a point that no locked attempt picked. The layer drop
makes the same notes further down, and lets no other signature through. -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common
open Common (Layer Nothing)
open Graupel.Proof.Sign (Caps Name Public Reply Top Inner InReply)

section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Whole.Wide Graupel.LastMessage
variable {E : Two.Sign.Engine} {S : Setup E} (R : Two.Up.Held.Rosters S) (C : Caps)
/-- The opened attempts with this μ on which each honest signer sent its last message with the same inputs. -/
def finished (s : Watched) (mu : Bytes) : Set Name := {τ | ∃ e ∈ s.opened, e.2.mu = mu ∧ ∃ d ∈ s.closed,
  d.2.1.rid = e.2.rid ∧ τ = (e.2.rid, d.2.2.2.2) ∧ d.2.2.2.2 ∈ e.2.tries ∧ ∀ k ∈ d.2.1.task.hon R, (k, d.2) ∈ s.closed}
/-- The layer `watch` with another last step: it drops a list that is no longer than the number of finished attempts with
its μ. -/
def counting : Layer (Two.Up.Given S) (Two.Whole.Wide.Call.Reply (C := C) (S := S)) Sign.Output
    (Two.Up.Given S) (Two.Whole.Wide.Call.Reply (C := C) (S := S)) Sign.Output :=
  { watch R C with last := fun o s => o.elim (pure none) fun f =>
      (fun mu => if (finished R s.2 mu).ncard < (unpack f.2.ct).length then some f else none) <$> muBelow s.1 f.1 }
end

/-- The attempts noted so far, the point that each picked, and the attempts whose lock answered. -/
structure Tally where (count : ℕ) (picks : Name → Option Bytes) (locked : List Name)
/-- The notes before the first call. -/
def Tally.start : Tally := ⟨0, fun _ => none, []⟩
/-- A locked attempt picked the point z. -/
def Tally.Spent (s : Tally) (z : Bytes) : Prop := ∃ τ ∈ s.locked, s.picks τ = some z
variable {Z β ρ : Type} {V : Z → Type} (C : Caps)
/-- Code that passes calls on to the ideal signer. -/
abbrev Over (V : Z → Type) (β ρ : Type) := Prog (Sign.Call Z β ⊕ Empty) (Two (Sign.Call.Reply V ρ) Nothing)
/-- The notes after the call x with its reply. -/
def Tally.after (hash : Bytes → Over V β ρ Out) (pk : PK) (s : Tally) :
    (x : Sign.Call Z β) → x.Reply V ρ → Over V β ρ Tally
  | .use (.moment y), some v => if s.count < C.tries then y.m.elim (pure s) fun m => do
      let p := y.cells pk.A (← digest hash pk m) v.1
      let c ← Sign.balls hash (← each 16 fun j => hash (p j))
      pure { s with count := s.count + 1, picks := update s.picks y.τ ((firstGood c).map p) }
    else pure s
  | .use (.lock y), some _ => pure { s with locked := y.τ :: s.locked }
  | _, _ => pure s
/-- Passes a call on and notes the pick of an attempt, at 34 calls of the hash. -/
def tallying (hash : Bytes → Over V β ρ Out) (x : Sign.Call Z β) (s : PK × Tally) :
    Over V β ρ (x.Reply V ρ × PK × Tally) :=
  call (R := Two (Sign.Call.Reply V ρ) Nothing) (Sum.inl x) >>= fun r => (r, s.1, ·) <$> s.2.after C hash s.1 x r
/-- Notes the picks, and outputs the first signature of the list with at most 55 hints at a point that no locked attempt
picked. -/
def sift (E : Sign.Engine) : Layer (Public E) (Reply E) Sign.Output (Public E) (Reply E) Sign.Output :=
  let ora (z : Sign.Top) : Over (Top.Ans E) Sign.Batch Dig (z.Ans E) := call (Sum.inl (Sign.Call.ora z))
  let hash (y : Bytes) := ora (.inl (.inl (.inl (.h y))))
  { σ := PK × Tally, Z := Empty, V := Nothing, ν e := e.elim
    first i := (fun A => (i, ⟨i.rho, A, high i.T⟩, .start)) <$> ora (.inr (.a i.rho))
    host := tallying C hash
    last o s := o.elim (pure none) fun f => (fun mu => ((unpack f.2.ct).find? fun e =>
      ¬ s.2.Spent (mu ++ w1Encode e.1) ∧ weight e.2.h ≤ 55).map fun e => (f.1, e.2)) <$> digest hash s.1 f.1 }
/-- Makes the same notes further down, and drops a signature at a point that a locked attempt picked or with more than 55 hints. -/
def drop : Layer Sign.Given InReply Sign.Output Sign.Given InReply Sign.Output :=
  let hash (y : Bytes) : Over Inner.Ans (Fin 8) Unit Out := call (Sum.inl (Sign.Call.ora (Sum.inl (Sign.Base.h y))))
  { σ := PK × Tally, Z := Empty, V := Nothing, ν e := e.elim
    first i := pure (i, ⟨i.1, i.2.1, high i.2.2⟩, .start)
    host := tallying C hash
    last o s := o.elim (pure none) fun f => (fun r =>
      if ¬ s.2.Spent (r.1 ++ w1Encode r.2.1) ∧ weight f.2.h ≤ 55 then some f else none) <$> recompute hash s.1 f.1 f.2 }
end Graupel.OneMore
