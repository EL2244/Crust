import Graupel.Statement.Claim
import Graupel.Statement.LastMessage.Spare
import Graupel.Statement.Release.Game
/-! # Graupel: the layers that the count at a true release changes

The reductions are those of the claim that counts at the first online round, with four changes. The forger is that of the
count at the last message (LastMessage.Spare). The reduction to the PRF keeps the game's record. Each reduction that plays the ideal signer lists the messages whose lock opened, and its
last step reads that list in place of the list of all opened messages. The layer above the ideal signer reports a false
value where the honest signers' builds give different inputs to the pads of the lock. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open Graupel.Proof

/-- The layer L with a record that its steps do not read, and with another last step. next gives the record after a call
from the state before it and the reply with the state after it. -/
def recorded {I Q α β I' Q' α' β' ν : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (start : ν)
    (next : (x : Q) → L.σ → R x × L.σ → ν → ν) (last : β → L.σ → ν → Prog (Q' ⊕ L.Z) (Two R' L.V) β') :
    Layer I R β I' R' β' where
  σ := L.σ × ν
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := (fun y => (y.1, y.2, start)) <$> L.first i
  host x s := (fun r => (r.1, r.2, next x s.1 r s.2)) <$> L.host x s.1
  last a s := last a s.1 s.2

/-- The reduction to the PRF. It holds the shares of all parties, keeps the game's record and returns the game's verdict. -/
def toPrf {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) :
    Layer (Given E) (Moves F T N) (Forgery types) Unit PrfCall.Ans Bool :=
  recorded (Graupel.toPrf F T N .opened C) [] (fun x s r l => entries F T N s.1 x r.1 ++ l)
    fun f s l => (fun b => decide b) <$> (goal F T N l f s.1).via fun z => call (Sum.inr z)

/-! ## The ideal signer -/
section
open Graupel.Proof.Sign
variable {Z γ ρ β κ σ I I' Q' : Type} {V : Z → Type} {R' : Q' → Type}
/-- The value μ of each attempt that was opened, and the values μ of the attempts whose lock opened. -/
structure Freed where (mu : Name → Bytes) (freed : List Bytes)
/-- The empty record. -/
def Freed.start : Freed := ⟨fun _ => [], []⟩
/-- The record after the call x, which leads from the tries t to the tries t'. An opening notes the newest μ, and a call of
the lock lists the attempt's μ if the reported value is true and the bit accepts. -/
def Freed.next (n : Freed) (t t' : Tries β) : Sign.Call Z γ → Freed
  | .use (.moment x) => match t.stage x.τ with
    | .new => { n with mu := update n.mu x.τ (t'.mus.headD []) }
    | _ => n
  | .use (.lock x) => match t.stage x.τ with
    | .ready c a z => if Sign.Released x (c, a, z) then { n with freed := n.mu x.τ :: n.freed } else n
    | _ => n
  | _ => n
/-- The state with l as its list of values μ. -/
def relisted (s : κ × Tries β × σ) (l : List Bytes) : κ × Tries β × σ := (s.1, { s.2.1 with mus := l }, s.2.2)
/-- The layer L, which plays the ideal signer, with the record. Its last step reads the list of released messages. The
state of L is a triple with the attempts in the middle, and view and back are the identity on it. -/
def noted (L : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' Bool) (view : L.σ → κ × Tries β × σ)
    (back : κ × Tries β × σ → L.σ) : Layer I (Sign.Call.Reply (β := γ) V ρ) Sign.Output I' R' Bool :=
  recorded L Freed.start (fun x s r n => n.next (view s).2.1 (view r.2).2.1 x)
    fun o s n => L.last o (back (relisted (view s) n.freed))
end
/-- The reduction to ring-LWE under the opening key. -/
def toOpening := noted Graupel.toOpening id id
/-- The reduction to circular security. -/
def toCircular := noted Graupel.toCircular id id
/-- The reduction to the generator. -/
def toBlocks (C : Sign.Caps) (E : Two.Sign.Engine) := noted (Reductions.toBlocks C E) id id
/-- The layer over the lock's game. -/
def toLock (C : Sign.Caps) (E : Two.Sign.Engine) := noted (Reductions.toLock C E) id id

/-! ## The layer above the ideal signer -/
section
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
variable {E : Two.Sign.Engine} {Y : Type}
/-- What the build of party j gives to the pad of the lock: its encryption of v, and the second halves of its five products. -/
def lockData (S : Setup E) (T : Up.Table E) (h : Up.Kept Y) (l' : Fin P4) (j : Party) : S.Ct × (Fin 5 → S.R) :=
  let b := S.eval T h.α; let ct := S.ctL j T b h.x.k h.c
  (ct, fun k => (S.switched j T (S.ctD ct l') (S.ctB j T b h.x.k (rangeOf l')) k).2)
/-- The builds of all honest signers of the attempt give the same input to the pad of the lock. -/
def Agreed (S : Setup E) (T : Up.Table E) (h : Up.Kept Y) (l' : Fin P4) : Prop :=
  ∀ j ∈ h.x.set \ S.bad, ∀ j' ∈ h.x.set \ S.bad, lockData S T h l' j = lockData S T h l' j'
variable {S : Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ)
/-- The value that the layer reports below for the attempt τ: l' if the builds agree, and else v + 1, which is false. -/
def reported (s : Up.Table E × Held.State S (Option (Fin P4))) (τ : Sign.Name) (l' : Fin P4) : Fin P4 :=
  ((s.2.t.stage τ).live).elim l' fun h =>
    if Agreed (R.at h.y.2.1) (Up.Held.added s.1 s.2.e) h l' then l' else h.y.1.getD 0 + 1
/-- The layer Reductions.toSign, with one change at step W3. If two honest builds give different inputs to the pad of the
lock, the pads do not cancel, and the layer above drops the sum of the locks. This layer then asks for the lock at a
false value, so that the ideal signer releases nothing. To compare the inputs it forms the two encryptions and the five
products of each honest signer. -/
def toSign (α : Type) : Layer (Sign.Public E) (Held.Call.Reply (S := S)) α (Sign.Public E) (Sign.Reply E) α :=
  { Reductions.toSign R C H α with
    host := fun
      | .sum (.close τ l') r off, s => (Reductions.toSign R C H α).host (.sum (.close τ (reported R s τ l')) r off) s
      | x, s => (Reductions.toSign R C H α).host x s }
end
end Graupel.Release
