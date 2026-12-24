import Quant.TestQuery
import Signer.Stmt
/-! Definitions for the claims that fix the meaning of the quantum model. -/
namespace MlDsa.Quant
open Skel Skel.Q Classical
variable {X Y Q A α : Type} {R : Reg X Y}

/-- A path through an algorithm, with its classical queries and the lists of its calls in superposition. With any it also
follows coins of weight 0. -/
inductive Path (any : Bool) : QP R Q A α → List (Q ⊕ Table X Y) → Prop
  | stop (T) : Path any T []
  | ask (q k a l) : Path any (k a) l → Path any (.ask q k) (.inl q :: l)
  | coin {β : Type} (d : Dist β) (k b l) : any ∨ d.Supp b → Path any (k b) l → Path any (.coin d k) l
  | meas {β : Type} (I : Ins R β) (k o l) : Path any (k o) l → Path any (.meas I k) l
  | qry (u k l) : Path any k l → Path any (.qry u k) (.inr u :: l)
/-- The measurement of all registers in the basis. -/
noncomputable def basis (R : Reg X Y) : Ins R R.B := ⟨R.uB, fun o b c => if o = c ∧ o = b then 1 else 0, fun v => le_of_eq' <|
  lsum_congr fun o _ => (lsum_congr fun b _ => by
    have e : R.app (fun b c => if o = c ∧ o = b then 1 else 0) v b = if o = b then v o else 0 :=
      (lsum_congr fun c _ => by by_cases h : o = c <;> by_cases g : o = b <;> simp [h, g] <;> split <;> simp).trans
        (lsum_ite_eq R.nodup (R.all o) fun c => if o = b then v c else 0)
    rw [e]; split <;> simp).trans (lsum_ite_eq R.nodup (R.all o) fun _ => v o * v o)⟩
/-- n calls in superposition, and then T. -/
def calls (T : QP R Q A α) : Nat → QP R Q A α
  | 0 => T
  | n + 1 => .qry [] (calls T n)
end MlDsa.Quant

namespace MlDsa.Signer
open Skel Skel.Q Quant.Test
variable {X : Type} (run : X → Exec) (p : Bool → XQ)
/-- The chance to tell, in the game of the signer, the parity of the first bits of the oracle at p false and p true. -/
noncomputable def tells : Prog (Cmd × X) Ans Bool → Rat :=
  Processor.wins (fun w c => step (run c.2) w c.1) {} fun o _ => check p o
/-- The algorithm of Deutsch, with a classical command between the first gate and the call. -/
noncomputable def deutsch (x : X) : QP (reg p) (Cmd × X) Ans Bool :=
  .meas (prep p) fun _ => .ask (.expose 1, x) fun _ => .qry [] (.meas (out p) .ret)
/-- A signer that faults when it is called with the parity, and the adversary that finds the parity and calls it. -/
def fragile (o : Bool) : Exec := fun _ _ => (check p o).map fun b => if b then [.fault] else []
noncomputable def breaker : QP (reg p) (Cmd × Bool) Ans Forgery :=
  (deutsch p false).bind fun o => .ask (.make, o) fun _ => .ret (0, [], [])
/-- The reduction that aborts. -/
def idle (G : Reg XQ Problems.Y) : QRed :=
  ⟨⟨XQ, fun _ => none, G, fun _ _ => .ofProg .fail, fun _ _ _ => .ofProg .fail⟩, fun _ => .ofProg .fail⟩
end MlDsa.Signer
