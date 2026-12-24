import Graupel.Statement.LastMessage.Spare
open Graupel.LastMessage Graupel.Proof.Sign
/-! # Graupel: the key-only forger that writes no point, one point or all 16 points of an attempt

The forger is that of Spare with one more step, which takes writes back. An attempt that is rejected in advance has no
written point. Otherwise, if the attempt picked a challenge and the true hash gives a good challenge at one of its 16
points, the picked value moves to that point, and it is the only written one. In the other cases all 16 values stay
written. A forgery at a point other than the pick is lost only in these last cases. The true hash gives no good challenge
with chance at most (1 - 0.0349) ^ 16 on almost all tables, which is under 0.5676, so the factor 2 ^ 1.21 of Spare covers this loss too. A step
makes at most 66 oracle calls. -/
noncomputable section
namespace Graupel.OneMore
open Classical Finset Function Common
open Common (Layer)
open Graupel.Proof.Sign
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Engine) (up : (z : Proof.Sign.Inner) → Prog Q R z.Ans)

/-- An attempt r wrote values at its points y and picked one of them. If the true hash gives a good challenge at the
point j, the picked value moves to that point, and the other points are left unwritten. -/
def mend (set : Cover) (y : Fin 16 → Bytes) (r : Vec 6 Fq × Option Held × Cover) (j : Option (Fin 16)) :
    Vec 6 Fq × Option Held × Cover :=
  match r.2.1, j with
  | some h, some j => (r.2.2 (y h.2.1.pick)).elim r fun v =>
      (r.1, some (h.1, { h.2.1 with pick := j }, h.2.2), update (LastMessage.erase set y) (y j) (some v))
  | _, _ => r
/-- The simulator that rejects in advance, which then reads the true hash at the attempt's points and mends its writes. -/
def single (k : Proof.Sign.Plain) : Code R Inner.Ans E.Block (Fin 8) Unit Cover :=
  let c := sparing C E up k
  { c with
    opens := fun x mu b set => do
      let r ← c.opens x mu b set; let y := x.cells k.pk.A mu r.1
      let u ← each 16 fun j => up (.inl (.h (y j)))
      (fun c => mend set y r (firstGood c)) <$> balls (Proof.Sign.read up set) u }
/-- The forger gets the seed, the matrix and t of a stock key, and outputs the adversary's forgery unchanged. -/
def toForger : Layer Given InReply Output ((Rho × Mat) × Vec 6 Fq) (fun _ : Bytes => Out) (Bytes × Sig) :=
  { Graupel.toForger C E with host := hosting C (single C E outer) (·.pk) }
end Graupel.OneMore
