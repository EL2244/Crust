import Gyre.Async.Proof.Signing.Twin
open Gyre.Async.Both.Move
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

structure Move₂ (K A P : Type) where
  (lay : Sid P A → List Shape → List Val) (lag : Sid P A → ℕ → K) (Δ : Sid P A → ℕ → ℕ → Val → A)
  (hon : Sid P A → ℕ → Bool) (δ : Sid P A → Step → ℕ → ℕ → ℕ → A) (salt : Sid P A → Step → ℕ → ℕ → ℕ)
namespace Move₂
variable (μ : Move₂ K A P)
def share (s : Sid P A) (j : ℕ) (sh : Share A) : Share A :=
  sh.mapIdx fun k y => (y.1 + μ.Δ s 1 j (.share k), y.2 + μ.Δ s 1 j (.opn k))
def pts (s : Sid P A) (i j : ℕ) (H : Header P A) (xs : List A) : List A :=
  xs.mapIdx fun n y => y + μ.lag s j • μ.Δ s H.b i ((μ.lay s H.prev).getD n (.a 0))
def vec (s : Sid P A) (st : Step) (j k : ℕ) (xs : List A) : List A :=
  if μ.hon s j && μ.hon s k then xs.mapIdx fun u y => y + μ.δ s st j k u else xs
def entry (s : Sid P A) (st : Step) (j k : ℕ) (h : List A × ℕ) : List A × ℕ :=
  (μ.vec s st j k h.1, if μ.hon s j && μ.hon s k && !h.1.isEmpty then Equiv.swap (μ.salt s st j k) 0 h.2 else h.2)
def hashes (s : Sid P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ)) : List (List A × ℕ) :=
  hs.mapIdx fun k h => μ.entry s st j (k + 1) h
def proof (s : Sid P A) (st : Step) (j : ℕ) (pf : Proof P A) : Proof P A := { pf with hashes := μ.hashes s st j pf.hashes }
def pay (s : Sid P A) (j k : ℕ) : Pay P A → Pay P A
  | .mulVec st xs salt => .mulVec st (μ.entry s st j k (xs, salt)).1 (μ.entry s st j k (xs, salt)).2
  | .proof st pf => .proof st (μ.proof s st j pf)
  | .proofEcho st run h pf => .proofEcho st run h (μ.proof s st h pf)
  | y => y
def msg : Msg P A → Msg P A
  | .frame fr => .frame { fr with pay := μ.pay fr.sid fr.src fr.dst fr.pay }
  | y => y
def fact (posn : Sid P A → ℕ) : Fact P A → Fact P A
  | .joined s j sh => .joined s j (μ.share s j sh)
  | .pts s i H xs => .pts s i H (μ.pts s i (posn s) H xs)
  | .made s l y => .made s l (μ.pay s (posn s) l y)
  | .sent s l y => .sent s l (μ.pay s (posn s) l y)
  | .got s h y => .got s h (μ.pay s h (posn s) y)
  | .proved s st run j pf => .proved s st run j (μ.proof s st j pf)
  | .proofEchoed s st run j pf => .proofEchoed s st run j (μ.proof s st j pf)
  | .proofHeld s st run j pf => .proofHeld s st run j (μ.proof s st j pf)
  | .endsOn s st run j pf => .endsOn s st run j (μ.proof s st j pf)
  | .took s st j k ds pf xs => .took s st j k ds (μ.proof s st j pf) (μ.vec s st j k xs)
  | y => y
def proc (x : Proc P A) : Proc P A := { x with mem := x.mem.map (μ.fact (position x)) }
def state (σ : State P A) : State P A :=
  { σ with procs := σ.procs.map μ.proc, net := σ.net.map fun y => { y with x := (y.x.1, μ.msg y.x.2) } }
def act (x : Proc P A) : Local P A → Local P A
  | .send s l y => .send s l (μ.pay s (position x s) l y)
  | .arith (.mulSend s st salts) => .arith (.mulSend s st (salts.mapIdx fun k v =>
      if μ.hon s (position x s) && μ.hon s (k + 1) then 0 else v))
  | b => b
end Move₂

def Runs₂ : Local P A → Prop
  | .out (.holdOut ..) => True
  | .out _ => False
  | _ => True
end Gyre.Async.Both
