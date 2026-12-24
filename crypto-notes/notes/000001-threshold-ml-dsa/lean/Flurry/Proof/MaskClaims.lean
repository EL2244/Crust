import Flurry.Proof.MaskHost
import Flurry.Statement.Sharing
import Common.Prog
import Common.Oracle
import Common.Basic
/-! # The masks of honest pairs, and the view of a session

Masks of honest pairs cancel in the sum of a session and hide each response but the last. A point b stands for the key
id and the digest of bind. The masks with corrupt parties are known, and the caller puts them into the payload. -/
noncomputable section
open Common
namespace Flurry.Masks
open Classical Finset Function
variable {n : ℕ} {B V : Type} [AddCommGroup V] [Fintype V]

/-- A call names a point b, a set S, a party i and the payload that the masks hide. -/
structure Call (n : ℕ) (B V : Type) where (b : B) (S : Finset (Fin n)) (i : Fin n) (pay : V)
/-- For each point, the set first named with it, the parties that answered and the sum of payload less answer. -/
structure State (n : ℕ) (B V : Type) where (set : B → Option (Finset (Fin n))) (done : B → Finset (Fin n)) (debt : B → V)
def State.empty : State n B V := ⟨fun _ => none, fun _ => ∅, 0⟩
def State.after (s : State n B V) (x : Call n B V) (a : V) : State n B V :=
  ⟨update s.set x.b ((s.set x.b).getD x.S), update s.done x.b (insert x.i (s.done x.b)),
    update s.debt x.b (s.debt x.b + x.pay - a)⟩
/-- The two refusals that a control switches off. -/
inductive Rule | once | oneSet
variable (H : Finset (Fin n)) (off : Option Rule)
/-- The party is an honest party of S, it has not answered at b, and S is the set first named with b. -/
def Passes (x : Call n B V) (s : State n B V) : Prop :=
  x.i ∈ x.S ∩ H ∧ (off ≠ some .once → x.i ∉ s.done x.b) ∧ (off ≠ some .oneSet → (s.set x.b).getD x.S = x.S)
/-- The oracle of masks has a value for each point, lower party and higher party. -/
abbrev Table (n : ℕ) (B V : Type) : B × Fin n × Fin n → Type := fun _ => V
/-- The payload plus the masks with the higher honest parties of S, less those with the lower ones. -/
def real (x : Call n B V) (s : State n B V) : Prog (B × Fin n × Fin n) (Table n B V) (Option V × State n B V) :=
  if Passes H off x s then do
    let m ← each n fun j => if j ∈ (x.S ∩ H).erase x.i then call (x.b, min x.i j, max x.i j) else pure (0 : V)
    let a := x.pay + (∑ j with x.i < j, m j - ∑ j with j < x.i, m j)
    pure (some a, s.after x a)
  else pure (none, s)
/-- A uniform value, but at the last honest party of S, which answers the payload plus the debt. -/
def ideal : Kernel (fun _ : Call n B V => Option V) (State n B V) := fun x s =>
  if Passes H off x s then (fun a => (some a, s.after x a)) <$>
    if x.S ∩ H ⊆ insert x.i (s.done x.b) then pure (x.pay + s.debt x.b) else unif V
  else pure (none, s)
/-- For each program, with any other oracles beside the game, the two worlds give one distribution of the result and the state. -/
def Equal : Prop := ∀ (n : ℕ) (B V : Type) [AddCommGroup V] [Fintype V] (H : Finset (Fin n)) (Z α : Type) (W : Z → Type)
  (ν : (z : Z) → PMF (W z)) (p : Prog (Z ⊕ Call n B V) (Two W fun _ => Option V) α),
  lazy (laws ν fun _ => unif V) (p.serve (hosting (real H none)) .empty) (fun _ => none) =
    lazy ν (p.serve (passing (ideal H none)) .empty) fun _ => none

end Flurry.Masks
