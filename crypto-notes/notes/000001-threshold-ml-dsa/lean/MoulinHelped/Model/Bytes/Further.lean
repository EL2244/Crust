import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Claims
/-! # Two further claims on bytes, and a test of pair keys

Oracle calls are forwarded with no draw, and the solvers under the wire make counted calls. A last test finds two honest
holders of one key whose pair keys differ. The combined claim reads it. -/
open Common.Hop MoulinMajority.Reduction
noncomputable section
namespace MoulinHelped.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped
open Common (Layer Game Nothing Gains Sends)
open Shared.Gauss (selfTarget)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

/-- A program that makes no draw. -/
def Drawless {Q : Type} {R : Q → Type} {β : Type} : Prog Q R β → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, Drawless (k r)
/-- An oracle call is answered by a fixed program with no draw and at most two calls, at points that the call fixes. -/
def OraclesForwarded : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool) (x : ByteMove G), x.isOra →
  ∃ (pts : List (onBytes k last).Z) (p : Prog (Empty ⊕ (onBytes k last).Z) (Two Nothing (onBytes k last).V) x.Reply),
    pts.length ≤ 2 ∧ Drawless p ∧ Law.Calls (fun _ => true) p 2 ∧
    Law.Calls (fun y => y.elim (fun _ => true) fun z => decide (z ∉ pts)) p 0 ∧
    ∀ s, (onBytes k last).host x s = (·, s) <$> p

abbrev reducer (k : Kit G) (α : Type) := (wire k α).comp ((vault true (Party G → Bytes) α).comp (relay k α))
def storeData (s : HiddenStore G) : List (ℕ × Bytes) × List (Place × Stated × ℕ) := (s.disclosed, s.fixed)
/-- The oracle calls of the lattice solvers under the reduction, and of the solver of ML-KEM. -/
def SolverCalls : Prop := ∀ (G : Setup) (k : Kit G) κ, k.Ok → let C := G.caps
  let up (A) := (keyFree C).run ((oneKey C κ).run ((simulator G).run (reduced (k := k) A)))
  Solver ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))))) isOra (fun _ => false)
    (fun A => (toMLWE C).run (up A)) (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2) 4 (2 ^ 41 + (2 ^ 30 + 1) * 4522) False ∧
  Solver ((reducer k Win).comp ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))))) isOra (fun _ => true)
    (fun A => (toSelfTarget C).run (up A)) (fun s => (storeData s.1.2.2, (), (), (s.2.2.2.1.1, s.2.2.2.1.2.1), s.2.2.2.2.set))
    (Chain.Written C ·.2.2.2.2) 4 (2 ^ 41 + (2 ^ 30 + 1) * 4522) False ∧
  (∀ A : ByteAdversary G Win, (∀ i, Leaves (fun o => ¬ o matches Win.forged ..) (A i)) → selfTarget ((toSelfTarget C).run (up A)) = 0) ∧
  ∀ (α : Type) (last : α → State G → X Bool) n h, (∀ a s, Law.Calls (fun _ => true) (last a s) 1024) →
    Solver ((above k last).comp ((safe k false).comp (toKem k n h))) isOra (fun _ => false)
      (fun A => (toKem k n h).run ((safe k false).run ((above k last).run A))) (fun _ => ()) (fun _ => True) 2 (2 ^ 40) False

/-- Two stored shares of one name at two honest parties. -/
def SameKey (x y : Party G × Bytes × KeyInfo × (Party G → ℕ)) : Prop := x.1 ∉ G.corrupt ∧ y.1 ∉ G.corrupt ∧ x.1 ≠ y.1 ∧ x.2.1 = y.2.1
/-- Two such parties hold different pair keys for each other. -/
def Unequal (w : Wires G) (s : Safe G) : Prop := ∃ x ∈ w.stored, ∃ y ∈ w.stored, SameKey x y ∧
  s.pairs.getD (x.2.2.2 y.1) [] ≠ s.pairs.getD (y.2.2.2 x.1) []
/-- A call from the wire to the safe. -/
def askSec (x : SecretCall G) (h : x.kept = false) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) x.Reply :=
  .ask (.inl (.sec x h)) .ret
/-- A final test that tags one fresh input under each such pair of keys. -/
def probe (w : Wires G) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bool := do
  let u ← fresh 64
  (·.any id) <$> ((w.stored ×ˢ w.stored).filter fun p => SameKey p.1 p.2).mapM fun p => do
    let τ ← askSec (.tag (p.1.2.2.2 p.2.1) [text "keyed", u]) rfl
    (!·) <$> askSec (.check (p.2.2.2.2 p.1.1) [text "keyed", u] τ) rfl
def wireKeyed (k : Kit G) (α : Type) :
    Layer (Party G → Bytes) (Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) Bool :=
  { wire k α with last := fun _ s => probe s }
def aboveKeyed (k : Kit G) (α : Type) :=
  (wireKeyed k α).comp ((vault false (Party G → Bytes) Bool).comp (core fun b _ => pure b))
end MoulinHelped.ByteMove
