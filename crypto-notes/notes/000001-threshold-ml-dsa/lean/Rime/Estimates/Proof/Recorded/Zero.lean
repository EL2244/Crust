import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {Q α β : Type} {R : Q → Type} {c : Q → Bool} {hash : Bytes → Prog Q R Out}

theorem step_le {p : Prog Q R α} {f : α → Prog Q R β} {n k : ℕ} (h : Law.Calls c p n) (l : n ≤ k) (h' : ∀ a, Law.Calls c (f a) (k - n)) :
    Law.Calls c (p >>= f) k := calls_le h h' (by omega)
theorem calls_digest (h : ∀ y, Law.Calls c (hash y) 1) (k msg) : Law.Calls c (digest hash k msg) 2 :=
  calls_add (h _) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
theorem calls_recompute (h : ∀ y, Law.Calls c (hash y) 1) (k msg s) : Law.Calls c (recompute hash k msg s) 3 :=
  calls_add (calls_digest h ..) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
theorem calls_pointOf (h : ∀ y, Law.Calls c (hash y) 1) (k msg y) : Law.Calls c (pointOf hash k msg y) 7 := by
  unfold pointOf
  cases Strong.sigDecode y with
  | none => exact calls_pure _
  | some s =>
    have v : Law.Calls c (verify hash k msg s) 4 :=
      calls_add (calls_recompute h ..) fun _ => calls_add (m := 0) (h _) fun _ => calls_pure _
    exact calls_add v fun _ => calls_add (m := 0) (calls_recompute h ..) fun _ => calls_pure _
def askF {P : Type} : Ask G P → Bool | .f _ => true | _ => false
theorem calls_lower {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n :=
  Law.calls_mono (calls_via (k := 1) h fun z => calls_call _ (by simp)) (one_mul n).le

end Rime.Estimates.Recorded
