import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassOwn
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Circuit.Base1
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Common
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool}
  {c : Q' ⊕ L.Z → Bool}

theorem own_left (left : L.σ → ℕ) (n : ℕ) (first : ∀ i, Law.Spends c (L.first i) n fun y r => left y.2 ≤ r)
    (host : ∀ x s, ¬ o x → Law.Spends c (L.host x s) (left s) fun y r => left y.2 ≤ r)
    (last : ∀ a s, Law.Calls c (L.last a s) (left s)) (A : I → Prog Q R α) : L.Own o c A n := by
  have mine (p : Prog Q R α) : ∀ s, L.Mine o c p s (left s) := by
    induction p with
    | ret a => exact last a
    | draw p k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Layer.Mine
      split_ifs with h
      · exact fun r => ih r s
      · exact (host x s h).imp fun r m e => Pass.mine_mono (ih r.1 r.2) e
  exact fun i => (first i).imp fun y m e => Pass.mine_mono (mine _ _) e
theorem own_zero (w : L.Steps o c (fun _ => True) 0) (A : I → Prog Q R α) : L.Own o c A 0 :=
  own_left (fun _ => 0) 0 (fun i => (w.first i).imp fun _ _ _ => Nat.zero_le _)
    (fun x s h => (w.host x s h trivial).imp fun _ _ _ => Nat.zero_le _) (fun a s => w.last a s trivial) A
end MoulinMajority.AllKeys
