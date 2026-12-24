import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def Depth : ℕ → PartySteps G O Q R β → Prop
  | _, .done _ => True
  | _, .fail => True
  | 0, .send _ _ => False
  | d + 1, .send _ k => ∀ r l, Depth d (k r l)
  | d, .ask _ k => ∀ y, Depth d (k y)

theorem Depth.mono : ∀ {d d' : ℕ} {p : PartySteps G O Q R β}, Depth d p → d ≤ d' → Depth d' p
  | _, _, .done _, _, _ => trivial
  | _, _, .fail, _, _ => trivial
  | 0, _, .send _ _, h, _ => h.elim
  | d + 1, d' + 1, .send _ k, h, hle => fun r l => Depth.mono (h r l) (by omega)
  | d + 1, 0, .send _ _, _, hle => absurd hle (by omega)
  | _, _, .ask _ k, h, hle => fun y => Depth.mono (h y) hle

theorem Depth.bind {d d' : ℕ} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (hp : Depth d p) (hf : ∀ a, Depth d' (f a)) :
    Depth (d + d') (p.bind f) := by
  induction p generalizing d with
  | done a => exact (hf a).mono (by omega)
  | fail => trivial
  | send m k ih =>
    cases d with
    | zero => exact hp.elim
    | succ d => rw [show d + 1 + d' = d + d' + 1 by omega]; exact fun r l => ih r l (hp r l)
  | ask x k ih => exact fun y => ih y (hp y)

theorem Depth.after_not_fly : ∀ {d : ℕ} {p : PartySteps G O Q R β}, Depth d p → ∀ γ : List (Got G), d ≤ γ.length →
    ∀ m k, p.after γ ≠ .send m k
  | _, .done _, _, γ, _, m, k => by rw [PartySteps.after_done]; simp
  | _, .fail, _, γ, _, m, k => by rw [PartySteps.after_fail]; simp
  | 0, .send _ _, h, _, _, _, _ => h.elim
  | d + 1, .send _ k, h, [], hl, _, _ => absurd hl (by simp)
  | d + 1, .send _ k, h, r :: γ, hl, m, k' => by
    rw [PartySteps.after_fly_cons]; exact Depth.after_not_fly (h r.1 r.2) γ (by simp at hl; omega) m k'
  | _, .ask _ k, _, γ, _, m, k' => by rw [PartySteps.after_ask]; simp
end MoulinMajority.Witness
