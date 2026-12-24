import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Proof.LinkMachJoin
import MoulinMajority.Proof.LinkStepIdeal
open Common.Hop MoulinMajority.Linking MoulinMajority.Linking.Mch
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove
open Common (Game)
open Common.Hop (play)
open Moulin.Proof.Box (Ora X)
variable {I Q Z σ α β : Type} {R : Q → Type} {V : Z → Type}

theorem on_union [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    {l l₁ l₂ : α → σ → Prog Z V Bool} (u : ∀ g a s, fixed g (l a s) true ≤ fixed g (l₁ a s) true + fixed g (l₂ a s) true)
    (A : I → Prog Q R α) : (Game.on ν f h l).chance A ≤ (Game.on ν f h l₁).chance A + (Game.on ν f h l₂).chance A := by
  have e (l : α → σ → Prog Z V Bool) (g) : fixed g (play f h l A) true =
      avg (fixed g (f >>= fun y => (A y.1).serve h y.2)) fun r => fixed g (l r.1 r.2) true := by
    rw [← bind_true, ← fixed_bind]; exact congrArg (fixed g · true) (Law.bind_assoc ..).symm
  rw [chance_on, chance_on, chance_on]
  refine ((fixes _ _ _ _ _ _ _ ν f h l A).2.2 _ (play f h l₁ A) (play f h l₂ A) 1 0 (by simp) (by simp) fun g => ?_).trans
    (le_of_eq (by simp))
  rw [e, e, e, add_zero, one_mul]
  unfold avg
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun r => (mul_le_mul_right (u g r.1 r.2) _).trans_eq (mul_add ..)

theorem fixed_drawless (g : (z : Z) → V z) {p : Prog Z V β} (h : Drawless p) : ∃ b, fixed g p = PMF.pure b := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw q k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem cover_of (g : (z : Z) → V z) {p p₁ p₂ : Prog Z V Bool} (d : Drawless p ∧ Drawless p₁ ∧ Drawless p₂)
    (c : true ∈ (fixed g p).support → true ∈ (fixed g p₁).support ∨ true ∈ (fixed g p₂).support) (E : Bool → Bool)
    (mono : E false → E true) : (fixed g p).map E true ≤ (fixed g p₁).map E true + (fixed g p₂).map E true := by
  obtain ⟨b, e⟩ := fixed_drawless g d.1
  obtain ⟨b₁, e₁⟩ := fixed_drawless g d.2.1
  obtain ⟨b₂, e₂⟩ := fixed_drawless g d.2.2
  simp only [e, e₁, e₂, PMF.mem_support_pure_iff, PMF.pure_map, PMF.pure_apply] at c ⊢
  revert c mono
  cases b <;> cases b₁ <;> cases b₂ <;> cases E false <;> cases E true <;> simp

variable {G : Setup} {last l₁ l₂ : α → State G → X Bool}
  (c : ∀ g a s, true ∈ (fixed g (last a s)).support → true ∈ (fixed g (l₁ a s)).support ∨ true ∈ (fixed g (l₂ a s)).support)
  (d : ∀ a s, Drawless (last a s) ∧ Drawless (l₁ a s) ∧ Drawless (l₂ a s))
include c d
theorem shut_union (k : Kit G) (B : ByteAdversary G α) :
    (shut k).chance ((above k last).run B) ≤ (shut k).chance ((above k l₁).run B) + (shut k).chance ((above k l₂).run B) := by
  have run (l : α → State G → X Bool) :
      (above k l).run B = (core l).run ((vault false _ α).run ((wire k α).run B)) := by rw [above, composes, composes]
  rw [run, run, run, shut_eq, shut_eq, shut_eq]
  refine on_union _ _ _ (fun g a s => ?_) _
  have e (p : X Bool) : fixed g (onOra p) = fixed (fun z => g (.inl z)) p := fixed_via _ _ _ (fun _ => rfl) p
  simp only [fixed_map, e]
  exact cover_of _ (d a _) (c _ a _) _ (by simp only [Log.verdict]; cases s.2.2.bad <;> simp)
end MoulinMajority.WithoutKeyFile.OnBytes
