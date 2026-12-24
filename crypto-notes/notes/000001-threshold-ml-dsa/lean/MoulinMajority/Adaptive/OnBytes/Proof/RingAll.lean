import Common.Hops.Proof.On
import Moulin.Proof.Gauss.Four.Base
import MoulinMajority.Adaptive.OnBytes.Proof.RingClashes
import MoulinMajority.Adaptive.OnBytes.Proof.RingCoupled
import MoulinMajority.Adaptive.OnBytes.Proof.RingFails
import MoulinMajority.Adaptive.OnBytes.Proof.RingFair
import MoulinMajority.Adaptive.OnBytes.Proof.RingGuessing
import MoulinMajority.Adaptive.OnBytes.Proof.RingPlanted
import MoulinMajority.Adaptive.OnBytes.Proof.RingUnmatched
/-! # The step for ML-KEM from its parts -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
variable {G : Setup} (k : Kit G)

theorem watch_split {f f₁ f₂ : Bool → Seen G → Prop} (h : ∀ b σ, f b σ → f₁ b σ ∨ f₂ b σ) (B : RingCaller G) :
    (watch k f).chance B ≤ (watch k f₁).chance B + (watch k f₂).chance B := by
  have := splits _ _ _ _ (watch k f₁) B (Bool × Seen G) (fun a σ => pure (a, σ))
    (fun y => decide (f y.1 y.2)) (fun y => decide (f₁ y.1 y.2)) (fun y => decide (f₂ y.1 y.2)) (fun y hy => by simpa using h _ _ (by simpa using hy))
  exact this
theorem watch_none (B : RingCaller G) : (watch k fun _ _ => False).chance B = 0 := by
  simp only [watch, decide_false]; exact Shared.Gauss.Four.chance_false ..
theorem watch_sum (f : Party G × Party G → Seen G → Prop) (S : Finset (Party G × Party G)) (B : RingCaller G) :
    (watch k fun _ σ => ∃ p ∈ S, f p σ).chance B ≤ ∑ p ∈ S, (watch k fun _ σ => f p σ).chance B := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, false_and, exists_false, sum_empty]; exact (watch_none k B).le
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact (watch_split k (f₁ := fun _ σ => f a σ) (f₂ := fun _ σ => ∃ p ∈ S, f p σ) (fun _ σ h => by simpa using h) B).trans (add_le_add le_rfl ih)
theorem watch_ring (B : RingCaller G) : (watch k fun b σ => b ∧ Sound σ.s).chance B ≤ (ring k true).chance B := by
  refine on_le _ (fun _ s t => s.s = t) (fun g F F' h => ?_) (fun g x s t F F' r h => ?_) (fun g a s t r => ?_) B
  · rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; rw [fixed_map, avg_map]; exact avg_le_avg fun r _ => h _ _ _ rfl
  · subst r; refine le_of_eq (congrArg (fun b => fixed g (pure b) true) ?_); cases a <;> simp [Sound, Spread, Tried]
theorem ringed_of (c1 : Coupled) (c2 : Unmatched) (c3 : Fails) (c4 : Clashes) (c5 : Planted) (c6 : Guessing) : Ringed := fun G k B c len fair calls => by
  have t1 := c1 G k B
  have t2 := watch_split k (f := fun b σ => b ∨ ¬ Matched σ.l) (f₁ := fun b σ => b ∧ Sound σ.s)
    (f₂ := fun _ σ => ¬ Matched σ.l ∨ ¬ Sound σ.s) (fun b σ h => by tauto) B
  have t3 := watch_split k (f := fun _ σ => ¬ Matched σ.l ∨ ¬ Sound σ.s)
    (f₁ := fun _ σ => (¬ Matched σ.l ∨ Tried σ.s) ∧ ¬ Failed k σ.s ∧ Spread σ.s ∧ ∀ p ∈ k.pairs, ¬ Found p (σ.snap p))
    (f₂ := fun _ σ => Failed k σ.s ∨ ¬ Spread σ.s ∨ ∃ p ∈ k.pairs, Found p (σ.snap p)) (fun b σ h => by
      by_contra n; simp only [not_or, not_and, not_forall, not_not, not_exists] at n
      obtain ⟨p, hp, f⟩ := n.1 (by unfold Sound at h; tauto) n.2.1 n.2.2.1
      exact n.2.2.2 p hp f) B
  have t4 := watch_split k (f := fun _ σ => Failed k σ.s ∨ ¬ Spread σ.s ∨ ∃ p ∈ k.pairs, Found p (σ.snap p)) (fun b σ h => h) B
  have t5 := watch_split k (f := fun _ σ => ¬ Spread σ.s ∨ ∃ p ∈ k.pairs, Found p (σ.snap p)) (fun b σ h => h) B
  have t6 := watch_sum k (fun p σ => Found p (σ.snap p)) k.pairs B
  have t7 : ∑ p ∈ k.pairs, (watch k fun _ σ => Found p (σ.snap p)).chance B ≤
      ∑ p ∈ k.pairs, (ManyKeys.cca k.K Unit k.r ((toKem k p).run B) + 4 * c / 2 ^ 256) := sum_le_sum fun p _ => by
    have a := c5 G k B len fair p; have b := c6 G k B len fair p c calls
    have := le_abs_self ((ManyKeys.game k.K Unit k.r true).chance ((toKem k p).run B) - (ManyKeys.game k.K Unit k.r false).chance ((toKem k p).run B))
    unfold ManyKeys.cca; linarith
  have t8 := watch_ring k B
  have u2 := c2 G k B len fair; have u3 := c3 G k B len fair; have u4 := c4 G k B len fair
  unfold placeTerms; linarith
end MoulinMajority.Adaptive.OnBytes.Linking.Rg
namespace MoulinMajority.Adaptive.OnBytes.Linking
theorem ringed : Ringed := Rg.ringed_of Rg.coupled Rg.unmatched Rg.fails Rg.clashes Rg.planted Rg.guessing
end MoulinMajority.Adaptive.OnBytes.Linking
