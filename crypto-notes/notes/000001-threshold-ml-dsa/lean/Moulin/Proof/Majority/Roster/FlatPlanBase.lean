import Moulin.Proof.Layer.Prim.Law
open Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Marking
open Classical Common
open scoped ENNReal
variable {β γ β' γ' : Type}

def Couples (p : PMF β) (q : PMF γ) (r : β → γ → Prop) : Prop :=
  ∀ F F' : _ → ℝ≥0∞, (∀ a b, r a b → F a ≤ F' b) → avg p F ≤ avg q F'
theorem avg_bind' (p : PMF β) (f : β → PMF γ) (F : γ → ℝ≥0∞) : avg (p.bind f) F = avg p fun a => avg (f a) F := Tool.Hyb.avg_bind' ..
theorem avg_map' (p : PMF β) (f : β → γ) (F : γ → ℝ≥0∞) : avg (p.map f) F = avg p fun a => F (f a) := Tool.Hyb.avg_map ..
theorem avg_le_on {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ a ∈ p.support, F a ≤ F' a) : avg p F ≤ avg p F' :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases e : p a = 0
    exacts [by simp [e], mul_le_mul_right (h a e) _]
theorem avg_const' (p : PMF β) (c : ℝ≥0∞) : avg p (fun _ => c) = c := by
  rw [avg, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
variable {p : PMF β} {q : PMF γ} {r r' : β → γ → Prop}
theorem Couples.mono (h : Couples p q r) (hr : ∀ a b, r a b → r' a b) : Couples p q r' :=
  fun F F' e => h F F' fun a b x => e a b (hr a b x)
theorem Couples.bind {k : β → PMF β'} {k' : γ → PMF γ'} {u : β' → γ' → Prop} (h : Couples p q r)
    (hk : ∀ a b, r a b → Couples (k a) (k' b) u) : Couples (p.bind k) (q.bind k') u := fun F F' e => by
  rw [avg_bind', avg_bind']; exact h _ _ fun a b x => hk a b x F F' e
theorem Couples.map {k : β → β'} {k' : γ → γ'} {u : β' → γ' → Prop} (h : Couples p q r)
    (hk : ∀ a b, r a b → u (k a) (k' b)) : Couples (p.map k) (q.map k') u := fun F F' e => by
  rw [avg_map', avg_map']; exact h _ _ fun a b x => e _ _ (hk a b x)
theorem Couples.pure {a : β} {b : γ} (h : r a b) : Couples (.pure a) (.pure b) r := fun F F' e => by
  rw [avg_pure, avg_pure]; exact e a b h
theorem Couples.same (p : PMF β) : Couples p p Eq := fun _ _ e => avg_le_on fun a _ => e a a rfl
theorem Couples.right {a : β} (h : ∀ b ∈ q.support, r a b) : Couples (.pure a) q r := fun F F' e => by
  rw [avg_pure, ← avg_const' q (F a)]; exact avg_le_on fun b hb => e a b (h b hb)
theorem Couples.left (h : Couples p q r) : Couples p q fun a b => r a b ∧ a ∈ p.support := fun F F' e => by
  refine (avg_le_on (F' := fun a => if a ∈ p.support then F a else 0) fun a ha => (if_pos ha).ge).trans (h _ _ fun a b x => ?_)
  split_ifs with ha
  exacts [e a b ⟨x, ha⟩, zero_le]
end MoulinUnaided.Whole.Marking
