import Common.Hops.Proof.LawVia
import MoulinMajority.Model.Bytes.Encoding
import MoulinMajority.Proof.ByteSplit
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Defer
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Engine (nth)
open scoped ENNReal
variable {α β : Type}

theorem joint (p : PMF α) (f : α → β) (F : β → α → ℝ≥0∞) :
    avg p (fun a => F (f a) a) = avg (p.map f) fun b => avg (given p (f · = b)) (F b) := by
  conv_lhs => rw [Byte.split_law p f]
  rw [avg_bind]
  have same (b) (m : b ∈ (p.map f).support) : avg (given p (f · = b)) (fun a => F (f a) a) = avg (given p (f · = b)) (F b) := by
    obtain ⟨a, ma, e⟩ := (PMF.mem_support_map_iff ..).1 m
    have s (x) (mx : x ∈ (given p (f · = b)).support) : f x = b := by
      unfold given at mx
      rw [dif_pos ⟨a, e, ma⟩, PMF.mem_support_filter_iff] at mx; exact mx.1
    exact le_antisymm (avg_le_avg fun x mx => (by rw [s x mx])) (avg_le_avg fun x mx => (by rw [s x mx]))
  exact le_antisymm (avg_le_avg fun b m => (same b m).le) (avg_le_avg fun b m => (same b m).ge)
def mark (c : Prop) : ℝ≥0∞ := if c then 1 else 0
theorem avg_event (p : PMF α) (E : Set α) : avg p (fun a => mark (a ∈ E)) = p.toOuterMeasure E := by
  rw [PMF.toOuterMeasure_apply]; refine tsum_congr fun a => ?_
  by_cases h : a ∈ E <;> simp [h, mark]
theorem draw_fun : Stream.draw = fun s m k => ((Stream.kept s m 0).getD k 0).1 := rfl
end MoulinMajority.Linking.Defer
