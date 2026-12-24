import ExactSeeds.SlotRuns.Proof.Base
import Common.Tools.Ring
/-! On one hand in all slots, the parts of a form sum to the form. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen)

/-- The form less the mask on one hand. -/
def formOn (v : G.Hand) (cubic : Bool) (c : Rg) (x : Place Γ.σ c) : G.P c :=
  s.cross v cubic c x + s.line A v c x + s.known c x - v.masked c x
/-- The linear summands add up over hands whose wires add up. -/
theorem line_sum {ι : Type} (T : Finset ι) (p : ι → G.Hand) (v : G.Hand) (h : ∀ c w, ∑ i ∈ T, (p i).wire c w = v.wire c w) :
    ∀ c x, ∑ i ∈ T, s.line A (p i) c x = s.line A v c x
  | .two, .top .. => h .two _
  | .two, .mark x => by
    simp only [Seen.line, sum_add_distrib, ← h .two]
    rw [sum_comm]
  | .short, .fetch .. => sum_const_zero
  | .short, .shift _ => h .short _
  | .long, .low k => by
    have n : s.nonce v = ∑ i ∈ T, s.nonce (p i) := funext fun i => by simp only [Seen.nonce, Finset.sum_apply, h .long]
    have e : (fun k => v.wire .long (.key₂ k)) = ∑ i ∈ T, fun k => (p i).wire .long (.key₂ k) :=
      funext fun k => by simp only [Finset.sum_apply, h .long]
    simp only [Seen.line, sum_add_distrib, ← sum_mul, h .long, n, e, scale_sum, app_sum, Finset.sum_apply]
    split_ifs
    · rw [h .long]
    · rw [mul_sum]
  | .long, .band k => by
    simp only [Seen.line]
    split_ifs
    exacts [h .long _, sum_const_zero]
  | .long, .release i => by
    have e : (fun k => v.wire .long (.key₁ k)) = ∑ i ∈ T, fun k => (p i).wire .long (.key₁ k) :=
      funext fun k => by simp only [Finset.sum_apply, h .long]
    simp only [Seen.line, Seen.nonce, sum_add_distrib, h .long, e, scale_sum, Finset.sum_apply]
theorem sum_less (v : G.Hand) (c x e) :
    ∑ t, s.less A (fun _ => v) c x e t = s.line A v c x + (s.known c x - v.masked c x - e) := by
  simp only [Seen.less, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [line_sum A s univ _ v fun c' w => by simp [Seen.only]]
theorem sum_crossAt (v : G.Hand) (e c x) : ∑ t, s.crossAt (fun _ => v) e c x t = s.cross v e c x := by
  simp only [Seen.crossAt, sum_ite_eq, mem_univ, if_true]
theorem sum_part (v : G.Hand) (c x) : ∑ t, s.part A (fun _ => v) c x t = formOn A s v Γ.fast c x := by
  simp only [Seen.part, sum_add_distrib, sum_less, sum_crossAt, formOn]; ring
theorem sum_row (v : G.Hand) (c x) :
    ∑ t, s.row A (fun _ => v) c x t = formOn A s v false c x - G.up c (s.got (.plain c x)) := by
  simp only [Seen.row, Seen.rest, sum_add_distrib, sum_less, sum_crossAt, formOn]; ring
/-- A packed place has no part outside its home. -/
theorem part_away (u : G.Hands) {c x t} (p : G.packs c x) (n : s.home c x ≠ t) : s.part A u c x t = 0 := by
  have z := line_sum A s (∅ : Finset Unit) (fun _ => s.only u c x t) (s.only u c x t) (fun c' w => by simp [Seen.only, Seen.slot, p, n]) c x
  rw [sum_empty] at z
  rw [Seen.part, Seen.crossAt, Seen.less, if_neg n, if_neg n, ← z, add_zero, add_zero]

namespace Setup
/-- The attempt of a wire whose value reads the whole nonce. -/
def topName : (c : Rg) → Wire c → Option Name | .two, .top x .. | .long, .scaled x _ => some x | _, _ => none
variable {X : Setup} (V : X.Vals) (s : X.G.Seen)
theorem Vals.hand_eq : V.hand s = fun _ => V.flat s := rfl
theorem Vals.truth_plain (one c x) : V.truth s one (.plain c x) = X.G.pr c (formOn X.A s (V.flat s) X.Γ.fast c x) :=
  congrArg _ (sum_part X.A s (V.flat s) c x)
theorem Vals.row_eq (c x) : ∑ n, s.row X.A (V.hand s) c x n = formOn X.A s (V.flat s) false c x - X.G.up c (s.got (.plain c x)) :=
  sum_row X.A s (V.flat s) c x
end Setup
end ExactSeeds.SlotRuns.Proof
