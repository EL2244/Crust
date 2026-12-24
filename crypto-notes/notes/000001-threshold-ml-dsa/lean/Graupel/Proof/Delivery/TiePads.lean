import Graupel.Proof.Delivery.TiePlan
import Graupel.Proof.Top.LiveHint
open Common
/-! # Graupel: under uniform pads, w reads the shares through their sums alone -/
noncomputable section
namespace Graupel.Luck.Tie
open Classical Finset Function Common Graupel.Live
open Common (avg)
open Common.Hop (avg_const)
open scoped ENNReal

theorem avg_shift {G : Type} [AddGroup G] [Fintype G] (φ : G → ℝ≥0∞) (g : G) :
    avg (unif G) (fun x => φ (x + g)) = avg (unif G) φ := by
  simp only [avg, PMF.uniformOfFintype_apply]
  exact (Equiv.addRight g).tsum_eq fun x => (Fintype.card G : ℝ≥0∞)⁻¹ * φ x
theorem avg_swap {α β : Type} (p : PMF α) (p' : PMF β) (φ : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => φ a b) = avg p' fun b => avg p fun a => φ a b := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..

variable {S : Finset Party} (A : Mat) (y : Party → Pair)
/-- The rounded w, when the least signer holds the whole sum Y. -/
def wOne (S : Finset Party) (A : Mat) (Y : Vec 5 Fq × Vec 6 Fq) (P : Party → Vec 6 Fq) : Rounded :=
  ∑ j ∈ S, round14 (if IsLeast (S : Set Party) j then A.app Y.1 + Y.2 - ∑ i ∈ S.erase j, P i else P j)
theorem wClear_eq (P : Party → Vec 6 Fq) : wClear S A y P = wOne S A (sums S y) (P + fun j => _root_.Common.image A (y j)) := by
  refine sum_congr rfl fun j m => congrArg round14 ?_
  split_ifs
  · have all : A.app (sums S y).1 + (sums S y).2 = _root_.Common.image A (y j) + ∑ i ∈ S.erase j, _root_.Common.image A (y i) := by
      rw [add_sum_erase S (fun i => _root_.Common.image A (y i)) m, sums, app_total, ← sum_add_distrib]; rfl
    rw [all]
    simp only [Pi.add_apply, sum_add_distrib]
    abel
  · exact add_comm ..
theorem clear_law (ψ : Rounded → ℝ≥0∞) : avg (unif (Party → Vec 6 Fq)) (fun P => ψ (wClear S A y P)) =
    avg (unif (Party → Vec 6 Fq)) fun P => ψ (wOne S A (sums S y) P) := by
  simp only [wClear_eq]
  exact avg_shift (fun P => ψ (wOne S A (sums S y) P)) _
theorem padSum_add (v v' : Party → Party → Vec 6 Fq) (j : Party) : padSum S (v + v') j = padSum S v j + padSum S v' j := by
  simp only [padSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [Pi.add_apply, neg_add, add_zero, neg_zero]
/-- Values on the pairs of the least signer give each other signer any pad. -/
theorem padSum_least {l : Party} (h : IsLeast (S : Set Party) l) (P : Party → Vec 6 Fq) {j : Party} (m : j ∈ S.erase l) :
    padSum S (fun i i' => if i = l then -P i' else 0) j = P j := by
  obtain ⟨ne, m⟩ := mem_erase.1 m
  have lt : l < j := lt_of_le_of_ne (h.2 m) ne.symm
  rw [padSum, sum_eq_single l]
  · simp only [lt.not_gt, if_false, mem_erase.2 ⟨ne.symm, mem_coe.1 h.1⟩, if_true, min_eq_right lt.le, max_eq_left lt.le, neg_neg]
  · intro i _ hi
    have no : min j i ≠ l := by rcases min_choice j i with e | e <;> rw [e] <;> assumption
    simp only [no, if_false, ite_self, neg_zero]
  · exact fun h => (h (mem_univ _)).elim
theorem wClear_congr {l : Party} (h : IsLeast (S : Set Party) l) {P P' : Party → Vec 6 Fq} (e : ∀ j ∈ S.erase l, P j = P' j) :
    wClear S A y P = wClear S A y P' := by
  refine sum_congr rfl fun j m => congrArg round14 (congrArg _ ?_)
  split_ifs with u
  · rw [u.unique h]; exact congrArg _ (sum_congr rfl e)
  · exact e j (mem_erase.2 ⟨fun x => u (x ▸ h), m⟩)
/-- The pads of the pairs have the law of independent pads at all signers but the least. -/
theorem pads_law (ne : S.Nonempty) (ψ : Rounded → ℝ≥0∞) :
    avg (unif (Party → Party → Vec 6 Fq)) (fun v => ψ (wClear S A y (padSum S v))) =
      avg (unif (Party → Vec 6 Fq)) fun P => ψ (wOne S A (sums S y) P) := by
  have h := S.isLeast_min' ne
  rw [← clear_law, ← avg_const (unif (Party → Vec 6 Fq)) (avg _ fun v => ψ (wClear S A y (padSum S v))),
    ← avg_const (unif (Party → Party → Vec 6 Fq)) (avg _ fun P => ψ (wClear S A y P))]
  have one (P : Party → Vec 6 Fq) := (avg_shift (fun v => ψ (wClear S A y (padSum S v)))
    fun i i' => if i = S.min' ne then -P i' else 0).symm
  rw [funext one, avg_swap]
  refine congrArg _ (funext fun v => ?_)
  rw [← avg_shift (fun P => ψ (wClear S A y P)) (padSum S v)]
  refine congrArg _ (funext fun P => congrArg ψ (wClear_congr A y h fun j m => ?_))
  rw [padSum_add, padSum_least h P m, Pi.add_apply, add_comm]
end Graupel.Luck.Tie
