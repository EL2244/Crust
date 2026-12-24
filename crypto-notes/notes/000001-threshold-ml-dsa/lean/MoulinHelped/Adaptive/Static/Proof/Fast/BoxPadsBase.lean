-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxPadsBase`.
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinMajority.Proof.AlgVals
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxPlan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {S T H : Finset (Party G)} {j z : Party G}

theorem nth_add {n : ℕ} (f g : Fin n → Twin) : nth (f + g) = nth f + nth g := by
  funext i; simp only [nth_eq, Pi.add_apply]; split_ifs <;> simp
theorem nth_neg {n : ℕ} (f : Fin n → Twin) : nth (-f) = -nth f := by
  funext i; simp only [nth_eq, Pi.neg_apply]; split_ifs <;> simp
theorem nth_zero {n : ℕ} : nth (0 : Fin n → Twin) = 0 := by
  funext i; simp only [nth_eq, Pi.zero_apply]; split_ifs <;> simp
theorem nth_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fin n → Twin) : nth (∑ i ∈ s, f i) = ∑ i ∈ s, nth (f i) :=
  map_sum (⟨⟨nth, nth_zero⟩, nth_add⟩ : (Fin n → Twin) →+ Vals) f s
theorem nth_cut (x : Vals) : nth (fun g : Fin (2 ^ 21) => x g) = cut (2 ^ 21, 2 ^ 21) x := by
  funext n; unfold nth cut; split_ifs <;> ext <;> simp_all

def pad (π : Table G) (H : Finset (Party G)) (j : Party G) : Flat := ∑ i ∈ H.erase j, if j < i then π j i .online else -π i j .online
theorem padOver_eq (π : Table G) (h : j ∈ H) : padOver j H (fun i => (π j i, π i j)) .online = nth (pad π H j) := by
  rw [padOver, if_pos h, pad, nth_sum]
  exact sum_congr rfl fun i _ => by split_ifs; exacts [rfl, (nth_neg _).symm]
def merge (S : Finset (Party G)) (a b : Table G) : Table G := fun i i' => if i ∈ S ∨ i' ∈ S then a i i' else b i i'
variable (a b c : Table G)
theorem merge_empty : merge ∅ a b = b := by funext i i'; simp only [merge, notMem_empty, or_self, if_false]
theorem merge_insert : merge (insert j S) (merge S a b) c = merge S a (merge (insert j S) b c) := by
  funext i i'
  by_cases h : i ∈ S ∨ i' ∈ S
  · have : i ∈ insert j S ∨ i' ∈ insert j S := h.imp mem_insert_of_mem mem_insert_of_mem
    simp only [merge, if_pos h, if_pos this]
  · simp only [merge, if_neg h]
theorem pad_merge (h : j ∈ T) : pad (merge T a c) H j = pad a H j := by simp only [pad, merge, h, true_or, or_true, if_true]
theorem pad_add : pad (a + b) H j = pad a H j + pad b H j := by
  rw [pad, pad, pad, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs
  exacts [rfl, neg_add _ _]
theorem sum_pad (π : Table G) : ∑ j ∈ H, pad π H j = 0 := by
  have (j : Party G) : pad π H j = ∑ i ∈ H, ((if j < i then π j i .online else 0) - if i < j then π i j .online else 0) := by
    rw [pad, ← sum_erase (a := j) H (f := fun i => (if j < i then π j i .online else 0) - if i < j then π i j .online else 0) (by simp)]
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hi) with h | h
    · rw [if_neg h.not_gt, if_neg h.not_gt, if_pos h, zero_sub]
    · rw [if_pos h, if_pos h, if_neg h.not_gt, sub_zero]
  simp only [this, sum_sub_distrib]
  rw [sum_comm, sub_self]
def edge (j z : Party G) (v : Flat) : Table G := fun i i' _ => if i = j ∧ i' = z then v else if i = z ∧ i' = j then -v else 0
theorem pad_edge (hz : z ∈ H) (hne : z ≠ j) (v : Flat) : pad (edge j z v) H j = v := by
  rw [pad, sum_eq_single_of_mem z (mem_erase.2 ⟨hne, hz⟩) fun i _ hi => ?_]
  · rcases lt_or_gt_of_ne hne with h | h
    · simp only [edge, h.not_gt, hne, if_true, if_false, false_and, and_self, neg_neg]
    · simp only [edge, h, if_true, and_self]
  · simp only [edge, hi, hne.symm, and_false, false_and, if_false, neg_zero, ite_self, and_true]
theorem merge_edge (hzS : z ∉ S) (hjS : j ∉ S) (v : Flat) : merge S a (b + edge j z v) = merge S a b + edge j z v := by
  funext i i'
  by_cases h : i ∈ S ∨ i' ∈ S
  · have : edge j z v i i' = 0 := by
      funext u; rw [edge, if_neg, if_neg] <;> first | rfl | (rintro ⟨rfl, rfl⟩; exact h.elim (by assumption) (by assumption))
    simp only [merge, if_pos h, Pi.add_apply, this, add_zero]
  · simp only [merge, if_neg h, Pi.add_apply]
theorem avg_merge (g : Table G → ℝ≥0∞) :
    avg (unif _) (fun b => avg (unif _) fun c => g (merge T b c)) = avg (unif _) g := by
  let e : Table G × Table G ≃ Table G × Table G :=
    Involutive.toPerm (fun x => (merge T x.1 x.2, merge T x.2 x.1)) fun x => by
      refine Prod.ext ?_ ?_ <;> funext i i' <;> by_cases h : i ∈ T ∨ i' ∈ T <;> simp only [merge, h, if_true, if_false]
  have := Up.mean_unif_equiv e fun x => g x.1
  simp only [Up.mean_unif_prod, Up.mean_const] at this
  exact this
theorem avg_pad (hz : z ∈ H) (hne : z ≠ j) (hzS : z ∉ S) (hjS : j ∉ S) (g : Flat → ℝ≥0∞) :
    avg (unif _) (fun b => g (pad (merge S a b) H j)) = avg (unif Flat) g := by
  have e (v : Flat) : avg (unif _) (fun b => g (pad (merge S a b) H j)) = avg (unif _) fun b => g (pad (merge S a b) H j + v) := by
    rw [← Up.mean_unif_add (edge j z v)]
    simp only [merge_edge a _ hzS hjS, pad_add, pad_edge hz hne]
  rw [← Up.mean_const (unif Flat) (avg _ _), funext e, Up.mean_comm]
  exact (congrArg _ (funext fun b => Up.mean_unif_add' _ g)).trans (Up.mean_const _ _)

abbrev Drawn (G : Setup) := List (Transcript G × Finset (Party G) × Table G)
def look (L : Drawn G) (d : Transcript G) : Finset (Party G) × Table G := ((L.find? (·.1 = d)).map (·.2)).getD (∅, 0)
def kern : Drawn G → PMF (Transcript G → Option (Table G))
  | [] => .pure fun _ => none
  | (d, S, π) :: L => (unif _).bind fun b => (kern L).map (update · d (some (merge S π b)))
theorem look_cons {L : Drawn G} {d d' : Transcript G} (S : Finset (Party G)) (π : Table G) :
    look ((d', S, π) :: L) d = if d' = d then (S, π) else look L d := by by_cases h : d' = d <;> simp [look, h]
theorem avg_kern (L : Drawn G) (d : Transcript G) (F : Table G → (Transcript G → Option (Table G)) → ℝ≥0∞)
    (hF : ∀ π f v, F π (update f d v) = F π f) : avg (kern L) (fun f => avg (unif _) fun b => F ((f d).getD b) f) =
      avg (kern L) fun f => avg (unif _) fun b => F (merge (look L d).1 (look L d).2 b) f := by
  induction L generalizing F with
  | nil => simp only [kern, look, List.find?_nil, Option.map_none, Option.getD_none, merge_empty, Up.mean_pure]
  | cons e L ih =>
    obtain ⟨d', S', π'⟩ := e
    simp only [kern, Up.mean_bind, Up.mean_map, look_cons]
    by_cases h : d' = d
    · subst h
      simp only [update_self, Option.getD_some, hF, Up.mean_const, if_true]
      exact Up.mean_comm _ _ _
    · simp only [update_of_ne (Ne.symm h), if_neg h]
      exact congrArg _ (funext fun b' => ih (fun π f => F π (update f d' (some (merge S' π' b')))) fun π f v => by
        rw [update_comm (Ne.symm h), hF])
theorem avg_redraw (L : Drawn G) (d : Transcript G) (j : Party G) (g : Flat → (Transcript G → Option (Table G)) → ℝ≥0∞) :
    avg (kern L) (fun f => avg (unif _) fun b => g (pad ((f d).getD b) H j) (update f d (some ((f d).getD b)))) =
      avg (unif _) fun b => let π := merge (look L d).1 (look L d).2 b
        avg (kern ((d, insert j (look L d).1, π) :: L)) (g (pad π H j)) := by
  rw [avg_kern L d (fun π f => g (pad π H j) (update f d (some π))) fun π f v => by simp only [update_idem]]
  simp only [kern, Up.mean_bind, Up.mean_map]
  set S := (look L d).1
  set old := (look L d).2
  have key (a b : Table G) (f : Transcript G → Option (Table G)) :
      g (pad (merge S old a) H j) (update f d (some (merge (insert j S) (merge S old a) b))) =
      g (pad (merge S old (merge (insert j S) a b)) H j) (update f d (some (merge S old (merge (insert j S) a b)))) := by
    rw [merge_insert, ← pad_merge (H := H) (merge S old a) b (mem_insert_self j S), merge_insert]
  simp only [key]
  simp only [Up.mean_comm (unif (Table G)) (kern L)]
  exact congrArg _ (funext fun f => (avg_merge fun π => g (pad (merge S old π) H j) (update f d (some (merge S old π)))).symm)
end MoulinHelped.Adaptive.Brief
