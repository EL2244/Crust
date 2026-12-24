import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.AlgFit
noncomputable section
namespace Refine.MoulinMajorityFull
open Finset Polynomial
variable {K ι : Type} [Field K]

def powL (e : K) (n : ℕ) : List K := (List.range n).map (e ^ ·)
def weighL (w c : List K) : K := ((w.zip c).map fun p => p.1 * p.2).sum
theorem powL_length (e : K) (n : ℕ) : (powL e n).length = n := by simp [powL]
theorem weighL_eq (w c : List K) :
    weighL w c = ∑ i ∈ range (min w.length c.length), w.getD i 0 * c.getD i 0 := by
  induction w generalizing c with
  | nil => simp [weighL]
  | cons a w ih =>
    cases c with
    | nil => simp [weighL]
    | cons b c =>
      simp only [weighL, List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [ih, Nat.add_min_add_right, sum_range_succ']
      simp [add_comm]

variable [DecidableEq K]
def wtL (ps : List K) (a e : K) : K :=
  ((ps.filter (· ≠ a)).map (e - ·)).prod * ((ps.filter (· ≠ a)).map (a - ·)).prod⁻¹
def lagrL (ps : List K) (e : K) : List K := ps.map fun a => wtL ps a e
theorem lagrL_length (ps : List K) (e : K) : (lagrL ps e).length = ps.length := by simp [lagrL]

open Classical in
theorem prod_filter_map (l : List ι) (hl : l.Nodup) (v : ι → K) (hv : Set.InjOn v {j | j ∈ l}) {a : ι}
    (ha : a ∈ l) (g : K → K) : (((l.map v).filter (· ≠ v a)).map g).prod = ∏ b ∈ l.toFinset.erase a, g (v b) := by
  have hf : (l.map v).filter (· ≠ v a) = (l.filter (· ≠ a)).map v := by
    rw [List.filter_map]; congr 1
    refine List.filter_congr fun b hb => ?_
    simp only [Function.comp, decide_eq_decide, ne_eq]
    exact not_congr ⟨fun h => hv hb ha h, fun h => h ▸ rfl⟩
  rw [hf, List.map_map, ← List.prod_toFinset _ (hl.filter _), List.toFinset_filter]
  congr 1; ext b; simp [and_comm]

open Classical in
theorem wtL_eq_basis (l : List ι) (hl : l.Nodup) (v : ι → K) (hv : Set.InjOn v {j | j ∈ l}) {a : ι}
    (ha : a ∈ l) (e : K) : wtL (l.map v) (v a) e = (Lagrange.basis l.toFinset v a).eval e := by
  rw [wtL, prod_filter_map l hl v hv ha, prod_filter_map l hl v hv ha, ← MoulinMajority.weightK_eq, prod_mul_distrib,
    prod_inv_distrib]

end Refine.MoulinMajorityFull
