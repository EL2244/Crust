import Refine.MoulinCore.Statement.Readings.Shamir
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import MoulinMajority.Proof.AlgFit
open MoulinMajority
/-! # Powers, weighted sums and Lagrange weights on lists -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K ι : Type} [Field K]

theorem powL_length (e : K) (n : ℕ) : (powL e n).length = n := by simp [powL]
theorem powL_get (e : K) (n k : ℕ) (h : k < (powL e n).length) : (powL e n)[k] = e ^ k := by simp [powL]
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
  rw [wtL, prod_filter_map l hl v hv ha, prod_filter_map l hl v hv ha, ← weightK_eq, prod_mul_distrib,
    prod_inv_distrib]

open Classical in
theorem sum_lagrL_pow (l : List ι) (hl : l.Nodup) (v : ι → K) (hv : Set.InjOn v {j | j ∈ l}) {m : ℕ}
    (hm : m < l.length) (e : K) : ((l.map fun a => wtL (l.map v) (v a) e * v a ^ m)).sum = e ^ m := by
  have hv' : Set.InjOn v (l.toFinset : Set ι) := fun a ha b hb => hv (by simpa using ha) (by simpa using hb)
  rw [← sum_eval_basis_pow hv' (by rwa [List.card_toFinset, List.dedup_eq_self.2 hl]) e,
    ← List.sum_toFinset _ hl]
  exact sum_congr rfl fun a ha => by rw [wtL_eq_basis l hl v hv (by simpa using ha)]

end Refine.Moulin
