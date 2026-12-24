import Moulin.Proof.Majority.Check.Base
import MoulinMajority.Model.CheckBase
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Check.Chk
open Classical Finset Polynomial
variable {R : Fold} (c : InnerProduct)

def pt (R : Fold) (n : ℕ) : Kp := algebraMap Fp Kp (R.at n)
def inter {ι : Type} (s : Finset ι) (x : ι → Fp) (v : ι → Kp) : Kp[X] := Lagrange.interpolate s (fun j => algebraMap Fp Kp (x j)) v
theorem inter_eval {ι : Type} (s : Finset ι) (x : ι → Fp) (v : ι → Kp) (r : Kp) : through s x v r = (inter s x v).eval r :=
  through_eq s x v r
theorem inter_degree {ι : Type} {s : Finset ι} {x : ι → Fp} (hx : Set.InjOn x s) (v : ι → Kp) : (inter s x v).natDegree ≤ #s - 1 :=
  natDegree_interpolate hx v
def polyH (R : Fold) (c : InnerProduct) : Kp[X] := ∑ n ∈ range R.size,
  inter (range R.len) R.at (fun j => c.x (j * R.size + n)) * inter (range R.len) R.at fun j => c.y (j * R.size + n)
theorem H_eq (r : Kp) : R.H c r = (polyH R c).eval r := by
  rw [Fold.H, polyH, eval_finsetSum]
  exact sum_congr rfl fun n _ => by rw [eval_mul, Fold.ext, Fold.ext, inter_eval, inter_eval]
theorem inj_low (hR : R.Ok) : Set.InjOn R.at (range R.len : Finset ℕ) :=
  hR.2.1.mono fun n hn => by have := hR.1; simp only [coe_range, Set.mem_Iio] at hn ⊢; omega
theorem natDegree_polyH (hR : R.Ok) : (polyH R c).natDegree ≤ 2 * R.len - 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun n _ => natDegree_mul_le.trans ?_
  have h (v : ℕ → Kp) := inter_degree (inj_low hR) v
  rw [card_range] at h
  have := add_le_add (h fun j => c.x (j * R.size + n)) (h fun j => c.y (j * R.size + n))
  exact this.trans (by omega)
theorem H_at (hR : R.Ok) {j : ℕ} (hj : j < R.len) :
    R.H c (pt R j) = ∑ n ∈ range R.size, c.x (j * R.size + n) * c.y (j * R.size + n) :=
  sum_congr rfl fun n _ => by
    rw [Fold.ext, Fold.ext, pt, through_at (inj_low hR) _ (mem_range.2 hj), through_at (inj_low hR) _ (mem_range.2 hj)]
theorem sum_pieces (f : ℕ → Kp) (k a : ℕ) : ∀ b, a ≤ b →
    ∑ j ∈ Ico a b, ∑ n ∈ range k, f (j * k + n) = ∑ i ∈ Ico (a * k) (b * k), f i := by
  refine Nat.le_induction (by simp) fun b hb ih => ?_
  rw [sum_Ico_succ_top hb, ih, ← sum_Ico_consecutive f (Nat.mul_le_mul_right k hb) (Nat.mul_le_mul_right k b.le_succ),
    sum_Ico_eq_sum_range f (b * k), show (b + 1) * k - b * k = k by rw [Nat.add_mul]; omega]
theorem sum_H (hR : R.Ok) : ∑ j ∈ Ico R.first R.len, R.H c (pt R j) = c.z - R.gap c := by
  rw [sum_congr rfl fun j hj => H_at c hR (mem_Ico.1 hj).2, sum_pieces (fun i => c.x i * c.y i) _ _ _ hR.1.le, Fold.gap, InnerProduct.gap,
    sub_sub_cancel]
def errOf (R : Fold) (g : Kp) (d : ℕ → Kp) (n : ℕ) : Kp :=
  if n < R.first then d n else if n = R.first then g - ∑ m ∈ Ico R.first (R.len - 1), d m else d (n - 1)
theorem shift_sum (hR : R.Ok) (f : ℕ → Kp) :
    ∑ j ∈ Ico R.first R.len, f j = f R.first + ∑ m ∈ Ico R.first (R.len - 1), f (m + 1) := by
  have := hR.1
  rw [sum_eq_sum_Ico_succ_bot hR.1, sum_Ico_add' f R.first (R.len - 1) 1, show R.len - 1 + 1 = R.len by omega]
theorem opened_sub (hR : R.Ok) (ρ : ℕ → Kp) (τ : Sums) (n : ℕ) :
    R.opened c ρ τ n - R.H c (pt R n) = errOf R (R.gap c) (fun m => nth τ m - R.masked c ρ m) n := by
  unfold Fold.opened errOf
  dsimp only
  split_ifs with h h'
  · rw [Fold.masked, if_pos h, pt]; ring
  · subst h'
    have e := sum_H c hR
    rw [shift_sum hR] at e
    have e' : ∑ m ∈ Ico R.first (R.len - 1), (nth τ m - R.masked c ρ m) =
        ∑ m ∈ Ico R.first (R.len - 1), (nth τ m + ρ m) - ∑ m ∈ Ico R.first (R.len - 1), R.H c (pt R (m + 1)) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun m hm => by rw [Fold.masked, if_neg (not_lt.2 (mem_Ico.1 hm).1), pt]; ring
    rw [e']; linear_combination -e
  · rw [Fold.masked, if_neg (by omega), show n - 1 + 1 = n by omega, pt]; ring
theorem sum_errOf (hR : R.Ok) (g : Kp) (d : ℕ → Kp) : ∑ j ∈ Ico R.first R.len, errOf R g d j = g := by
  rw [shift_sum hR, sum_congr rfl (g := d) fun m hm => by
    have := (mem_Ico.1 hm).1
    rw [errOf, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]]
  rw [errOf, if_neg (lt_irrefl _), if_pos rfl, sub_add_cancel]
theorem errOf_congr (hR : R.Ok) (g : Kp) {d d' : ℕ → Kp} (h : ∀ m < 2 * R.len - 2, d' m = d m) {n : ℕ} (hn : n < 2 * R.len - 1) :
    errOf R g d' n = errOf R g d n := by
  have := hR.1
  unfold errOf
  split_ifs with h1 h2
  · exact h n (by omega)
  · rw [sum_congr rfl fun m hm => h m (by have := (mem_Ico.1 hm).2; omega)]
  · exact h _ (by omega)
theorem folded_gap (hR : R.Ok) (ρ : ℕ → Kp) (τ : Sums) (r : Kp) : (R.folded c ρ τ r).gap 0 R.size =
    through (range (2 * R.len - 1)) R.at (errOf R (R.gap c) fun m => nth τ m - R.masked c ρ m) r := by
  have := hR.1
  have e : ∑ i ∈ Ico 0 R.size, (R.folded c ρ τ r).x i * (R.folded c ρ τ r).y i = R.H c r := by
    rw [Fold.H, range_eq_Ico]
    exact sum_congr rfl fun i hi => by simp only [Fold.folded, if_pos (mem_Ico.1 hi).2]
  have e' := through_eval (K := Kp) (s := range (2 * R.len - 1)) hR.2.1 (p := polyH R c)
    ((natDegree_polyH c hR).trans_lt (by rw [card_range]; omega)) r
  rw [InnerProduct.gap, e, H_eq, ← e']
  simp only [Fold.folded, through, ← sum_sub_distrib, ← smul_sub]
  exact sum_congr rfl fun n _ => by rw [← opened_sub c hR, H_eq, pt]
theorem card_roots_le {K : Type} [_root_.Field K] {p : K[X]} (hp : p ≠ 0) {Z : Finset K} (hZ : ∀ r ∈ Z, p.eval r = 0) :
    #Z ≤ p.natDegree :=
  card_le_degree_of_subset_roots fun r hr => (mem_roots hp).2 (hZ r hr)
end MoulinMajority.Check.Chk
