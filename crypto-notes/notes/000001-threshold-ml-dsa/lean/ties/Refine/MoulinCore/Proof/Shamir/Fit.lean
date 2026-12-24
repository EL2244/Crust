import Refine.MoulinCore.Proof.Shamir.Math
/-! # Points that lie on one polynomial of bounded degree -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Finset Polynomial
variable {K : Type} [Field K]

/-- The values vs at the points ps lie on one polynomial of degree at most f. -/
def FitsL (ps vs : List K) (f : ℕ) : Prop :=
  ∃ c : ℕ → K, ∀ j < ps.length, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m

theorem take_eq_finRange (l : List K) {n : ℕ} (hn : n ≤ l.length) :
    l.take n = (List.finRange n).map fun i : Fin n => l.getD i 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i < l.length := by simp at h1; omega
    simp [List.getElem?_eq_getElem hi]

theorem weighL_map {α : Type} (l : List α) (g h : α → K) :
    weighL (l.map g) (l.map h) = (l.map fun a => g a * h a).sum := by
  induction l with
  | nil => simp [weighL]
  | cons a l ih =>
    simp only [weighL, List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]

theorem getD_injective {ps : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) :
    Function.Injective fun i : Fin (f + 1) => ps.getD i 0 := by
  intro i j h
  have hi := i.2; have hj := j.2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show (i : ℕ) < ps.length by omega),
    List.getElem?_eq_getElem (show (j : ℕ) < ps.length by omega), Option.getD_some] at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hps).1 h)

def curveP (c : ℕ → K) (n : ℕ) : K[X] := ∑ m ∈ range n, C (c m) * X ^ m

theorem curveP_coeff (c : ℕ → K) (n k : ℕ) : (curveP c n).coeff k = if k < n then c k else 0 := by
  simp [curveP]

theorem curveP_eval (c : ℕ → K) (n : ℕ) (x : K) : (curveP c n).eval x = ∑ m ∈ range n, x ^ m * c m := by
  simp only [curveP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem curveP_degree (c : ℕ → K) (n : ℕ) : (curveP c n).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [curveP_coeff, if_neg (by omega)]

theorem eval_of_degree_lt {P : K[X]} {n : ℕ} (hP : P.degree < n) (x : K) :
    P.eval x = ∑ m ∈ range n, x ^ m * P.coeff m := by
  have hd : P.natDegree < n ∨ n = 0 := by
    by_cases h0 : P = 0
    · subst h0; rcases Nat.eq_zero_or_pos n with h | h
      · exact .inr h
      · exact .inl (by simpa using h)
    · exact .inl ((natDegree_lt_iff_degree_lt h0).2 hP)
  rcases hd with hd | hd
  · rw [eval_eq_sum_range' hd]; simp [mul_comm]
  · subst hd
    have : P = 0 := by
      ext m; exact (degree_lt_iff_coeff_zero P 0).1 hP m (Nat.zero_le m)
    simp [this]

theorem curveP_eq_interpolate {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) {c : ℕ → K}
    (hc : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m) :
    curveP c (f + 1) = Lagrange.interpolate univ (fun i : Fin (f + 1) => ps.getD i 0) fun i => vs.getD i 0 := by
  refine Lagrange.eq_interpolate_of_eval_eq _ (getD_injective hps hf).injOn ?_ fun i _ => ?_
  · rw [card_univ, Fintype.card_fin]; exact curveP_degree c (f + 1)
  · rw [curveP_eval, hc i i.2]

variable [DecidableEq K]

theorem weighL_lagrL_take {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) (hv : f + 1 ≤ vs.length)
    (e : K) : weighL (lagrL (ps.take (f + 1)) e) (vs.take (f + 1)) =
      (Lagrange.interpolate univ (fun i : Fin (f + 1) => ps.getD i 0) fun i => vs.getD i 0).eval e := by
  have hinj := getD_injective hps hf
  rw [take_eq_finRange ps hf, take_eq_finRange vs hv, lagrL, List.map_map, weighL_map, ← Fin.sum_univ_def,
    Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, eval_mul, eval_C]
  have hu : (List.finRange (f + 1)).toFinset = univ := by ext j; simp
  rw [wtL_eq_basis (List.finRange (f + 1)) (List.nodup_finRange _) _ hinj.injOn (List.mem_finRange i), mul_comm]
  congr 3
  ext j; simp

theorem weighL_of_curve {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) (hv : f + 1 ≤ vs.length)
    {c : ℕ → K} (hc : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m) (e : K) :
    weighL (lagrL (ps.take (f + 1)) e) (vs.take (f + 1)) = ∑ m ∈ range (f + 1), e ^ m * c m := by
  rw [weighL_lagrL_take hps hf hv, ← curveP_eq_interpolate hps hf hc, curveP_eval]

/-- Points fit just when each further point is the one that the first f + 1 give. -/
theorem fitsL_iff {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) (hv : f + 1 ≤ vs.length) :
    FitsL ps vs f ↔ ∀ k, f + 1 ≤ k → k < ps.length →
      weighL (lagrL (ps.take (f + 1)) (ps.getD k 0)) (vs.take (f + 1)) = vs.getD k 0 := by
  constructor
  · rintro ⟨c, hc⟩ k _ hk
    rw [weighL_of_curve hps hf hv (fun j hj => hc j (by omega)), hc k hk]
  · intro h
    have hP := Lagrange.degree_interpolate_lt (s := univ) (r := fun i : Fin (f + 1) => vs.getD i 0)
      (getD_injective hps hf).injOn
    rw [card_univ, Fintype.card_fin] at hP
    refine ⟨(Lagrange.interpolate univ (fun i : Fin (f + 1) => ps.getD i 0) fun i => vs.getD i 0).coeff,
      fun j hj => ?_⟩
    rw [← eval_of_degree_lt hP]
    by_cases hjf : j < f + 1
    · have := Lagrange.eval_interpolate_at_node (s := univ) (r := fun i : Fin (f + 1) => vs.getD i 0)
        (getD_injective hps hf).injOn (mem_univ ⟨j, hjf⟩)
      exact this.symm
    · rw [← h j (by omega) hj, weighL_lagrL_take hps hf hv]

omit [DecidableEq K] in
theorem curve_unique {ps vs : List K} {f : ℕ} (hps : ps.Nodup) (hf : f + 1 ≤ ps.length) {c c' : ℕ → K}
    (hc : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c m)
    (hc' : ∀ j < f + 1, vs.getD j 0 = ∑ m ∈ range (f + 1), ps.getD j 0 ^ m * c' m) : ∀ m ≤ f, c m = c' m := by
  intro m hm
  have h := congrArg (coeff · m) ((curveP_eq_interpolate hps hf hc).trans (curveP_eq_interpolate hps hf hc').symm)
  simpa [curveP_coeff, show m < f + 1 by omega] using h

end Refine.Moulin
