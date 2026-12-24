import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Witness.View.Gather
/-! # Rows and columns of the polynomials that the base deals -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial Finset Sharing
open Refine.RangeKeys (list_ext! range_map_get cut_get lagrange_length cut_length get_inj)
open Refine.RangeKeys.Bridge (blend_get blend_length points_get small_nodup)
open Refine.RangeKeys.Spec (Vals cut blend lagrange points)
variable {R : Run}

theorem map_at {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) {S : List α} {j : ℕ} (h : j < S.length) :
    (S.map f)[j]! = f S[j]! := by simp [h]
theorem get_mem {S : List ℕ} {j : ℕ} (h : j < S.length) : S[j]! ∈ S := by rw [getElem!_pos S j h]; exact List.getElem_mem _
theorem base_nodup (h : R.Fair) (L : R.Lays) : (points R.base).Nodup :=
  small_nodup (rising_nodup L.base.1) fun x hx => (L.base.1.2 x hx).2.trans h.ok.2
theorem trueRows_get (l : ℕ) {e k : ℕ} (he : e < R.g.s.f + 1) (hk : k < 36 * R.sh.views) : ((R.trueRows l)[e]!)[k]! =
    ∑ m ∈ range R.base.length, (lagrange (points R.base) l)[m]! * ((R.rows R.base[m]!)[e]!)[k]! := by
  rw [Run.trueRows, range_map_get _ he, blend_get _ _ _ hk, lagrange_length, points_length]
  exact sum_congr rfl fun m hm => by rw [map_at _ (mem_range.1 hm), Nat.zero_add]
/-- A party of the base has the rows that it dealt. -/
theorem trueRows_base (h : R.Fair) (V : R.Values) (L : R.Lays) {l : ℕ} (hl : l ∈ R.base) : R.trueRows l = R.rows l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  rw [← getElem!_pos R.base j hj]
  obtain ⟨⟨a, b⟩, -⟩ := V.rows R.base[j]!
  refine list_ext! (by rw [a, Run.trueRows, List.length_map, List.length_range]) fun e he => ?_
  rw [Run.trueRows, List.length_map, List.length_range] at he
  have := blend_at (base_nodup h L) (R.base.map fun b => (R.rows b)[e]!) (j := j) (by rwa [points_length])
  rw [map_at _ hj, b _ (by rw [getElem!_pos _ e (by omega)]; exact List.getElem_mem _), points_get] at this
  rw [Run.trueRows, range_map_get _ he, this]
/-- The row of j at place k, as a polynomial. -/
def Run.rowPoly (R : Run) (j k : ℕ) : Fq[X] := ∑ e ∈ range (R.g.s.f + 1), monomial e ((R.trueRows j)[e]!)[k]!
theorem rowPoly_degree (j k : ℕ) : (R.rowPoly j k).natDegree ≤ R.g.s.f :=
  natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.1 he))
theorem rowPoly_coeffs (j : ℕ) :
    ((List.range (R.g.s.f + 1)).map fun e => (List.range (36 * R.sh.views)).map fun k => (R.rowPoly j k).coeff e) = R.trueRows j := by
  refine list_ext! (by simp [Run.trueRows]) fun e he => ?_
  have he : e < R.g.s.f + 1 := by simpa using he
  rw [range_map_get _ he]
  refine list_ext! (by rw [Run.trueRows, range_map_get _ he, blend_length]; simp) fun k hk => ?_
  rw [range_map_get _ (by simpa using hk), Run.rowPoly, finsetSum_coeff]
  simp only [coeff_monomial, sum_ite_eq', mem_range, he, if_true]
/-- The columns that l computes for j are the values of the rows of j. -/
theorem column_eq (h : R.Fair) (V : R.Values) (L : R.Lays) (l j : ℕ) :
    (R.echoed l).column R.g R.base j = (List.range (36 * R.sh.views)).map fun k => (R.rowPoly j k).eval (l : Fq) := by
  refine list_ext! (by rw [DealEchoed.column, blend_length]; simp [Run.echoed, Run.session]) fun k hk => ?_
  rw [DealEchoed.column, blend_length] at hk
  replace hk : k < 36 * R.sh.views := hk
  rw [range_map_get _ hk, DealEchoed.column, show (R.echoed l).session.shape = R.sh from rfl, blend_get _ _ _ hk, lagrange_length, points_length, Run.rowPoly, eval_finsetSum]
  simp only [eval_monomial]
  rw [sum_congr rfl fun e he => congrArg (· * _) (trueRows_get j (mem_range.1 he) hk)]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  rw [rowsAt, map_at _ hm, show (R.echoed l).held.low[R.base[m]! - 1]! = R.low R.base[m]! l from
    on_mem h.rising _ _ (L.base.2.2 (get_mem hm)), (V.rows _).2 k hk, mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- The powers of z under the weights to coefficients give the Lagrange weights at z. -/
theorem powers_lagrange {P : Vals} (hd : P.Nodup) (z : Fq) {m : ℕ} (hm : m < P.length) :
    ∑ l ∈ range P.length, ((toCoefficients P)[l]!)[m]! * z ^ l = (lagrange P z)[m]! := by
  have inj : Set.InjOn (P[·]!) (range P.length : Finset ℕ) := fun i hi j hj e =>
    get_inj hd (by simpa using hi) (by simpa using hj) e
  have d : (Lagrange.basis (range P.length) (P[·]!) m).natDegree < P.length := by
    rw [Lagrange.natDegree_basis inj (mem_range.2 hm), card_range]; omega
  rw [sum_congr rfl fun l hl => congrArg (· * _) (show ((toCoefficients P)[l]!)[m]! = _ by
    rw [toCoefficients, range_map_get _ (mem_range.1 hl), range_map_get _ hm]), ← eval_eq_sum_range' d, lagrange, range_map_get _ hm,
    Lagrange.basis, eval_prod, ← prod_inv_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by simp [Lagrange.basisDivisor, mul_comm]

variable [Lock]
/-- The coefficients of the polynomial in two variables at place a of the rows. -/
def Run.lock (R : Run) (a : ℕ) (l : Fin R.g.s.t) (e : Fin (R.g.s.f + 1)) : F :=
  ∑ m ∈ range R.base.length, toF ((toCoefficients (points R.base))[l.val]!)[m]! * ofVals (R.rows R.base[m]!)[e.val]! a
theorem lock_row (h : R.Fair) (L : R.Lays) {a : ℕ} (ha : a + 9 ≤ 36 * R.sh.views) (i : ℕ) (e : Fin (R.g.s.f + 1)) :
    ∑ l, R.lock a l e * (i : F) ^ l.val = ofVals (R.trueRows i)[e.val]! a := by
  rw [ofVals_sum fun k hk => trueRows_get i e.isLt (by omega)]
  simp only [Run.lock, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← powers_lagrange (base_nodup h L) _ (by rw [points_length]; exact mem_range.1 hm), map_sum, sum_mul, points_length, L.base.2.1,
    sum_range]
  exact sum_congr rfl fun l _ => by rw [map_mul, map_pow, map_natCast]; ring
theorem rows_eq (h : R.Fair) (L : R.Lays) {a : ℕ} (ha : a + 9 ≤ 36 * R.sh.views) (i : ℕ) :
    (R.trueRows i).map (ofVals · a) = View.rowFor (R.lock a) i := by
  refine List.ext_getElem (by simp [Run.trueRows, View.rowFor]) fun e h1 h2 => ?_
  simp only [View.rowFor, List.getElem_ofFn, lock_row h L ha, List.getElem_map]
  rw [getElem!_pos _ e (by simpa using h1)]
theorem columns_eq (h : R.Fair) (V : R.Values) (L : R.Lays) {a : ℕ} (ha : a + 9 ≤ 36 * R.sh.views) (i : ℕ) {b : ℕ} (hb : b ∈ R.base) :
    ofVals (cut (R.low b i) (R.sh.locksAt R.g) (36 * R.sh.views)) a = lockAt R.g.s (R.lock a) b i := by
  rw [ofVals_sum (n := R.g.s.f + 1) (w := fun e => (i : Fq) ^ e) (u := ((R.rows b)[·]!)) (b := a) fun k hk => by
    rw [cut_get _ _ _ _ (by omega), (V.rows b).2 _ (by omega)]
    exact sum_congr rfl fun _ _ => mul_comm .., lockAt, sum_comm, sum_range]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_mul, lock_row h L ha, trueRows_base h V L hb, map_pow, map_natCast, mul_comm]

end Refine.Freshet.Prepare.Honest
