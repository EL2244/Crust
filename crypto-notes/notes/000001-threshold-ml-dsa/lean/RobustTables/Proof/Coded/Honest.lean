import RobustTables.Statement.Coded.Sworn.Calls

/-! # Accounts on finite data: the statements ahead of a dispute as lists -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open RobustTools (Checks Accounting holding only veil Mask Quad Claim)
open Common.Negacyclic (mul conj)
namespace Coded.Honest
open Firm
section General
variable {W W' K : Type} [CommRing K]
theorem eval_rename (f : W → W') (a : Lin W K) (u : W' → K) : (a.rename f).eval u = a.eval (u ∘ f) := by
  simp [Lin.rename, Lin.eval, List.map_map, comp_def]
theorem eval_mk (k : K) (l : List (K × W)) (u : W → K) : (Lin.mk k l).eval u = k + (l.map fun y => y.1 * u y.2).sum := rfl
theorem eval_num (k : K) (u : W → K) : (Lin.num k : Lin W K).eval u = k := by simp [Lin.num, Lin.eval]
theorem eval_wire (y : W) (u : W → K) : (Lin.wire y : Lin W K).eval u = u y := by simp [Lin.wire, Lin.eval]
theorem eval_add (a b : Lin W K) (u : W → K) : (a.add b).eval u = a.eval u + b.eval u := by
  simp only [Lin.add, Lin.eval, List.map_append, List.sum_append]; ring
theorem eval_times (k : K) (a : Lin W K) (u : W → K) : (a.times k).eval u = k * a.eval u := by
  simp only [Lin.times, Lin.eval, List.map_map, comp_def, mul_add, mul_assoc, List.sum_map_mul_left]
theorem eval_total (l : List (Lin W K)) (u : W → K) : (Lin.total l).eval u = (l.map (·.eval u)).sum := by
  induction l with
  | nil => exact eval_num 0 u
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; exact eval_add ..
theorem eval_along {ι : Type} (T : Finset ι) (k : K) (g : ι → K × W) (u : W → K) :
    (Lin.mk k (T.toList.map g)).eval u = k + ∑ i ∈ T, (g i).1 * u (g i).2 := by
  rw [eval_mk, List.map_map, ← Finset.sum_map_toList]; rfl
theorem sum_filter_range {n : ℕ} {A : Type} [AddCommMonoid A] (P : Fin n → Prop) [DecidablePred P] (g : Fin n → A) :
    (((List.finRange n).filter fun i => decide (P i)).map g).sum = ∑ i with P i, g i := by
  rw [← List.sum_toFinset _ ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp
theorem neg_add_eq_sub' {a b : K} : -a + b = b - a := neg_add_eq_sub a b
theorem eval_fin {n : ℕ} (k : K) (g : Fin n → K) (y : Fin n → W) (u : W → K) :
    (Lin.mk (-k) (List.ofFn fun i => (g i, y i))).eval u = ∑ i, g i * u (y i) - k := by
  rw [eval_mk, List.map_ofFn, List.sum_ofFn, neg_add_eq_sub]; rfl
theorem eval_one (k : K) (y : W) (u : W → K) : (Lin.mk (-k) [(1, y)]).eval u = u y - k := by simp [eval_mk, neg_add_eq_sub]
theorem eval_flat {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : K) (g : Fin n → List (K × W)) (u : W → K) :
    (Lin.mk (-k) (((List.finRange n).filter fun i => decide (P i)).flatMap g)).eval u = ∑ i with P i, ((g i).map fun y => y.1 * u y.2).sum - k := by
  rw [eval_mk, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, sum_filter_range, neg_add_eq_sub]; rfl
end General
variable {p : Profile} {X : Firm p} {Y : X.Ledger}
theorem rows_read (c : Ring) (l : List (Row (X.WireOf c) (Y.carrier c))) : (Sworn.rows c l).read id =
    Ledger.rows (Y := Y) c (l.map fun q => (q.prods.map fun y => (y.1.eval, y.2.eval), q.rest.eval)) := by
  simp only [Sworn.rows, Ledger.rows, Sheet.read, List.map_map, comp_def, List.map_nil, List.length_map, Row.read, Row.each, eval_rename]
  rfl
theorem plain_read (c : Ring) (l : List (Lin (X.WireOf c) (Y.carrier c))) : (Sworn.plain c l).read id = Ledger.plain (Y := Y) c (l.map Lin.eval) := by
  rw [Sworn.plain, rows_read, Ledger.plain, List.map_map, List.map_map]; rfl

theorem sums (a w y) : (Sworn.onSums (Y := Y) a w y).read = Ledger.onSums a w y := by
  funext c
  cases c
  · exact (plain_read .key _).trans (congrArg (fun g => Ledger.plain .key [g]) (funext fun u => (eval_along ..).trans neg_add_eq_sub'))
  · exact plain_read .wide _
  · exact (plain_read .lane _).trans (congrArg (fun g => Ledger.plain .lane [g]) (funext fun u => eval_fin ..))
  · refine (plain_read .word _).trans (congrArg _ ?_)
    rw [List.map_append, List.map_ofFn, List.map_ofFn]
    exact congrArg₂ _ (congrArg _ (funext fun t => funext fun u => eval_fin ..)) (congrArg _ (funext fun t => funext fun u => eval_fin ..))
theorem keys (a y) : (Sworn.onKeys (Y := Y) a y).read = Ledger.onKeys a y := by
  funext c
  cases c
  · refine (plain_read .key _).trans (congrArg _ ?_)
    rw [List.map_map]
    exact List.map_congr_left fun o _ => funext fun u => eval_one ..
  exacts [plain_read .wide _, plain_read .lane _, plain_read .word _]
theorem lanes (a c χ y) : (Sworn.onLanes (Y := Y) a c χ y).read = Ledger.onLanes a c χ y := by
  funext r
  cases r
  case lane =>
    refine (plain_read .lane _).trans (congrArg _ ?_)
    rw [List.map_ofFn]
    refine congrArg _ (funext fun s => funext fun (u : LaneWire p → X.F) => ?_)
    refine (eval_flat (fun i : Fin (5 * 256) => i.val % (p.T - p.f) = s.val) _ _ u).trans (congrArg (· - y s) (Finset.sum_congr rfl fun i _ => ?_))
    simp only [comp_def, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn, scale, ringMul, mul_add, Finset.mul_sum, mul_assoc]
  exacts [plain_read .key _, plain_read .wide _, plain_read .word _]
end Coded.Honest
end RobustTables
