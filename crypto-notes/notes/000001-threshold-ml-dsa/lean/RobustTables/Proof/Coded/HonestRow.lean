import RobustTables.Proof.Coded.Honest

/-! # Accounts on finite data: the rows of a dispute as lists -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal)
open RobustTools (Checks Accounting holding only veil Mask Quad Claim)
open Common.Negacyclic (mul conj)
namespace Coded.Honest
open Firm
section General
variable {W K ι H : Type} [CommRing K]
theorem along_mul (T : Finset ι) (L : K) (g : ι → K) (y : ι → W) (u : W → K) :
    (Lin.mk 0 (T.toList.map fun i => (L * g i, y i))).eval u = L * ∑ i ∈ T, g i * u (y i) := by
  rw [eval_along, zero_add, Finset.mul_sum]; simp only [mul_assoc]
theorem signed_add [LinearOrder H] (j l : H) (a b : K) : signed j l (a + b) = signed j l a + signed j l 1 * b := by
  unfold signed; split_ifs <;> ring
theorem along_signed [LinearOrder H] (T : Finset H) (j : H) (k : K) (ψ : H → K) (y : H → W) (u : W → K) :
    (Lin.mk (∑ l ∈ T, signed j l (ψ l) - k) (T.toList.map fun l => (signed j l 1, y l))).eval u = -k + ∑ l ∈ T, signed j l (ψ l + u (y l)) := by
  rw [eval_along]; simp only [signed_add, Finset.sum_add_distrib]; ring
theorem eval_masked {n m : ℕ} (g : Fin n → K) (y : Fin n → W) (g' : Fin m → K) (y' : Fin m → W) (z : W) (u : W → K) :
    (Lin.mk 0 ((List.ofFn fun l => (g l, y l)) ++ (List.ofFn fun l => (g' l, y' l)) ++ [(1, z)])).eval u = ∑ l, g l * u (y l) + ∑ l, g' l * u (y' l) + u z := by
  simp only [eval_mk, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, comp_def, zero_add, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, add_zero]
end General
variable {p : Profile} {X : Firm p} {Y : X.Ledger}

theorem rowKey (slot j d ω mine ψ) : (Sworn.onRow (Y := Y) slot j d ω mine ψ .key).read id = Ledger.onRow slot j d ω mine ψ .key := by
  refine (rows_read .key _).trans (congrArg (fun g => Ledger.rows .key [g]) (Prod.ext ?_ (funext fun (u : X.KeyWire → X.R.K) => ?_)))
  · dsimp only
    rw [List.map_append, List.map_map]
    refine congrArg₂ _ ?_ (List.map_congr_left fun i _ => Prod.ext (funext fun u => along_mul ..) (funext fun u => eval_wire ..))
    split_ifs
    · exact congrArg₂ (fun a b => [a, b]) (Prod.ext (funext fun u => along_mul ..) (funext fun u => eval_one ..))
        (Prod.ext (funext fun u => along_mul ..) (funext fun u => eval_one ..))
    · rfl
  · refine (eval_total (K := X.R.K) _ u).trans ?_
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, comp_def, along_mul]
    rw [eval_mk, ← sub_zero (∑ l ∈ _, signed j l (ψ l).1), along_signed]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs
    · ring
    · rw [Finset.sum_empty]; ring
theorem rowWide (slot j d ω mine ψ) : (Sworn.onRow (Y := Y) slot j d ω mine ψ .wide).read id = Ledger.onRow slot j d ω mine ψ .wide := by
  refine (rows_read .wide _).trans (congrArg (fun g => Ledger.rows .wide [g]) (Prod.ext ?_ (funext fun (u : X.WideWire → X.R.L) => ?_)))
  · dsimp only
    rw [List.map_map]
    refine List.map_congr_left fun i _ => Prod.ext (funext fun u => along_mul ..) (funext fun (u : X.WideWire → X.R.L) => ?_)
    refine (eval_add (K := X.R.L) _ _ u).trans ?_
    rw [eval_masked, eval_num, ← sub_eq_add_neg]
  · refine (eval_total (K := X.R.L) _ u).trans ?_
    simp only [List.cons_append, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, comp_def, along_mul, along_signed, eval_times,
      eval_masked, List.filter_filter, ← Bool.decide_and]
    rw [sum_filter_range (fun i : Fin 16 => i.val < (d.view.steps.map (·.2)).sum), sum_filter_range]
    simp only [mul_assoc, ← Finset.mul_sum, and_comm]
    ring
theorem row (slot j d ω mine ψ) : (Sworn.onRow (Y := Y) slot j d ω mine ψ).read = Ledger.onRow slot j d ω mine ψ := by
  funext c
  cases c
  exacts [rowKey .., rowWide .., plain_read .lane _, plain_read .word _]
end Coded.Honest

theorem codedHonest : CodedHonest := fun _ _ _ => ⟨Coded.Honest.sums, Coded.Honest.keys, Coded.Honest.lanes, Coded.Honest.row⟩
end RobustTables
