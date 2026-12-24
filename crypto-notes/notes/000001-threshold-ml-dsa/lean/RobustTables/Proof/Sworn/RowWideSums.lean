import RobustTables.Proof.Sworn.Plan
import RobustTables.Proof.After.Trail

/-! # The row of a dispute modulo `P`: sums over the requests of a list, and residues -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open RobustTables.After (upon upon_mono done_upTo sent_upTo done_eq bodyView_released)
namespace WideRow

/-! ## Sums over the requests -/
section Sums
variable {A : Type} [AddCommMonoid A] (v : View p)
theorem sum_steps (D : ℕ → ℕ) (mono : Monotone D) (zero : D 0 = 0) (i : ℕ) (x : A) (k : ℕ) :
    ((List.range' 1 k).map fun n => if D (n - 1) ≤ i ∧ i < D n then x else 0).sum = if i < D k then x else 0 := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    have : D k ≤ D (k + 1) := mono (Nat.le_succ k)
    rw [List.range'_concat, List.map_append, List.sum_append, ih, List.map_singleton, List.sum_singleton, one_mul, add_comm 1 k, Nat.add_sub_cancel]
    split_ifs <;> first | omega | simp
/-- A position is masked in one request. -/
theorem sum_masked (i : ℕ) (x : A) : ((List.range' 1 v.steps.length).map fun n => if Masked (upTo v n) i then x else 0).sum =
    if i < (v.steps.map (·.2)).sum then x else 0 := by
  have e : upon v v.steps.length = (v.steps.map (·.2)).sum := by rw [upon, List.take_length]
  rw [← e, ← sum_steps (upon v) (fun _ _ => upon_mono v) rfl i x]
  refine congrArg List.sum (List.map_congr_left fun n hn => if_congr ?_ rfl rfl)
  rw [List.mem_range'_1] at hn
  rw [Masked, done_upTo v (by omega)]
  rfl
theorem done_le {n : ℕ} (h : n ≤ v.steps.length) : done (upTo v n) ≤ done v := by
  rw [done_upTo v h, done_eq]; exact upon_mono v (by omega)
/-- A position is released in one request. -/
theorem sum_released (i : ℕ) (f : View p → A) :
    ((List.range' 1 v.steps.length).map fun n => if Released (upTo v n) i then f (upTo v n) else 0).sum = if i < done v then f (bodyView v i) else 0 := by
  rw [← List.sum_toFinset _ List.nodup_range']
  split_ifs with h
  · obtain ⟨n, a, b, e, r, one⟩ := bodyView_released h
    rw [sum_eq_single_of_mem n (List.mem_toFinset.2 (List.mem_range'_1.2 ⟨a, by omega⟩)) fun m hm ne => ?_, if_pos r, e]
    rw [List.mem_toFinset, List.mem_range'_1] at hm
    exact if_neg fun z => ne (one m hm.1 (by omega) z)
  · refine sum_eq_zero fun n hn => if_neg fun z => h ?_
    rw [List.mem_toFinset, List.mem_range'_1] at hn
    exact z.2.trans_le (done_le v (by omega))
end Sums
theorem sent_body {v : View p} {i : ℕ} (h : i < done v) : sent (bodyView v i) ≤ i := by
  obtain ⟨n, -, -, e, r, -⟩ := bodyView_released h
  exact e ▸ r.1
/-- The number of a position is reported in the request that releases it. -/
theorem reported_body {v : View p} (reg : Regular v) {i : ℕ} (h : i < done v) : reported (bodyView v i) i = reported v i := by
  obtain ⟨n, -, -, e, r, -⟩ := bodyView_released h
  have lt : i < ((v.steps.take n).flatMap (·.1)).length := r.2.trans_eq (reg.1 n).symm
  rw [e, reported, reported]
  conv_rhs => rw [← List.take_append_drop n v.steps, List.flatMap_append, List.getD_append _ _ _ _ lt]
  rfl
/-- The entries at a place, request by request. -/
theorem gathered_at {A : Type} [AddCommMonoid A] (φ : X.Opens →+ A) (first : ∀ m, φ (m, 0) = 0) (j : p.Party) (v : View p)
    (g : (l : Label p) → Finset p.Party → l.Msg X.R) : φ (gathered j v g) =
      ((List.range' 1 v.steps.length).map fun n => φ (spread (.step (upTo v n)) (Label.gather j (.step (upTo v n)) (g (.step (upTo v n)))))).sum := by
  rw [gathered, trail, List.map_cons, List.sum_cons, map_add, map_list_sum, List.map_map, List.map_map]
  exact (congrArg (· + _) (first _)).trans (zero_add _)
def maskAt (i : Fin 16) : X.Opens →+ Fp := ⟨⟨fun x => x.2.2.1 i, rfl⟩, fun _ _ => rfl⟩
def guardAt (i : Fin 16) (g : p.Party) : X.Opens →+ X.R.L := ⟨⟨fun x => x.2.2.2.1 i g, rfl⟩, fun _ _ => rfl⟩

/-! ## Residues -/
section Residues
variable {K : Type} [Field K] [Fintype K] (S : Subring K)
theorem inverse_mem {x : K} (h : x ∈ S) : Ring.inverse x ∈ S := by
  rw [Ring.inverse_eq_inv']
  by_cases z : x = 0
  · rw [z, inv_zero]; exact S.zero_mem
  · have two : 1 < Fintype.card K := Fintype.one_lt_card
    have e : x ^ (Fintype.card K - 2) * x = 1 := by
      rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega, FiniteField.pow_card_sub_one_eq_one x z]
    rw [← eq_inv_of_mul_eq_one_left e]
    exact S.pow_mem h _
variable {S} {π : Points p.Party K} (hx : ∀ j, π.x j ∈ S)
include hx
theorem weight_mem (O : Finset p.Party) (j : p.Party) : π.weight 0 O j ∈ S :=
  S.prod_mem fun l _ => S.mul_mem (S.sub_mem S.zero_mem (hx l)) (inverse_mem S (S.sub_mem (hx j) (hx l)))
theorem phi_mem {a z : K} (ha : a ∈ S) (hz : z ∈ S) (U : Finset p.Party) : π.phi a U z ∈ S :=
  S.prod_mem fun l _ => S.mul_mem (S.sub_mem hz (hx l)) (inverse_mem S (S.sub_mem ha (hx l)))
theorem fill_mem {x : K} {y : p.Party → K} (h : x ∈ S) (hy : ∀ l, y l ∈ S) (B : Finset p.Party) (j : p.Party) : π.fill 0 B x y j ∈ S :=
  S.add_mem (S.mul_mem h (phi_mem hx S.zero_mem (hx j) B)) (S.sum_mem fun l _ => S.mul_mem (hy l)
    (S.mul_mem (S.mul_mem (S.sub_mem (hx j) S.zero_mem) (inverse_mem S (S.sub_mem (hx l) S.zero_mem))) (phi_mem hx (hx l) (hx j) _)))
end Residues
theorem masked_mem (hx : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) (C' : Finset p.Party) {k m n : Wire.Named X.R} (hk : Residues k) (hm : Residues m) (hn : Residues n)
    (g u : Fin 256 → Fp) (r : Fp) (c : Chal) (j : p.Party) : Wire.masked C' k m n g u r c j ∈ X.R.up.range :=
  add_mem (add_mem (sum_mem fun i _ => mul_mem (intCast_mem _ _) (fill_mem hx ⟨_, rfl⟩ (hm.2.1 i) _ _))
    (sum_mem fun i _ => mul_mem (intCast_mem _ _) (fill_mem hx ⟨_, rfl⟩ (hk.1 i) _ _))) (fill_mem hx ⟨_, rfl⟩ hn.2.2 _ _)
theorem up_pr {ε : ℝ} (ok : X.R.Ok ε) {x : X.R.L} (h : x ∈ X.R.up.range) : X.R.up (X.R.pr x) = x := by
  obtain ⟨a, rfl⟩ := h
  rw [ok.back]
/-- A value that is read at a holder is its point. -/
theorem fill_self {K : Type} [CommRing K] (π : Points p.Party K) {B : Finset p.Party} {j : p.Party} (h : j ∉ B) (r : K) (y : p.Party → K) :
    π.fill (π.x j) B r y j = r := by
  have one : π.phi (π.x j) B (π.x j) = 1 := prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (π.apart j u fun e => h (e ▸ hu))
  simp only [Points.fill, one, mul_one, sub_self, zero_mul, mul_zero, sum_const_zero, add_zero]

end WideRow
end RobustTables.Sworn
