import Ml87.Glaze.JointTest.Proof.Cells
import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.KeyOnly.Proof.Fixed
-- A copy of `JointTest.Proof.Shares`, cut to what is used here, with no constant changed.
/-! # Shares of a hidden value, and pads from pairwise masks -/
noncomputable section
namespace JointTest.Shares
open Common Function Finset Classical
variable {L M Γ Q α : Type} {R : Q → Type} [AddCommGroup Γ] [Fintype Γ]

/-! ## Uniform shares -/
/-- The vector is zero outside `S` and sums to `v` on `S`. -/
def Sums (S : Finset M) (v : Γ) (f : M → Γ) : Prop := (∀ j ∉ S, f j = 0) ∧ ∑ j ∈ S, f j = v
theorem pmf_eq_of_le {β : Type} {p p' : PMF β} (h : ∀ b, p b ≤ p' b) : p = p' := by
  refine PMF.ext fun b => le_antisymm (h b) (not_lt.1 fun c => ?_)
  have := ENNReal.tsum_lt_tsum (p.tsum_coe.trans_ne ENNReal.one_ne_top) h c
  rw [p.tsum_coe, p'.tsum_coe] at this
  exact lt_irrefl _ this
/-! ## Pairwise masks -/
variable [LinearOrder M]
/-- The pad under a table of masks. -/
def padOf (H : Finset M) (m : M × M → Γ) (i : M) : Γ := ∑ j ∈ H, if i < j then m (i, j) else if j < i then -m (j, i) else 0
omit [Fintype Γ] in
theorem sum_padOf (H : Finset M) (m : M × M → Γ) : ∑ i ∈ H, padOf H m i = 0 := by
  have e (i j : M) : (if i < j then m (i, j) else if j < i then -m (j, i) else 0) =
      (if i < j then m (i, j) else 0) - (if j < i then m (j, i) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [padOf, e, sum_sub_distrib]
  rw [sum_comm (s := H) (t := H) (f := fun i j => if j < i then m (j, i) else 0), sub_self]
/-- All pads of a label. -/
def padsOf (H : Finset M) (m : M × M → Γ) (i : M) : Γ := if i ∈ H then padOf H m i else 0
omit [Fintype Γ] in
theorem padsOf_add (H : Finset M) (m e : M × M → Γ) : padsOf H (m + e) = padsOf H m + padsOf H e := by
  funext i
  simp only [padsOf, padOf, Pi.add_apply]
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [add_comm]
  · simp
omit [Fintype Γ] in
theorem padsOf_onto {H : Finset M} {r : M} (hr : r ∈ H) {d : M → Γ} (hd : Sums H 0 d) : ∃ e, padsOf H e = d := by
  refine ⟨fun c => if c.2 = r then d c.1 else if c.1 = r then -d c.2 else 0, funext fun i => ?_⟩
  rw [padsOf]
  split_ifs with hi
  · by_cases c : i = r
    · subst c
      have := hd.2
      rw [← add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at this
      rw [this, padOf, ← add_sum_erase _ _ hi]
      simp only [lt_irrefl, if_false, zero_add]
      refine sum_congr rfl fun j hj => ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with a | a
      · simp [a, a.not_gt]
      · simp [a, a.ne']
    · rw [padOf, sum_eq_single_of_mem r hr fun j _ hj => by simp [hj, c]]
      rcases lt_or_gt_of_ne c with a | a
      · simp [a]
      · simp [a, a.not_gt, c]
  · exact (hd.1 i hi).symm
/-! ## Masks drawn whole at the first call of a label -/
section Whole
variable [Fintype M]
/-- A table of masks that agrees with those drawn so far. -/
def complete {C : Type} [Fintype C] [DecidableEq C] (T : C → Option Γ) : PMF (C → Γ) := (Common.unif (C → Γ)).map fun m c => (T c).getD (m c)
omit [LinearOrder M] [Fintype M] in
theorem complete_new {C : Type} [Fintype C] [DecidableEq C] {T : C → Option Γ} {c : C} (h : T c = none) :
    complete T = (Common.unif Γ).bind fun x => complete (update T c (some x)) := by
  refine ext_mean fun φ => ?_
  simp only [complete, mean_bind, mean_map]
  have e (x : Γ) : mean (Common.unif (C → Γ)) (fun m => φ fun d => (T d).getD (m d)) =
      mean (Common.unif (C → Γ)) fun m => φ fun d => (T d).getD ((m + Pi.single c x : C → Γ) d) :=
    (mean_unif_equiv (Equiv.addRight (Pi.single c x : C → Γ)) fun m => φ fun d => (T d).getD (m d)).symm
  rw [← mean_const (Common.unif Γ) (mean _ _), mean_congr _ fun x _ => e x, mean_comm, mean_comm (Common.unif Γ)]
  refine mean_congr _ fun m _ => ?_
  rw [← mean_unif_equiv (Equiv.addLeft (m c)) fun x => φ fun d => (update T c (some x) d).getD (m d)]
  refine mean_congr _ fun x _ => congrArg φ (funext fun d => ?_)
  by_cases a : d = c
  · subst a; simp [h]
  · simp [a]
omit [LinearOrder M] [Fintype M] in
theorem complete_run {C β : Type} [Fintype C] [DecidableEq C] (p : Prog C (fun _ => Γ) β) (T : C → Option Γ) :
    ((complete T).bind fun m => (fixed m p).map (·, m)) =
      (lawWith (ro fun _ => Common.unif Γ) p T).bind fun a => (complete a.2).map (a.1, ·) := by
  induction p generalizing T with
  | ret a => simp only [fixed, lawWith, PMF.pure_map, PMF.pure_bind]; rfl
  | draw l k ih =>
    simp only [fixed, lawWith, PMF.map_bind, PMF.bind_bind, ← ih]
    exact PMF.bind_comm ..
  | ask c k ih =>
    simp only [fixed, lawWith, PMF.bind_bind, ← ih]
    have known {T : C → Option Γ} {x : Γ} (h : T c = some x) : ((complete T).bind fun m => (fixed m (k (m c))).map (·, m)) =
        (complete T).bind fun m => (fixed m (k x)).map (·, m) := bind_congr_support _ fun m hm => by
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hm
      simp only [h, Option.getD_some]
    rcases h : T c with _ | x
    · rw [ro_none _ h, PMF.bind_map, complete_new h, PMF.bind_bind]
      refine congrArg _ (funext fun x => (known (update_self ..)).trans ?_)
      simp only [comp_apply]; congr!
    · rw [ro_some _ h, PMF.pure_bind, known h]
end Whole

end JointTest.Shares
