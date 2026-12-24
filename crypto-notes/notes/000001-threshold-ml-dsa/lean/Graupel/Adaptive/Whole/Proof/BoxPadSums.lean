import Common.Hops.Proof.TableName
import Common.Tools.Mean
import Graupel.Adaptive.Whole.Proof.Boxes
import Graupel.Proof.UpPadBase
/-! # Pairwise pads: sums over a set of signers, and means under linear conditions -/
noncomputable section
namespace Graupel.Falls.Pad
open Classical Finset Function Common Graupel.Proof Graupel.Proof.Up
open scoped ENNReal
variable {G : Type} [AddCommGroup G]

/-- The signed sum of the pads of j with the other signers of H. -/
def ins (E : Party × Party → G) (H : Finset Party) (j : Party) : G := ∑ k ∈ H.erase j, signed j k (E (min j k, max j k))
theorem sum_ins (E : Party × Party → G) (H : Finset Party) : ∑ j ∈ H, ins E H j = 0 :=
  Up.Pad.sum_sum (M := Unit) (fun z => some (E z.2)) () H
theorem signed_signed (j k : Party) (x : G) : signed j k (signed j k x) = x := by unfold signed; split_ifs <;> simp
theorem signed_swap {j k : Party} (h : j ≠ k) (x : G) : signed k j x = -signed j k x := by
  unfold signed; rcases lt_or_gt_of_ne h with l | l <;> simp [l, l.not_gt]
theorem signed_eq {j k : Party} {x y : G} : signed j k x = y ↔ x = signed j k y :=
  ⟨fun h => by rw [← h, signed_signed], fun h => by rw [h, signed_signed]⟩
theorem pair_eq {a b j k : Party} (h : (min a b, max a b) = (min j k, max j k)) : a = j ∧ b = k ∨ a = k ∧ b = j :=
  (Up.Pad.cell_eq (n := ()) (n' := ()) (congrArg (Prod.mk ()) h)).2
/-- The pads of i with the signers of H come from e. -/
def merge (i : Party) (H : Finset Party) (e : Party → G) (E : Party × Party → G) : Party × Party → G := fun z =>
  if z.1 = i ∧ z.2 ∈ H ∧ i < z.2 then e z.2 else if z.2 = i ∧ z.1 ∈ H ∧ z.1 < i then e z.1 else E z
omit [AddCommGroup G] in
theorem merge_at {i k : Party} {H : Finset Party} (hi : i ∉ H) (hk : k ∈ H) (e : Party → G) (E) :
    merge i H e E (min i k, max i k) = e k := by
  have n : i ≠ k := fun c => hi (c ▸ hk)
  rcases lt_or_gt_of_ne n with l | l <;> simp [merge, l.le, l, hk, hi, l.ne]
omit [AddCommGroup G] in
theorem merge_off {i a b : Party} {H : Finset Party} (ha : a ≠ i) (hb : b ≠ i) (e : Party → G) (E) :
    merge i H e E (min a b, max a b) = E (min a b, max a b) := by
  rcases le_total a b with l | l <;> simp [merge, l, ha, hb]
theorem ins_merge_self (i : Party) (H : Finset Party) (e : Party → G) (E) :
    ins (merge i (H.erase i) e E) H i = ∑ k ∈ H.erase i, signed i k (e k) :=
  sum_congr rfl fun k hk => by rw [merge_at (notMem_erase i H) hk]
theorem ins_merge {i k : Party} {H : Finset Party} (hi : i ∈ H) (hk : k ∈ H.erase i) (e : Party → G) (E) :
    ins (merge i (H.erase i) e E) H k = ins E (H.erase i) k - signed i k (e k) := by
  have n := ne_of_mem_erase hk
  rw [ins, ← add_sum_erase _ _ (mem_erase.2 ⟨n.symm, hi⟩), min_comm, max_comm, merge_at (notMem_erase i H) hk,
    signed_swap n.symm, ins, erase_right_comm, neg_add_eq_sub]
  exact congrArg (· - _) (sum_congr rfl fun l hl => by rw [merge_off n (ne_of_mem_erase (mem_of_mem_erase hl))])

variable [Fintype G]
/-- The number of pads. -/
abbrev size (G : Type) [Fintype G] : ℝ≥0∞ := Fintype.card G
theorem one (v : G) (Φ : G → ℝ≥0∞) : mean (unif G) (fun y => size G * ind (y = v) * Φ y) = Φ v := by
  unfold mean
  rw [tsum_eq_single v fun y h => by simp [ind_neg h]]
  beta_reduce
  rw [ind_pos rfl, mul_one, PMF.uniformOfFintype_apply, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
theorem redraw {A : Type} [DecidableEq A] [Fintype (A → G)] (a : A) (K : (A → G) → ℝ≥0∞) :
    mean (unif (A → G)) K = mean (unif (A → G)) fun u => mean (unif G) fun y => K (update u a y) := by
  have inv : Involutive fun u : (A → G) × G => (update u.1 a u.2, u.1 a) := fun u => by simp
  rw [← mean_unif_prod fun u : (A → G) × G => K (update u.1 a u.2)]
  refine Eq.trans ?_ (mean_unif_equiv inv.toPerm fun u => K u.1).symm
  rw [mean_unif_prod]
  simp only [mean_const]
theorem agree (v : Party → G) (D : Finset Party) :
    mean (unif (Party → G)) (fun u => size G ^ #D * ind (∀ k ∈ D, u k = v k)) = 1 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert j D n ih =>
    rw [redraw j, ← ih]
    refine congrArg _ (funext fun u => Eq.trans (congrArg _ (funext fun y => ?_)) (one (v j) fun _ => _))
    rw [card_insert_of_notMem n, ind_congr (p' := y = v j ∧ ∀ k ∈ D, u k = v k), ind_and]
    · ring
    · simp only [forall_mem_insert, update_self]
      exact and_congr_right fun _ => forall₂_congr fun k hk => by rw [update_of_ne fun (c : k = j) => n (c ▸ hk)]
/-- The sums of signers that leave one signer out are independent and uniform. -/
theorem mass {H : Finset Party} {i : Party} (hi : i ∈ H) (v : Party → G) (D : Finset Party) (sub : D ⊆ H.erase i) :
    mean (unif (Party × Party → G)) (fun E => size G ^ #D * ind (∀ k ∈ D, ins E H k = v k)) = 1 := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert j D n ih =>
    have ji := ne_of_mem_erase (sub (mem_insert_self ..))
    rw [redraw (min j i, max j i), ← ih ((subset_insert ..).trans sub)]
    refine congrArg _ (funext fun E => Eq.trans (congrArg _ (funext fun y => ?_))
      (one (signed j i (v j - ∑ k ∈ (H.erase j).erase i, signed j k (E (min j k, max j k)))) fun _ => _))
    rw [card_insert_of_notMem n, ind_congr (p' := y = _ ∧ ∀ k ∈ D, ins E H k = v k), ind_and]
    · ring
    · simp only [forall_mem_insert]
      refine and_congr ?_ (forall₂_congr fun k hk => Eq.congr_left (sum_congr rfl fun l hl => ?_))
      · rw [ins, ← add_sum_erase _ _ (mem_erase.2 ⟨ji.symm, hi⟩), update_self, ← signed_eq, eq_sub_iff_add_eq]
        refine Eq.congr_left (congrArg _ (sum_congr rfl fun l hl => ?_))
        rw [update_of_ne fun c => (pair_eq c).elim (fun c => ne_of_mem_erase hl c.2) fun c => ji c.1]
      · rw [update_of_ne fun c => (pair_eq (a := k) (b := l) (j := j) (k := i) c).elim (fun c => n (c.1 ▸ hk))
          fun c => ne_of_mem_erase (sub (mem_insert_of_mem hk)) c.1]
theorem mean_merge {i : Party} {H : Finset Party} (hi : i ∉ H) (Ψ : (Party × Party → G) → ℝ≥0∞) :
    mean (unif (Party × Party → G)) Ψ =
      mean (unif (Party → G)) fun e => mean (unif (Party × Party → G)) fun E => Ψ (merge i H e E) := by
  let f (u : (Party → G) × (Party × Party → G)) : (Party → G) × (Party × Party → G) :=
    (fun k => if k ∈ H then u.2 (min i k, max i k) else u.1 k, merge i H u.1 u.2)
  have inv : Involutive f := fun u => by
    refine Prod.ext (funext fun k => ?_) (funext fun z => ?_)
    · by_cases h : k ∈ H
      · simp only [f, if_pos h, merge_at hi h]
      · simp only [f, if_neg h]
    · show merge i H _ (merge i H u.1 u.2) z = u.2 z
      rcases z with ⟨a, b⟩
      unfold merge
      split_ifs with c c'
      · obtain ⟨rfl, m, l⟩ := c
        simp only [f, if_pos m, min_eq_left l.le, max_eq_right l.le]
      · obtain ⟨rfl, m, l⟩ := c'
        simp only [f, if_pos m, min_eq_right l.le, max_eq_left l.le]
      · rfl
  rw [← mean_unif_prod fun u : (Party → G) × (Party × Party → G) => Ψ (merge i H u.1 u.2)]
  refine Eq.trans ?_ (mean_unif_equiv inv.toPerm fun u => Ψ u.2).symm
  rw [mean_unif_prod]
  exact (mean_const ..).symm
theorem solve {i j : Party} {H : Finset Party} (hj : j ∈ H) (u : G) (Ψ : (Party → G) → ℝ≥0∞) :
    mean (unif (Party → G)) (fun e => Ψ (update e j (signed i j (u - ∑ k ∈ H.erase j, signed i k (e k))))) =
      mean (unif (Party → G)) fun e => size G * ind (∑ k ∈ H, signed i k (e k) = u) * Ψ e := by
  refine Eq.trans ?_ (redraw j _).symm
  refine congrArg _ (funext fun e => Eq.trans (one _ fun y => Ψ (update e j y)).symm (congrArg _ (funext fun y => ?_)))
  rw [← add_sum_erase _ _ hj, update_self, ind_congr (p := y = _)]
  rw [← signed_eq, eq_sub_iff_add_eq]
  exact Eq.congr_left (congrArg _ (sum_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_erase hl)]))
end Graupel.Falls.Pad
