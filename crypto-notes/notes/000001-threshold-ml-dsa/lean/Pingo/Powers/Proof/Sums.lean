import Pingo.Powers.Proof.Basic
/-! Points of forms sum to values. -/
noncomputable section
namespace Pingo.Powers.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}
open Pingo.Seeds.Proof

variable (G) in
/-- Each drawn value lies on a polynomial of degree `f` through the points. -/
structure Spread (I : Fin G.T → G.Inputs) (J : G.Inputs) : Prop where
  secret : ∀ p, G.place.Shares univ G.f (fun j => (I j).secret p) (J.secret p)
  mask : ∀ r p, G.place.Shares univ G.f (fun j => (I j).mask r p) (J.mask r p)

theorem spread_points (L : G.Lay) (t : G.Table) (pid : G.Dg) : Spread G (points L · t pid) (values L t pid) :=
  ⟨fun _ => shares_point _ _, fun _ _ => shares_point _ _⟩

variable {I : Fin G.T → G.Inputs} {J : G.Inputs}

theorem shares_sub {T : ℕ} {F : Type} [Field F] {π : Places T F} {S : Finset (Fin T)} {d : ℕ} {y y' : Fin T → F} {v v' : F}
    (h : π.Shares S d y v) (h' : π.Shares S d y' v') : π.Shares S d (fun j => y j - y' j) (v - v') := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using shares_add h (shares_smul (-1) h')

theorem shares_wire (h : Spread G I J) (v : G.Seen) (a : G.Ser) (u : ℕ) :
    G.place.Shares univ G.f (fun j => mu v (I j) a u) (mu v J a u) := by
  cases u with
  | zero => exact h.secret none
  | succ u => exact shares_add (shares_const _ _ _) (h.mask _ _)

theorem shares_form (h : Spread G I J) (L : G.Lay) (r : ℕ) (v : G.Seen) (p : G.Place) :
    G.place.Shares univ (G.f + G.f) (fun j => form L r v (I j) p) (form L r v J p) := by
  cases p with
  | some a => exact shares_mul (shares_wire h v a _) (h.secret _)
  | none =>
    exact shares_sum _ fun a _ => shares_sum _ fun k _ => shares_smul _
      (shares_sub (shares_mul (shares_wire h v a _) (shares_wire h v a _)) (shares_mul (h.secret _) (shares_wire h v a _)))

theorem shares_delta (h : Spread G I J) (v : G.Seen) : G.place.Shares univ G.f (fun j => delta v (I j)) (delta v J) :=
  shares_add (shares_const _ _ _) (h.mask _ _)

theorem sum_term (ok : G.Ok) (h : Spread G I J) (L : G.Lay) (r : ℕ) (v : G.Seen) :
    ∑ j, term (G.place.weight j) L r v (I j) = truth L r v J := by
  have lt : G.f + G.f < G.T := by have := ok.majority; omega
  unfold truth term
  rw [← keep_sum]
  congr 1
  funext p
  simp only [Finset.sum_apply]
  rw [shares_weight (shares_sub (shares_form h L r v p) (shares_mono (h.mask r p) (Nat.le_add_right _ _))) lt, one_mul]

/-- The pads of pairs inside a set cancel. -/
theorem sum_symm {ι β : Type} [DecidableEq ι] [AddCommGroup β] (H : Finset ι) {p : ι → ι → β}
    (hp : ∀ j l, j ≠ l → p l j = -p j l) : ∑ j ∈ H, ∑ l ∈ H.erase j, p j l = 0 := by
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H ha ih =>
    have e : ∑ j ∈ H, ∑ l ∈ (insert a H).erase j, p j l = ∑ j ∈ H, (p j a + ∑ l ∈ H.erase j, p j l) :=
      sum_congr rfl fun j hj => by
        rw [erase_insert_of_ne (by rintro rfl; exact ha hj), sum_insert fun k => ha (mem_of_mem_erase k)]
    rw [sum_insert ha, erase_insert ha, e, sum_add_distrib, ih, add_zero, ← sum_add_distrib]
    exact sum_eq_zero fun j hj => by rw [hp a j (by rintro rfl; exact ha hj), add_neg_cancel]

theorem sum_padded {β : Type} [AddCommGroup β] (L : G.Lay) (a : Fin G.T → β)
    {p : Fin G.T → Fin G.T → β} (hp : ∀ j l, j ≠ l → p l j = -p j l) :
    ∑ j with Honest L j, (a j + ∑ l ∈ univ.erase j, p j l) =
      ∑ j, a j + ∑ l with ¬ Honest L l, (∑ j with Honest L j, p j l - a l) := by
  have split : ∀ j ∈ univ.filter (Honest L), ∑ l ∈ univ.erase j, p j l =
      ∑ l ∈ (univ.filter (Honest L)).erase j, p j l + ∑ l with ¬ Honest L l, p j l := fun j hj => by
    rw [← sum_filter_add_sum_filter_not (univ.erase j) (Honest L)]
    congr 2
    · ext l; simp
    · ext l
      simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
      rintro h rfl
      exact h (mem_filter.1 hj).2
  rw [sum_add_distrib, sum_congr rfl split, sum_add_distrib, sum_symm _ hp, zero_add, sum_sub_distrib,
    ← sum_filter_add_sum_filter_not univ (Honest L) a, sum_comm]
  abel

theorem padOf_swap (L : G.Lay) (v : G.View) (t : G.Table) (j l : Fin G.T) (ne : j ≠ l) : padOf L v t l j = -padOf L v t j l := by
  rw [padOf, padOf, ← keep_neg, pair_comm L l j, sign_swap ne]
  congr 1; funext p; simp
theorem padTo_swap (L : G.Lay) (v : G.View) (t : G.Table) (w j l : Fin G.T) (ne : j ≠ l) :
    padTo L v t w l j = -padTo L v t w j l := by
  rw [padTo, padTo, pair_comm L l j, sign_swap ne, neg_mul]

theorem open_group {L : G.Lay} {l : Fin G.T} (hl : ¬ Honest L l) {U : Sets G.T G.f} (hU : l ∉ U.1) : ¬ G.Secret (group L U) :=
  fun s => hU ((secret_group L U).1 s l hl)

theorem points_mix (L : G.Lay) {l : Fin G.T} (hl : ¬ Honest L l) (hid t : G.Table) (pid : G.Dg) :
    points L l (mix hid t) pid = points L l t pid :=
  points_congr fun _ hU => ⟨fun _ => mix_known _ _ _ (open_group hl hU), fun _ _ => mix_known _ _ _ (open_group hl hU)⟩

theorem blinded_mix (L : G.Lay) {l : Fin G.T} (hl : ¬ Honest L l) (v : G.View) (hid t : G.Table) (w : Fin G.T) :
    blinded L v (mix hid t) w l = blinded L v t w l := by
  rw [blinded, blinded, points_mix L hl, point_congr G.place (p' := fun U => t (.blind v.now w) (group L U))
    fun U hU => mix_known _ _ _ (open_group hl hU)]

theorem sums : Sums := fun G ok L v t => by
  have lt : G.f + G.f < G.T := by have := ok.majority; omega
  have one := sum_term ok (spread_points L t v.pid) L (v.len + 1) v.seen
  have two : ∀ w, ∑ j, blinded L v t w j = blindValue L v t w * delta v.seen (values L t v.pid) := fun w => by
    simp only [blinded, mul_assoc]
    exact shares_weight (shares_mul (shares_point _ _) (shares_delta (spread_points L t v.pid) v.seen)) lt
  refine ⟨one, ?_, two, fun w => ?_, fun hid => ⟨?_, fun w => ?_⟩⟩
  · rw [← one]
    exact sum_padded L _ (padOf_swap L v t)
  · rw [← two]
    exact sum_padded L _ (padTo_swap L v t w)
  · refine sum_congr rfl fun l hl => ?_
    have hl : ¬ Honest L l := (mem_filter.1 hl).2
    rw [termOf, termOf, points_mix L hl]
    refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
    have : ¬ G.Secret (pair L j l) := fun s => hl ((secret_pair L j l).1 s).2
    simp only [padOf, mix_known _ _ _ this]
  · refine sum_congr rfl fun l hl => ?_
    have hl : ¬ Honest L l := (mem_filter.1 hl).2
    rw [blinded_mix L hl]
    refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
    have : ¬ G.Secret (pair L j l) := fun s => hl ((secret_pair L j l).1 s).2
    simp only [padTo, mix_known _ _ _ this]

end Pingo.Powers.Proof
