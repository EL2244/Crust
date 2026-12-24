import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Groups.Proof.Key.One
import Ml87.Glaze.SetCounts.Proof.Key.Splits
import Ml87.Glaze.SetCounts.Statement.Embed
-- A copy of `Glaze.SetCounts.Proof.Key.Apart` at the constants of ML-DSA-87.
/-! # A deal, coefficient by coefficient, apart from the values that read no inner copy -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Common Common.Gauss Common.Subgaussian Real Classical Function Polynomial Glaze.Game.Joined.Groups Key
open Glaze.Game (indep_again indep_eq_pi)
open Finset hiding pi
open scoped ENNReal
variable {n r : ℕ} [Fact r.Prime] {κ : Key n} {ι ι' β : Type} [Fintype ι] [Fintype ι']

theorem indep_swap (p : ι' → ι → PMF β) : indep (fun x => indep fun k => p k x) = (pi fun k => pi (p k)).map swap := PMF.ext fun x => by
  refine .trans ?_ (map_equiv_apply _ (Equiv.piComm fun _ _ => β) x).symm
  simp only [indep_eq_pi, pi_apply]
  exact prod_comm
theorem mean_anew (p : ι → PMF β) (P : ι → Prop) [DecidablePred P] [Fintype {i // P i}] (F : (ι → β) → ℝ≥0∞) : mean (indep p) F =
    mean (indep fun i : {i // P i} => p i) fun y => mean (indep p) fun x => F fun i => if h : P i then y ⟨i, h⟩ else x i := by
  rw [mean_comm]
  conv_lhs => rw [indep_again p p P fun _ _ => rfl]
  simp only [mean_bind, mean_map]

/-! ## The parts of a deal -/
variable (U : Finset κ.Party)
abbrev Outside := {i : κ.Party // i ∉ U}
theorem own_apart {i : κ.Party} (h : i ∉ U) : Disjoint (Copy.own i).set U := disjoint_singleton_left.2 h
def ownOf (i : Outside U) : Inner U := ⟨.own i, own_apart U i.2⟩
def var (k : Fin (n * 256)) (x : Inner U) : ℝ := κ.steps #x.1.set k
abbrev Cell := ((Inner U → ℤ) × (Outside U → ℤ)) × ℤ
variable {U}
/-- The known values, with the offsets and residues of `z` in place, and the hidden part of `z`. -/
def patch (z : Fin (n * 256) → Cell U) (o : Deal κ r) : Deal κ r × Vec n ℤ :=
  (⟨fun x => if h : Disjoint x.set U then fun k => (z k).1.1 ⟨x, h⟩ else o.copy x,
    fun i => if h : i ∈ U then o.noise i else fun k => (z k).1.2 ⟨i, h⟩ - (z k).1.1 (ownOf U ⟨i, h⟩), o.point⟩, fun k => (z k).2)
def made (c : κ.Copy → Vec n ℤ) (ψ : κ.Party → Vec n ℤ) (f : Fin (κ.T - 1) → κ.Front → ZMod r) : Deal κ r :=
  ⟨c, ψ, fun i => front r (Deal.mk (r := r) c ψ 0).secret + ∑ e, xAt r i ^ (e.val + 1) • f e⟩
theorem mean_deal (F : Deal κ r → ℝ≥0∞) : mean (deal κ r) F =
    mean (indep fun x : κ.Copy => indep fun k => gauss √(κ.steps #x.set k)) fun c =>
      mean (indep fun _ : κ.Party => indep fun _ => gauss √(8192 * κ.m ^ 2)) fun ψ => mean (Common.unif _) fun f => F (made c ψ f) := by
  simp only [deal, mean_bind', mean_pure']; rfl
theorem card_out (c : Fine κ U) : Fintype.card (Outside U) = κ.m := by
  rw [← c.outside, Fintype.card_subtype]; congr 1; ext; simp
/-- `1 - L` has no constant term and a degree under `T`. -/
theorem away_sum (c : Fine κ U) (h : κ.N < r) : ∃ l : Fin (κ.T - 1) → ZMod r, ∀ i, 1 - away r U i = ∑ e, xAt r i ^ (e.val + 1) * l e := by
  let p : (ZMod r)[X] := 1 - ∏ u ∈ U, (C (xAt r u) - X) * C (xAt r u)⁻¹
  have deg : p.natDegree < κ.T - 1 + 1 := Nat.lt_succ_of_le <| (natDegree_sub_le ..).trans <| max_le (by simp) <|
    (natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun u _ => by compute_degree).trans_eq (by rw [c.card, smul_eq_mul, mul_one]))
  have zero : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [p, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X, sub_zero]
    rw [prod_eq_one fun u _ => mul_inv_cancel₀ (xAt_ne h u), sub_self]
  refine ⟨fun e => p.coeff (e + 1), fun i => ?_⟩
  have := eval_eq_sum_range' deg (xAt r i)
  rw [sum_range_succ', zero, zero_mul, add_zero, sum_range] at this
  simp only [p, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X] at this
  exact this.trans (sum_congr rfl fun e _ => mul_comm ..)
/-- The points of the known polynomial read the parts of `U` and uniform coefficients alone. -/
theorem mean_points (c : Fine κ U) (h : κ.N < r) (x ψ) (G : (κ.Party → κ.Front → ZMod r) → ℝ≥0∞) : mean (Common.unif _) (fun f => G (known U (made x ψ f)).point) =
    mean (Common.unif (Fin (κ.T - 1) → κ.Front → ZMod r)) fun f => G fun i => front r (∑ u ∈ U, (Deal.mk (r := r) x ψ 0).part u) + ∑ e, xAt r i ^ (e.val + 1) • f e := by
  obtain ⟨l, hl⟩ := away_sum c h
  conv_rhs => rw [← mean_unif_equiv (Equiv.addRight fun e => l e • front r ((Deal.mk (r := r) x ψ 0).hidden U))]
  refine congrArg _ (funext fun f => congrArg G (funext fun i => ?_))
  have split : (Deal.mk (r := r) x ψ 0).secret = (Deal.mk (r := r) x ψ 0).hidden U + ∑ u ∈ U, (Deal.mk (r := r) x ψ 0).part u := by
    rw [Deal.secret, Deal.hidden, ← sum_filter_not_add_sum_filter univ (· ∈ U), filter_univ_mem]
  change front r (Deal.mk (r := r) x ψ 0).secret + _ - away r U i • front r ((Deal.mk (r := r) x ψ 0).hidden U) = _
  rw [split, show away r U i = 1 - ∑ e, xAt r i ^ (e.val + 1) * l e by rw [← hl, sub_sub_cancel]]
  generalize (Deal.mk (r := r) x ψ 0).hidden U = s
  generalize ∑ u ∈ U, (Deal.mk (r := r) x ψ 0).part u = a
  funext k
  simp only [Equiv.coe_addRight, front, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_add, mul_add, sum_add_distrib,
    sub_mul, sum_mul, mul_assoc]
  ring
/-- **A deal.** Offsets, residues and the hidden part are drawn place by place, and the other known values come from a deal of their own. -/
theorem mean_shown (c : Fine κ U) (hr : κ.N < r) (F : Deal κ r × Vec n ℤ → ℝ≥0∞) : mean (deal κ r) (fun d => F (known U d, d.hidden U)) =
    mean (pi fun k => oneTrue κ.m (ownOf U) (var U k)) fun z => mean (deal κ r) fun d => F (patch z (known U d)) := by
  have inner : (indep fun x : Inner U => indep fun k => gauss √(κ.steps #x.1.set k)) = _ := indep_swap fun k x => gauss √(var U k x)
  have noise : (indep fun _ : Outside U => indep fun _ : Fin (n * 256) => gauss √(8192 * κ.m ^ 2)) = _ := indep_swap fun _ _ => gauss √(8192 * κ.m ^ 2)
  simp only [oneTrue, residues, pi_bind, pi_map, mean_bind, mean_map]
  rw [mean_deal, mean_anew _ fun x : κ.Copy => Disjoint x.set U, inner, mean_map]
  refine congrArg _ (funext fun g => ?_)
  refine (congrArg _ (funext fun n => mean_anew _ (· ∉ U) _)).trans ?_
  rw [noise, mean_comm, mean_map]
  refine congrArg _ (funext fun h => ?_)
  rw [mean_deal]
  refine congrArg _ (funext fun y => congrArg _ (funext fun ψ => ?_))
  set y' : κ.Copy → Vec n ℤ := fun x => if h : Disjoint x.set U then swap g ⟨x, h⟩ else y x with hn
  set ψ' : κ.Party → Vec n ℤ := fun i => if hi : i ∉ U then swap h ⟨i, hi⟩ else ψ i with hψ
  set z : Fin (n * 256) → Cell U := fun k => closing (g k) (fun i => g k (ownOf U i) + h k i - 32 * κ.m * ((g k (ownOf U i) + h k i + 16 * κ.m) / (32 * κ.m)),
    ∑ i, (g k (ownOf U i) + h k i + 16 * κ.m) / (32 * κ.m)) with hz
  have part (f : Fin (κ.T - 1) → κ.Front → ZMod r) (i : Outside U) (k) : (made y' ψ' f).part i k = (g k (ownOf U i) + h k i + 16 * κ.m) / (32 * κ.m) := by
    simp only [Deal.part, made, hn, hψ, dif_pos (own_apart U i.2), dif_pos i.2]; rfl
  have hid (f : Fin (κ.T - 1) → κ.Front → ZMod r) (k) : (made y' ψ' f).hidden U k = (z k).2 := by
    rw [Deal.hidden, Finset.sum_apply, sum_subtype (p := (· ∉ U)) _ (by simp)]; exact sum_congr rfl fun i _ => part f i k
  have e (f : Fin (κ.T - 1) → κ.Front → ZMod r) : (known U (made y' ψ' f), (made y' ψ' f).hidden U) = patch z ⟨y, ψ, (known U (made y' ψ' f)).point⟩ := by
    refine Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => ?_) (funext fun i => ?_)) (funext (hid f))
    · by_cases hx : Disjoint x.set U
      · refine (if_pos hx).trans (.trans (funext fun k => ?_) (dif_pos hx).symm)
        rw [Pi.sub_apply, Pi.smul_apply, hid, nsmul_eq_mul]; simp only [made, hn, dif_pos hx]; rfl
      · exact (if_neg hx).trans ((dif_neg hx).trans (by rw [dif_neg hx]))
    · by_cases hi : i ∈ U
      · exact (if_pos hi).trans ((dif_neg (not_not.2 hi)).trans (by rw [dif_pos hi]))
      · refine (if_neg hi).trans (.trans (funext fun k => ?_) (dif_neg hi).symm)
        rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hid, part f ⟨i, hi⟩, nsmul_eq_mul, nsmul_eq_mul]
        simp only [made, hψ, dif_pos hi, hz, closing, swap]; push_cast; ring
  have e' (f : Fin (κ.T - 1) → κ.Front → ZMod r) : patch z (known U (made y ψ f)) = patch z ⟨y, ψ, (known U (made y ψ f)).point⟩ :=
    Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => dite_congr rfl (fun _ => rfl) fun hx => if_neg hx) (funext fun i => dite_congr rfl (fun hi => if_pos hi) fun _ => rfl)) rfl
  have same : ∑ u ∈ U, (Deal.mk (r := r) y' ψ' 0).part u = ∑ u ∈ U, (Deal.mk (r := r) y ψ 0).part u := sum_congr rfl fun u hu => funext fun k => by
    simp only [Deal.part, hn, hψ, dif_neg (not_not.2 hu), dif_neg fun d : Disjoint (Copy.own u).set U => disjoint_singleton_left.1 d hu]
  simp only [e, e']
  rw [mean_points c hr y' ψ' fun p => F (patch z ⟨y, ψ, p⟩), mean_points c hr y ψ fun p => F (patch z ⟨y, ψ, p⟩), same]
/-- **The reduction** makes its values in the same form. -/
theorem mean_opened (g : Fin (n * 256) → Inner U → ℤ) (F : Deal κ r × Vec n ℤ → ℝ≥0∞) : mean (opened U r (swap g)) F =
    mean (pi fun k => (drawn κ.m fun i => g k (ownOf U i)).map (closing (g k))) fun z => mean (deal κ r) fun d => F (patch z (known U d)) := by
  have box : (indep fun _ : Outside U => indep fun _ : Fin (n * 256) => interval (-16 * κ.m) (32 * κ.m - 1)) = _ :=
    indep_swap fun _ _ => interval (-16 * κ.m) (32 * κ.m - 1)
  simp only [opened, drawn, pi_bind, pi_map, mean_bind, mean_map, mean_bind', mean_pure']
  rw [mean_anew _ (· ∉ U), box, mean_map]
  refine congrArg _ (funext fun h => (congrArg _ (funext fun v => ?_)).trans (mean_const ..))
  have mid (k) : ∑ i with i ∉ U, ((if h : Disjoint (Copy.own i).set U then swap g ⟨.own i, h⟩ else 0) k - (if hi : i ∉ U then swap h ⟨i, hi⟩ else v i) k) =
      ∑ i, (g k (ownOf U i) - h k i) := by
    rw [sum_subtype (p := (· ∉ U)) _ (by simp)]
    exact sum_congr rfl fun i _ => by rw [dif_pos (own_apart U i.2), dif_pos i.2]; rfl
  rw [indep_eq_pi]
  refine congrArg₂ _ (congrArg _ (funext fun k => by rw [← mid k])) (funext fun s => congrArg _ (funext fun d => congrArg F ?_))
  refine Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => ?_) (funext fun i => ?_)) rfl
  · by_cases hx : Disjoint x.set U
    · refine (if_pos hx).trans (.trans (funext fun k => ?_) (dif_pos hx).symm)
      rw [Pi.sub_apply, Pi.smul_apply, dif_pos hx, nsmul_eq_mul]; rfl
    · rw [if_neg hx, dif_neg hx]
  · by_cases hi : i ∈ U
    · rw [if_pos hi, dif_pos hi]
    · refine (if_neg hi).trans (.trans (funext fun k => ?_) (dif_neg hi).symm)
      dsimp only
      rw [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, dif_pos hi, dif_pos (own_apart U hi), nsmul_eq_mul]; simp only [closing, ownOf, swap]; push_cast; ring

/-! ## The hidden part given the known values -/
theorem exp_iota (m : ℕ) : exp (m * iota) = Glaze.Game.Joined.Groups.band ^ m := by rw [exp_nat_mul, show iota = log Glaze.Game.Joined.Groups.band from rfl, exp_log (zero_lt_one.trans_le one_le_band)]
theorem var_gt (c : Fine κ U) (k) (x : Inner U) : 4 < var U k x := steps_gt c.range x.1 k
theorem inner_nonempty (c : Fine κ U) : Nonempty (Inner U) :=
  (Fintype.card_pos_iff.1 ((card_out c).symm ▸ Nat.succ_pos _ : 0 < Fintype.card (Outside U))).map (ownOf U)
/-- The offsets and residues at one place, read from the known values. -/
def readAt (U : Finset κ.Party) (o : Deal κ r) (k : Fin (n * 256)) : (Inner U → ℤ) × (Outside U → ℤ) := (fun x => o.copy x.1 k, fun i => o.copy (.own i) k + o.noise i k)
omit [Fact r.Prime] in
theorem readAt_patch (z : Fin (n * 256) → Cell U) (o : Deal κ r) (k) : readAt U (patch z o).1 k = (z k).1 := by
  refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
  · simp only [readAt, patch, dif_pos x.2]
  · simp only [readAt, patch, dif_pos (own_apart U i.2), dif_neg i.2]; exact add_sub_cancel ..
theorem hides : Hides := fun n κ r _ U c hr hU => by
  have c : Fine κ U := ⟨c, hU⟩
  have := inner_nonempty c
  choose p hp near using fun k => one_hides (e := ownOf U) (V := var U k) (v := (precision U 0 k)⁻¹) (m_pos κ) (card_out c) (fun x => by linarith [var_gt c k x])
    (by simp only [precision, var, sub_zero])
  refine ⟨fun o k => p k (readAt U o k), ext_mean fun F => ?_, fun o k => ?_⟩
  · simp only [mean_map, mean_bind', mean_pure', indep_eq_pi]
    rw [mean_shown c hr F, mean_shown c hr fun x => mean (pi fun k => p k (readAt U x.1 k)) fun s => F (x.1, s), funext hp]
    simp only [pi_bind, pi_map, mean_bind, mean_map, readAt_patch]
    refine congrArg _ (funext fun z => ?_)
    exact (mean_comm ..).trans ((mean_const _ _).symm.trans (congrArg _ (funext fun _ => rfl)))
  · have e : exp ((κ.m - 1) * iota) = Glaze.Game.Joined.Groups.band ^ (κ.m - 1) := by rw [← exp_iota, Nat.cast_pred (m_pos κ)]
    rw [e, middle]; exact near k (readAt U o k)

end SetCounts.Keys
