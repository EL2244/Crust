import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Groups.Proof.Key.One
import Ml87.Glaze.Groups.Proof.Key.Splits
/-! # A deal, coefficient by coefficient, apart from the values that read no inner copy -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian JointTest Real Classical Function Polynomial
open Finset hiding image pi
open scoped ENNReal
variable {ρ : Row} {ι β : Type} [Fintype ι]

/-! ## Places -/
abbrev Place := Fin (7 * 256) ⊕ Fin (8 * 256)
def cf (x : Pair) : Place → ℤ := Sum.elim x.1 x.2
def ofPlaces (f : Place → ℤ) : Pair := (fun k => f (.inl k), fun k => f (.inr k))
def turn (g : Place → ι → ℤ) : ι → Pair := fun x => ofPlaces (g · x)
theorem pair_ext {a b : Pair} (h : ∀ k, cf a k = cf b k) : a = b := Prod.ext (funext fun k => h (.inl k)) (funext fun k => h (.inr k))
theorem cf_of (f : Place → ℤ) (k) : cf (ofPlaces f) k = f k := by cases k <;> rfl
omit [Fintype ι] in
theorem cf_turn (g : Place → ι → ℤ) (x k) : cf (turn g x) k = g k x := cf_of ..
theorem cf_add (a b : Pair) (k) : cf (a + b) k = cf a k + cf b k := by cases k <;> rfl
theorem cf_sub (a b : Pair) (k) : cf (a - b) k = cf a k - cf b k := by cases k <;> rfl
theorem cf_smul (n : ℕ) (a : Pair) (k) : cf (n • a) k = n * cf a k := by cases k <;> exact nsmul_eq_mul ..
theorem cf_sum (S : Finset β) (f : β → Pair) (k) : cf (∑ i ∈ S, f i) k = ∑ i ∈ S, cf (f i) k := by
  cases k <;> simp only [cf, Sum.elim_inl, Sum.elim_inr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
theorem cf_divided (x : Pair) (a b : ℤ) (k) : cf (divided x a b) k = (cf x k + a) / b := by cases k <;> rfl
theorem indep₂_eq (p : Place → PMF ℤ) : indep₂ (fun k => p (.inl k)) (fun k => p (.inr k)) = (pi p).map ofPlaces := PMF.ext fun x => by
  rw [indep₂_apply]
  exact .trans (by rw [pi_apply, Fintype.prod_sum_type]; rfl) (map_equiv_apply (pi p) (Equiv.sumArrowEquivProdArrow ..) x).symm
theorem indep_turn (p : Place → ι → PMF ℤ) : indep (fun x => indep₂ (fun k => p (.inl k) x) fun k => p (.inr k) x) = (pi fun k => pi (p k)).map turn := PMF.ext fun x => by
  let E : (Place → ι → ℤ) ≃ (ι → Pair) := ⟨turn, fun f k x => cf (f x) k, fun g => funext₂ fun k x => cf_turn g x k, fun f => funext fun x => rfl⟩
  refine .trans ?_ (map_equiv_apply _ E x).symm
  simp only [indep_apply, indep₂_apply, pi_apply, Fintype.prod_sum_type, prod_mul_distrib]
  exact congrArg₂ _ prod_comm prod_comm
theorem mean_again (p : ι → PMF β) (P : ι → Prop) [DecidablePred P] [Fintype {i // P i}] (F : (ι → β) → ℝ≥0∞) : mean (indep p) F =
    mean (indep fun i : {i // P i} => p i) fun y => mean (indep p) fun x => F fun i => if h : P i then y ⟨i, h⟩ else x i := by
  rw [mean_comm]
  conv_lhs => rw [indep_again p p P fun _ _ => rfl]
  simp only [mean_bind, mean_map]

/-! ## The parts of a deal -/
variable (U : PieceSet ρ)
abbrev Outside := {i : Party ρ // i ∉ U.1}
theorem own_apart {i : Party ρ} (h : i ∉ U.1) : Disjoint (Copy.own i).set U.1 := disjoint_singleton_left.2 h
def ownOf (i : Outside U) : Inner U := ⟨.own i, own_apart U i.2⟩
def wd (ρ : Row) : Place → ℚ := Sum.elim (fun _ => ρ.width.1) fun _ => ρ.width.2
def var (k : Place) (x : Inner U) : ℝ := ρ.steps #x.1.set (wd ρ k)
abbrev Cell := ((Inner U → ℤ) × (Outside U → ℤ)) × ℤ
variable {U}
/-- The known values, with the offsets and residues of `z` in place, and the hidden part of `z`. -/
def patch (z : Place → Cell U) (o : Deal ρ) : Deal ρ × Pair :=
  (⟨fun x => if h : Disjoint x.set U.1 then ofPlaces fun k => (z k).1.1 ⟨x, h⟩ else o.copy x,
    fun i => if h : i ∈ U.1 then o.noise i else ofPlaces fun k => (z k).1.2 ⟨i, h⟩ - (z k).1.1 (ownOf U ⟨i, h⟩), o.point⟩, ofPlaces fun k => (z k).2)
def made (n : Copy ρ → Pair) (ψ : Party ρ → Pair) (c : Fin (ρ.T - 1) → Response) : Deal ρ :=
  ⟨n, ψ, fun i => modp (Deal.mk n ψ 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • c e⟩
theorem mean_deal (F : Deal ρ → ℝ≥0∞) : mean (deal ρ) F =
    mean (indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)) fun n =>
      mean (indep fun _ : Party ρ => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)) fun ψ => mean (Common.unif _) fun c => F (made n ψ c) := by
  simp only [deal, mean_bind', mean_pure']; rfl
theorem card_out (c : ρ.Class) : Fintype.card (Outside U) = ρ.m := by
  rw [← card_outside ⟨c.sizes.1, c.sizes.2.1⟩ U, Fintype.card_subtype]; congr 1; ext; simp
/-- `1 - L` has no constant term and a degree under `T`. -/
theorem away_sum (c : ρ.Class) : ∃ l : Fin (ρ.T - 1) → ZMod 1048573, ∀ i, 1 - away U i = ∑ e, xAt i ^ (e.val + 1) * l e := by
  let p : (ZMod 1048573)[X] := 1 - ∏ u ∈ U.1, (C (xAt u) - X) * C (xAt u)⁻¹
  have deg : p.natDegree < ρ.T - 1 + 1 := Nat.lt_succ_of_le <| (natDegree_sub_le ..).trans <| max_le (by simp) <|
    (natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun u _ => by compute_degree).trans_eq (by rw [U.2, smul_eq_mul, mul_one]))
  have zero : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [p, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X, sub_zero]
    rw [prod_eq_one fun u _ => mul_inv_cancel₀ (xAt_ne c.sizes.2.2.1 u), sub_self]
  refine ⟨fun e => p.coeff (e + 1), fun i => ?_⟩
  have := eval_eq_sum_range' deg (xAt i)
  rw [sum_range_succ', zero, zero_mul, add_zero, sum_range] at this
  simp only [p, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X] at this
  exact this.trans (sum_congr rfl fun e _ => mul_comm ..)
/-- The points of the known polynomial read the parts of `U` and uniform coefficients alone. -/
theorem mean_points (c : ρ.Class) (n ψ) (G : (Party ρ → Response) → ℝ≥0∞) : mean (Common.unif _) (fun f => G (seen U (made n ψ f)).point) =
    mean (Common.unif (Fin (ρ.T - 1) → Response)) fun f => G fun i => modp (∑ u ∈ U.1, (Deal.mk n ψ 0).part u).1 + ∑ e, xAt i ^ (e.val + 1) • f e := by
  obtain ⟨l, hl⟩ := away_sum (U := U) c
  conv_rhs => rw [← mean_unif_equiv (Equiv.addRight fun e => l e • modp ((Deal.mk n ψ 0).hidden U).1)]
  refine congrArg _ (funext fun f => congrArg G (funext fun i => ?_))
  have split : (Deal.mk n ψ 0).secret = (Deal.mk n ψ 0).hidden U + ∑ u ∈ U.1, (Deal.mk n ψ 0).part u := by
    rw [Deal.secret, Deal.hidden, ← sum_filter_not_add_sum_filter univ (· ∈ U.1), filter_univ_mem]
  change modp (Deal.mk n ψ 0).secret.1 + _ - away U i • modp ((Deal.mk n ψ 0).hidden U).1 = _
  rw [split, show away U i = 1 - ∑ e, xAt i ^ (e.val + 1) * l e by rw [← hl, sub_sub_cancel]]
  generalize (Deal.mk n ψ 0).hidden U = s
  generalize ∑ u ∈ U.1, (Deal.mk n ψ 0).part u = a
  funext k
  simp only [Equiv.coe_addRight, modp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Prod.fst_add, Int.cast_add, mul_add, sum_add_distrib,
    sub_mul, sum_mul, mul_assoc]
  ring
/-- **A deal.** Offsets, residues and the hidden part are drawn place by place, and the other known values come from a deal of their own. -/
theorem mean_shown (c : ρ.Class) (F : Deal ρ × Pair → ℝ≥0∞) : mean (deal ρ) (fun d => F (seen U d, d.hidden U)) =
    mean (pi fun k => oneTrue ρ.m (ownOf U) (var U k)) fun z => mean (deal ρ) fun d => F (patch z (seen U d)) := by
  have inner : (indep fun x : Inner U => gauss₂ √(ρ.steps #x.1.set ρ.width.1) √(ρ.steps #x.1.set ρ.width.2)) = _ := indep_turn fun k x => gauss √(var U k x)
  have noise : (indep fun _ : Outside U => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)) = _ := indep_turn fun _ _ => gauss √(8192 * ρ.m ^ 2)
  simp only [oneTrue, residues, pi_bind, pi_map, mean_bind, mean_map]
  rw [mean_deal, mean_again _ fun x : Copy ρ => Disjoint x.set U.1, inner, mean_map]
  refine congrArg _ (funext fun g => ?_)
  refine (congrArg _ (funext fun n => mean_again _ (· ∉ U.1) _)).trans ?_
  rw [noise, mean_comm, mean_map]
  refine congrArg _ (funext fun h => ?_)
  rw [mean_deal]
  refine congrArg _ (funext fun n => congrArg _ (funext fun ψ => ?_))
  set n' : Copy ρ → Pair := fun x => if h : Disjoint x.set U.1 then turn g ⟨x, h⟩ else n x with hn
  set ψ' : Party ρ → Pair := fun i => if hi : i ∉ U.1 then turn h ⟨i, hi⟩ else ψ i with hψ
  set z : Place → Cell U := fun k => closing (g k) (fun i => g k (ownOf U i) + h k i - 32 * ρ.m * ((g k (ownOf U i) + h k i + 16 * ρ.m) / (32 * ρ.m)),
    ∑ i, (g k (ownOf U i) + h k i + 16 * ρ.m) / (32 * ρ.m)) with hz
  have part (f) (i : Outside U) (k) : cf ((made n' ψ' f).part i) k = (g k (ownOf U i) + h k i + 16 * ρ.m) / (32 * ρ.m) := by
    simp only [Deal.part, made, cf_divided, cf_add, hn, hψ, dif_pos (own_apart U i.2), dif_pos i.2, cf_turn]; rfl
  have hid (f k) : cf ((made n' ψ' f).hidden U) k = (z k).2 := by
    rw [Deal.hidden, cf_sum, sum_subtype (p := (· ∉ U.1)) _ (by simp)]; exact sum_congr rfl fun i _ => part f i k
  have e (f) : (seen U (made n' ψ' f), (made n' ψ' f).hidden U) = patch z ⟨n, ψ, (seen U (made n' ψ' f)).point⟩ := by
    refine Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => ?_) (funext fun i => ?_)) (pair_ext fun k => (hid f k).trans (cf_of (fun k => (z k).2) k).symm)
    · by_cases hx : Disjoint x.set U.1
      · refine (if_pos hx).trans (.trans (pair_ext fun k => ?_) (dif_pos hx).symm)
        rw [cf_sub, cf_smul, hid, cf_of]; simp only [made, hn, dif_pos hx, cf_turn]; rfl
      · exact (if_neg hx).trans ((dif_neg hx).trans (by rw [dif_neg hx]))
    · by_cases hi : i ∈ U.1
      · exact (if_pos hi).trans ((dif_neg (not_not.2 hi)).trans (by rw [dif_pos hi]))
      · refine (if_neg hi).trans (.trans (pair_ext fun k => ?_) (dif_neg hi).symm)
        rw [cf_sub, cf_add, cf_smul, cf_smul, hid, part f ⟨i, hi⟩, cf_of]; simp only [made, hψ, dif_pos hi, cf_turn, hz, closing]; push_cast; ring
  have e' (f) : patch z (seen U (made n ψ f)) = patch z ⟨n, ψ, (seen U (made n ψ f)).point⟩ :=
    Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => dite_congr rfl (fun _ => rfl) fun hx => if_neg hx) (funext fun i => dite_congr rfl (fun hi => if_pos hi) fun _ => rfl)) rfl
  have same : ∑ u ∈ U.1, (Deal.mk n' ψ' 0).part u = ∑ u ∈ U.1, (Deal.mk n ψ 0).part u := sum_congr rfl fun u hu => by
    simp only [Deal.part, hn, hψ, dif_neg (not_not.2 hu), dif_neg fun d : Disjoint (Copy.own u).set U.1 => disjoint_singleton_left.1 d hu]
  simp only [e, e']
  rw [mean_points c n' ψ' fun p => F (patch z ⟨n, ψ, p⟩), mean_points c n ψ fun p => F (patch z ⟨n, ψ, p⟩), same]
/-- **The reduction** makes its values in the same form. -/
theorem mean_opened (g : Place → Inner U → ℤ) (F : Deal ρ × Pair → ℝ≥0∞) : mean (opened U (turn g)) F =
    mean (pi fun k => (drawn ρ.m fun i => g k (ownOf U i)).map (closing (g k))) fun z => mean (deal ρ) fun d => F (patch z (seen U d)) := by
  have box : (indep fun _ : Outside U => indep₂ (fun _ => interval (-16 * ρ.m) (32 * ρ.m - 1)) fun _ => interval (-16 * ρ.m) (32 * ρ.m - 1)) = _ :=
    indep_turn fun _ _ => interval (-16 * ρ.m) (32 * ρ.m - 1)
  simp only [opened, drawn, pi_bind, pi_map, mean_bind, mean_map, mean_bind', mean_pure']
  rw [mean_again _ (· ∉ U.1), box, mean_map]
  refine congrArg _ (funext fun h => (congrArg _ (funext fun r => ?_)).trans (mean_const ..))
  have mid (k) : cf (∑ i with i ∉ U.1, ((if h : Disjoint (Copy.own i).set U.1 then turn g ⟨.own i, h⟩ else 0) - if hi : i ∉ U.1 then turn h ⟨i, hi⟩ else r i)) k =
      ∑ i, (g k (ownOf U i) - h k i) := by
    rw [cf_sum, sum_subtype (p := (· ∉ U.1)) _ (by simp)]
    exact sum_congr rfl fun i _ => by rw [cf_sub, dif_pos (own_apart U i.2), dif_pos i.2, cf_turn, cf_turn]; rfl
  rw [around, show ∀ (σ : ℝ) (u : RealPair), indep₂ (fun i => gauss σ (u.1 i)) (fun i => gauss (if i.val < 256 then σ else σ) (u.2 i)) =
    (pi fun k => gauss σ (Sum.elim u.1 u.2 k)).map ofPlaces from fun σ u => by simp only [ite_self]; exact indep₂_eq fun k => gauss σ (Sum.elim u.1 u.2 k), mean_map]
  refine congrArg₂ _ (congrArg _ (funext fun k => by rw [← mid k]; cases k <;> rfl)) (funext fun s => congrArg _ (funext fun d => congrArg F ?_))
  refine Prod.ext (congrArg₂ (Deal.mk · · _) (funext fun x => ?_) (funext fun i => ?_)) rfl
  · by_cases hx : Disjoint x.set U.1
    · refine (if_pos hx).trans (.trans (pair_ext fun k => ?_) (dif_pos hx).symm)
      rw [cf_sub, cf_smul, dif_pos hx, cf_turn, cf_of, cf_of]; rfl
    · rw [if_neg hx, dif_neg hx]
  · by_cases hi : i ∈ U.1
    · rw [if_pos hi, dif_pos hi]
    · refine (if_neg hi).trans (.trans (pair_ext fun k => ?_) (dif_neg hi).symm)
      dsimp only
      rw [cf_add, cf_sub, cf_smul, dif_pos hi, dif_pos (own_apart U hi), cf_turn, cf_turn, cf_of, cf_of]; simp only [closing, ownOf]; push_cast; ring

end Glaze.Game.Joined.Groups
