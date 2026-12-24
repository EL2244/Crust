import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Groups.Finished.Statement
/-! # Points, pads and the check -/
noncomputable section
namespace Glaze.Game.Finished
open Common Finset Classical
open Polynomial hiding funext
open scoped ENNReal
variable {N : ℕ}

/-- A map that commutes with shifts and reaches all values carries the uniform law to the uniform law. -/
theorem unif_affine {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (f : G →+ H) (onto : Function.Surjective f) (c : H) :
    (Common.unif G).map (fun x => f x + c) = Common.unif H := by
  have shift (y : H) (g : H → ℝ≥0∞) : mean (Common.unif G) (fun x => g (f x + c)) = mean (Common.unif G) fun x => g (y + (f x + c)) := by
    obtain ⟨z, rfl⟩ := onto y
    rw [← mean_unif_equiv (Equiv.addLeft z)]; simp only [Equiv.coe_addLeft, map_add, add_assoc]
  refine ext_mean fun g => ?_
  rw [mean_map, ← mean_const (Common.unif H) (mean (Common.unif G) _), mean_congr _ fun y _ => shift y g, mean_comm]
  exact (mean_congr _ fun x _ => mean_unif_equiv (Equiv.addRight (f x + c)) g).trans (mean_const ..)
theorem node_inj (h : N ≤ 25) : Function.Injective fun o : Option (Fin N) => o.elim 0 spot := by
  have k (a b : ℕ) (ha : a ≤ 25) (hb : b ≤ 25) (e : (a : Score) = b) : a = b := by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by unfold prime; omega), Nat.mod_eq_of_lt (by unfold prime; omega)] at e
  rintro (_ | i) (_ | j) e
  · rfl
  · exact absurd (k 0 (j + 1) (by omega) (by omega) (by simpa [spot] using e)) (by omega)
  · exact absurd (k (i + 1) 0 (by omega) (by omega) (by simpa [spot] using e)) (by omega)
  · exact congrArg some (Fin.ext (Nat.succ_injective (k (i + 1) (j + 1) (by omega) (by omega) (by simpa [spot] using e))))
/-- The polynomial behind `through`. -/
abbrev poly (A : Finset (Fin N)) (a : Score) (r : Fin N → Score) : Score[X] := Lagrange.interpolate (insertNone A) (·.elim 0 spot) (·.elim a r)
variable (h : N ≤ 25) {A U : Finset (Fin N)}
include h
theorem poly_zero (a r) : (poly A a r).eval 0 = a := Lagrange.eval_interpolate_at_node (i := none) _ (node_inj h).injOn none_mem_insertNone
theorem poly_at (a r) {l} (hl : l ∈ A) : (poly A a r).eval (spot l) = r l :=
  Lagrange.eval_interpolate_at_node (i := some l) _ (node_inj h).injOn (some_mem_insertNone.2 hl)
theorem poly_degree (a r) : (poly A a r).degree < (#A + 1 : ℕ) := card_insertNone A ▸ Lagrange.degree_interpolate_lt _ (node_inj h).injOn
theorem poly_eq {p : Score[X]} (hp : p.degree < (#A + 1 : ℕ)) {a r} (z : p.eval 0 = a) (v : ∀ l ∈ A, p.eval (spot l) = r l) : p = poly A a r :=
  Lagrange.eq_interpolate_of_eval_eq _ (node_inj h).injOn (by rwa [card_insertNone]) fun o ho => by
    cases o
    exacts [z, v _ (some_mem_insertNone.1 ho)]
theorem poly_split (a r) : poly A a r = C a * poly A 1 0 + poly A 0 r := by
  refine (poly_eq h ((degree_add_le ..).trans_lt (max_lt ?_ (poly_degree h ..))) (by simp only [eval_add, eval_mul, eval_C, poly_zero h, mul_one, add_zero])
    fun l hl => by simp only [eval_add, eval_mul, eval_C, poly_at h _ _ hl, Pi.zero_apply, mul_zero, zero_add]).symm
  rw [← smul_eq_C_mul]; exact (degree_smul_le ..).trans_lt (poly_degree h ..)
/-- The weighted values on a larger set give the value at 0. -/
theorem weighed {S : Finset (Fin N)} (big : #A < #S) (a r) : ∑ j ∈ S, weight S j * through A a r j = a := by
  have inj : Set.InjOn (spot (N := N)) S := fun i _ j _ c => Option.some_injective _ (node_inj h c)
  have := congrArg (eval 0) (Lagrange.eq_interpolate_of_eval_eq (s := S) (v := spot) (f := poly A a r) _ inj
    ((poly_degree h ..).trans_le (Nat.cast_le.2 big)) fun _ _ => rfl)
  rw [poly_zero h, Lagrange.interpolate_apply, eval_finsetSum] at this
  refine .trans (sum_congr rfl fun j hj => ?_) this.symm
  rw [eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod]
  refine congrArg₂ _ rfl (prod_congr rfl fun l _ => ?_)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, ← neg_sub (spot l), inv_neg, neg_mul_neg, div_eq_inv_mul]
omit h
theorem points : Points := by
  intro N h A U e
  have moved (a r) : poly A a r = poly U a fun u => if u ∈ U then through A a r u else 0 :=
    poly_eq h (e ▸ poly_degree h ..) (poly_zero h ..) fun l hl => by rw [if_pos hl]; rfl
  refine ⟨fun a => ?_, fun a r j => ?_, fun S big => ?_⟩
  · let f : (Fin N → Score) →+ (U → Score) := .mk' (fun r u => through A 0 r u) fun r r' => funext fun u => by
      have : (fun o : Option (Fin N) => o.elim (0 : Score) (r + r')) = (fun o => o.elim 0 r) + fun o => o.elim 0 r' := funext fun o => by cases o <;> simp
      simp only [through, this, map_add, eval_add, Pi.add_apply]
    refine .trans (congrArg (PMF.map · _) (funext fun r => funext fun u => ?_)) (unif_affine f (fun y => ?_) fun u => a * through A 1 0 u)
    · exact (congrArg (eval _) (poly_split h a r)).trans (by rw [eval_add, eval_mul, eval_C, add_comm]; rfl)
    · let p := poly U 0 fun u => if m : u ∈ U then y ⟨u, m⟩ else 0
      refine ⟨fun l => p.eval (spot l), funext fun u => ?_⟩
      have : p = poly A 0 fun l => p.eval (spot l) := poly_eq h (e ▸ poly_degree h ..) (poly_zero h ..) fun _ _ => rfl
      exact (congrArg (eval _) this.symm).trans ((poly_at h _ _ u.2).trans (dif_pos u.2))
  · exact (congrArg (eval _) ((moved a r).trans (poly_split h ..))).trans (by rw [eval_add, eval_mul, eval_C, mul_comm]; rfl)
  · exact (sum_subset sdiff_subset fun j hj n => by rw [show through U 1 0 j = 0 from poly_at h _ _ (by simpa [hj] using n), mul_zero]).trans (weighed h big ..)

theorem pads : Pads := by
  intro N H
  refine ⟨fun k => ?_, fun i hi => ?_⟩
  · simp only [pad, sum_sub_distrib, sum_filter]
    rw [sum_comm, sub_self]
  · let f : (Fin N → Fin N → Score) →+ (H.erase i → Score) := .mk' (fun k j => pad H k j) fun k k' => funext fun j => by
      simp only [pad, Pi.add_apply, sum_add_distrib]; ring
    refine .trans (congrArg (PMF.map · _) (funext fun k => (add_zero (f k)).symm)) (unif_affine f (fun y => ?_) 0)
    let v (j : Fin N) : Score := if m : j ∈ H.erase i then y ⟨j, m⟩ else 0
    refine ⟨fun a b => if b = i then v a else if a = i then -v b else 0, funext fun j => ?_⟩
    have ne := ne_of_mem_erase j.2
    show pad H (fun a b => if b = i then v a else if a = i then -v b else 0) j = y j
    simp only [pad, if_neg ne, sum_ite_eq', mem_filter, hi, true_and]
    rw [show v j = y j from dif_pos j.2]
    rcases lt_or_gt_of_ne ne with c | c <;> simp [c, c.not_gt]

theorem shares : Shares := by
  refine ⟨fun N h U S D big A hA a c e r k => ?_, fun N H i hi v => ?_⟩
  · have one := (points N h U U rfl).2.2 S big
    have zero := (pads N (S \ U)).1 k
    have split (j) : ∑ i ∈ D, through (A i) (a i) (r i) j = through U 1 0 j * ∑ i ∈ D, a i + ∑ i ∈ D, through U 0 (fun u => if u ∈ U then through (A i) (a i) (r i) u else 0) j := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i hi => (points N h (A i) U (hA i hi)).2.1 _ _ _
    calc _ = (∑ j ∈ S \ U, weight S j * through U 1 0 j) * ∑ i ∈ D, a i + ∑ j ∈ S \ U, pad (S \ U) k j +
        ∑ j ∈ S \ U, (weight S j * (∑ i ∈ D, through U 0 (fun u => if u ∈ U then through (A i) (a i) (r i) u else 0) j + c j) + e j) := by
          rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by rw [split]; ring
      _ = _ := by rw [one, zero, one_mul, add_zero]
  · calc _ = ((Common.unif (Fin N → Fin N → Score)).map (fun k (j : H.erase i) => pad H k j)).map (fun y => (AddMonoidHom.id _) y + fun j : H.erase i => v j) := by
          rw [PMF.map_comp]; congr 1; funext k j; simp [add_comm]
      _ = _ := by rw [(pads N H).2 i hi]; exact unif_affine _ Function.surjective_id _
theorem one_guess (s : Fin 4 → Score) (t : Fin 4 → Fin 4 → Score) (ne : s ≠ 0) : mean (Common.unif (Fin 4 → Score)) (fun Δ => ind (∀ j l, Δ l * s j = t j l)) ≤ 1 / prime ^ 4 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  refine (mean_ind_mono _ fun Δ _ c => (funext fun l => eq_div_of_mul_eq hj (c j l) : Δ = fun l => t j l / s j)).trans_eq ?_
  rw [mean_ind_eq, unif_apply]; simp [ZMod.card]
theorem check : Check := by
  refine ⟨fun Δ μ ℓ lam E m => by simp only [Fin.sum_univ_four]; ring, fun G n s t ne => ?_, fun row h => ⟨fun S U c => ?_, (by decide +kernel : ∀ row ∈ Joined.lines, (2 ^ 72 * row.m / row.K / prime ^ 4 : ℚ) ≤ 2⁻¹ ^ 102) row h⟩⟩
  · choose g hg using fun i => Function.ne_iff.1 (ne i)
    rw [← mean_ind]
    refine (mean_ind_mono _ fun Δ _ ⟨i, c⟩ => (⟨i, mem_univ i, c (g i)⟩ : ∃ i ∈ univ, ∀ j l, Δ (g i) l * s i (g i) j = t i (g i) j l)).trans ((mean_ind_exists_le ..).trans ?_)
    refine (sum_le_card_nsmul _ _ (1 / prime ^ 4 : ℝ≥0∞) fun i _ => le_trans (le_of_eq ?_) (one_guess (s i (g i)) (t i (g i)) (hg i))).trans_eq (by simp [div_eq_mul_inv])
    rw [← unif_affine (G := Fin G → Fin 4 → Score) (Pi.evalAddMonoidHom (fun _ => Fin 4 → Score) (g i)) (fun y => ⟨fun _ => y, rfl⟩) 0, mean_map]
    simp only [add_zero, Pi.evalAddMonoidHom_apply]
  · have := (card_le_card (sdiff_subset_sdiff (subset_univ S) (Subset.refl U))).trans_eq (card_univ_sdiff U)
    have := (by decide +kernel : ∀ row ∈ Joined.lines, 0 < row.T ∧ row.T ≤ row.N) row h
    rw [Fintype.card_fin] at *
    show _ ≤ row.N - row.T + 1; omega

end Glaze.Game.Finished
