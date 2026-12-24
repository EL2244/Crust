import Glaze.Game.Proof.Argument.Complete
import Glaze.Game.Proof.Argument.Points
import Glaze.Game.Proof.Argument.Lifts
import Common.Tools.OracleTable
import Glaze.Game.Proof.Pool.Top
/-! # The work, the solved values and the joined claims -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Common.KeyOnly Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

theorem whole_of {claim} (mono : ∀ Γ n U B (P P' : ℝ → Prop), (∀ x, P x → P' x) → claim Γ n U B P → claim Γ n U B P')
    (hA : Argues) (hJ : Joined claim) : Whole claim := by
  intro Γ C n Qr U j A fit tame sub cnt
  obtain ⟨a, c⟩ := hA Γ C n Qr A fit.row tame cnt
  refine mono _ _ _ _ _ _ (fun x hx => ?_) (hJ Γ C n.extracted Qr U j _ { fit with } sub c)
  have : advantage₂ C n Qr (extracting C n.Qa n.Qs Qr A) ≤ _ := hx
  linarith
theorem wholeToKeyOnly_of (hA : Argues) (h : PoolToKeyOnly) : WholeToKeyOnly := whole_of (fun _ _ _ _ _ _ m => m _) hA h
theorem wholeToLattices_of (hA : Argues) (h : PoolToLattices) : WholeToLattices := whole_of (fun _ _ _ _ _ _ m c e => m _ (c e)) hA h
theorem wholeToGrid_of (hA : Argues) (h : PoolToGrid) : WholeToGrid := whole_of (fun _ _ _ _ _ _ m c e => m _ (c e)) hA h
theorem wholeToContinuous_of (hA : Argues) (hR : Realizes) (h : ToContinuous) : WholeToContinuous :=
  whole_of (fun _ _ _ _ _ _ m c e => m _ (c e)) hA fun Γ C n Qr U j A fit sub cnt e => by
    obtain ⟨a, c⟩ := hR Γ C n Qr A fit.row (Hybrid.few_of fit.row sub) cnt
    have : advantage n C (realize C n.Qa n.Qs Qr A) ≤ _ := h Γ n.realized C U j _ { fit with } sub c e
    exact a.trans ((add_le_add_left this _).trans_eq (add_comm ..))
theorem wholeForgerCounts_of (hA : Argues) (h : PoolForgerCounts) : WholeForgerCounts := whole_of (fun _ _ _ _ _ _ _ c => c) hA h

theorem honestGaps : Honest.HonestGaps := fun _ t _ col γ j fair sol => honest_gaps t col γ j (fair.2.1 j).2 sol

/-! ## The work -/
theorem no_bits (t : Start Γ) (q v n) : mean (Ora₃.finish t q v n).law (fun w => ind (w.1 ≠ 0)) ≤ 4095 / 4096 := by
  have gen {α β : Type} [Fintype α] [Nonempty α] (P : Finset β) (some : (univ ×ˢ P : Finset (α × β)).Nonempty) (a : α) :
      mean (PMF.uniformOfFinset _ some) (fun w => ind (w.1 ≠ a)) ≤ (Fintype.card α - 1 : ℕ) / Fintype.card α := by
    have p0 : (#P : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 (nonempty_product.1 some).2).ne'
    refine (mean_ind_mono _ (E' := fun w => w ∈ ((univ.erase a ×ˢ P : Finset _) : Set _)) fun w hw h => ?_).trans
      ((mean_ind_mem_le _ (ε := (#(univ ×ˢ P : Finset (α × β)) : ℝ≥0∞)⁻¹) (fun a => ?_) _ _ (Set.encard_coe_eq_coe_finsetCard _).le).trans_eq ?_)
    · rw [PMF.mem_support_uniformOfFinset_iff] at hw
      exact mem_coe.2 (mem_product.2 ⟨mem_erase.2 ⟨h, mem_univ _⟩, (mem_product.1 hw).2⟩)
    · rw [PMF.uniformOfFinset_apply]; split_ifs <;> simp
    · rw [card_product, card_product, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_mul, Nat.cast_mul, ← div_eq_mul_inv,
        ENNReal.mul_div_mul_right _ _ p0 (ENNReal.natCast_ne_top _)]
  have some : (univ ×ˢ powersetCard 27 univ : Finset (Fin 4096 × Finset (Fin 8192))).Nonempty :=
    nonempty_product.2 ⟨univ_nonempty, powersetCard_nonempty.2 (by simp)⟩
  refine le_of_eq_of_le (congrArg (mean · _) (JointTest.Proof.given_unif _ _ (fun w => by simp [mem_powersetCard]) some))
    ((gen _ some 0).trans_eq ?_)
  simp

theorem work_fails (t : Start Γ) (q v) : ∀ k n (T : Table₃ Γ), (∀ m, n ≤ m → T (.finish t q v m) = none) →
    mean (lazy Ora₃.law (work t q v k n) T) (fun y => ind (y.2 = ∅)) ≤ (4095 / 4096) ^ k
  | 0, _, _, _ => by simpa using mean_ind_le_one _ _
  | k + 1, n, T, h => by
    have e : lazy Ora₃.law (work t q v (k + 1) n) T = (Ora₃.finish t q v n).law.bind fun w =>
        lazy Ora₃.law (if w.1 = 0 then pure (n, w.2) else work t q v k (n + 1)) (update T (.finish t q v n) (some w)) := by
      show lazy _ (Prog.ask _ _) T = _
      rw [lazy, h n le_rfl]; rfl
    rw [e, mean_bind, pow_succ]
    refine (mean_mono _ (g' := fun w => (4095 / 4096) ^ k * ind (w.1 ≠ 0)) fun w hw => ?_).trans ?_
    · by_cases c : w.1 = 0
      · have : w.2 ≠ ∅ := fun z => by have := finish_card hw; simp [z] at this
        rw [if_pos c]
        exact le_of_eq_of_le ((mean_pure ..).trans (ind_neg this)) zero_le
      · rw [if_neg c, ind_pos c, mul_one]
        refine work_fails t q v k (n + 1) _ fun m hm => ?_
        rw [update_of_ne (fun z => by injection z; omega)]
        exact h m (by omega)
    · rw [mean_mul]; exact mul_le_mul_right (no_bits t q v n) _

theorem tries_fail : ((4095 : ℝ) / 4096) ^ 2 ^ 20 ≤ 2⁻¹ ^ 369 := by
  calc ((4095 : ℝ) / 4096) ^ 2 ^ 20 ≤ Real.exp (-(1 / 4096)) ^ 2 ^ 20 :=
        pow_le_pow_left₀ (by norm_num) (le_of_eq_of_le (by norm_num) (Real.add_one_le_exp _)) _
    _ = Real.exp (-256) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (-(Real.log 2 * 369)) := Real.exp_le_exp.2 (by have := Real.log_two_lt_d9; linarith)
    _ = _ := by rw [Real.exp_neg, mul_comm, show (369 : ℝ) = (369 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, inv_pow]

theorem workEnds : WorkEnds := by
  intro Γ t q v n
  have h := work_fails t q v (2 ^ 20) n (fun _ => none) fun _ _ => rfl
  unfold Env.Pr
  rw [Env.law_map, Env.law_random, ← mean_ind_true, mean_map]
  refine le_trans (ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))) h) (le_of_eq_of_le ?_ tries_fail)
  rw [ENNReal.toReal_pow, ENNReal.toReal_div]; norm_num

/-! ## The solved values -/
/-- A retraction onto `S` that commutes with the shifts of a subgroup, and moves along it, sends the uniform distribution to the one on `S`. -/
theorem given_eq_map {G : Type} [Fintype G] [AddCommGroup G] (D : AddSubgroup G) (S : G → Prop) (r : G → G) (mem : ∀ v, S (r v))
    (along : ∀ v, r v - v ∈ D) (once : ∀ s s', S s → S s' → s - s' ∈ D → s = s') : given (Common.unif G) S = (Common.unif G).map r := by
  have some : (univ.filter S).Nonempty := ⟨r 0, mem_filter.2 ⟨mem_univ _, mem 0⟩⟩
  have fibre (s) (hs : S s) : #{v | r v = s} = #{d | d ∈ D} := by
    refine card_bij (fun v _ => s - v) (fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2 ▸ along v⟩)
      (fun _ _ _ _ e => sub_right_injective e) fun d hd => ⟨s - d, mem_filter.2 ⟨mem_univ _, once _ _ (mem _) hs ?_⟩, by simp⟩
    have := D.sub_mem (along (s - d)) (mem_filter.1 hd).2
    rwa [show r (s - d) - (s - d) - d = r (s - d) - s by abel] at this
  have total : Fintype.card G = #(univ.filter S) * #{d | d ∈ D} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := r) (t := univ.filter S) fun v _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem v⟩),
      sum_congr rfl fun s hs => fibre s (mem_filter.1 hs).2, sum_const, smul_eq_mul]
  have d0 : (#{d | d ∈ D} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, D.zero_mem⟩⟩).ne'
  rw [JointTest.Proof.given_unif S _ (fun w => by simp) some]
  ext s
  rw [← mean_ind_eq (PMF.map ..), mean_map, mean_ind, JointTest.Proof.unif_event _ {v | r v = s} (by simp), PMF.uniformOfFinset_apply]
  split_ifs with c
  · rw [fibre s (mem_filter.1 c).2, total, Nat.cast_mul, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm, ENNReal.mul_inv_cancel d0 (ENNReal.natCast_ne_top _), mul_one]
  · rw [filter_eq_empty_iff.2 fun v _ (e : r v = s) => c (mem_filter.2 ⟨mem_univ _, e ▸ mem v⟩)]; simp

/-- The first columns of the masking polynomials. -/
def First (g : ℕ) : Prop := ∃ j < 5, g = 146 + 11 * j ∨ g = 201 + 4 * j
theorem not_first {g : ℕ} (h : g < 146) : ¬ First g := fun ⟨j, _, e⟩ => by omega
/-- The shifts at these columns. -/
def onFirst : AddSubgroup (Fin 6 → Fin 221 → Score) where
  carrier := {d | ∀ i g, ¬ First g.val → d i g = 0}
  add_mem' a b i g h := by simp [a i g h, b i g h]
  zero_mem' _ _ _ := rfl
  neg_mem' a i g h := by simp [a i g h]
section Shift
variable {v d : Fin 6 → Fin 221 → Score} (hd : d ∈ onFirst) (i : Fin 6) (e : Score) (j : Fin 5)
theorem col_add (g) : Values.col (v + d, 0) i g = Values.col (v, 0) i g + Values.col (d, 0) i g := by
  unfold Values.col; split_ifs <;> simp
include hd
theorem col_other (g : Fin 224) (h : ¬ First g.val) : Values.col (d, 0) i g = 0 := by
  unfold Values.col; split_ifs; exacts [hd i _ h, rfl]
theorem low_shift (g : Fin 224) (h : g.val < 146) : Values.col (v + d, 0) i g = Values.col (v, 0) i g := by
  rw [col_add, col_other hd i g (not_first h), add_zero]
theorem row_shift (r : Fin 146) (h : 146 ≤ 224) : Values.col (v + d, 0) i (r.castLE h) = Values.col (v, 0) i (r.castLE h) :=
  low_shift hd i _ (lt_of_eq_of_lt (Fin.val_castLE h r) r.2)
theorem one_shift : maskOne e (Values.col (v + d, 0) i) j = maskOne e (Values.col (v, 0) i) j + d i ⟨146 + 11 * j, by omega⟩ := by
  simp only [maskOne, col_add, add_mul, sum_add_distrib]
  refine congrArg _ ?_
  rw [sum_eq_single 0 (fun c hc c0 => ?_) (by simp)]
  · have : (146 + 11 * j.val + 0) % 224 = 146 + 11 * j := by omega
    simp only [Values.col, Fin.val_ofNat, this, dif_pos (show 146 + 11 * j.val < 221 by omega)]; simp
  · rw [col_other hd, zero_mul]
    rintro ⟨j', hj, h⟩; have := mem_range.1 hc; have := j.2
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
theorem two_shift : maskTwo e (Values.col (v + d, 0) i) j = maskTwo e (Values.col (v, 0) i) j + d i ⟨201 + 4 * j, by omega⟩ := by
  simp only [maskTwo, col_add, add_mul, sum_add_distrib]
  refine congrArg _ ?_
  rw [sum_eq_single 0 (fun c hc c0 => ?_) (by simp)]
  · have : (201 + 4 * j.val + 0) % 224 = 201 + 4 * j := by omega
    simp only [Values.col, Fin.val_ofNat, this, dif_pos (show 201 + 4 * j.val < 221 by omega)]; simp
  · rw [col_other hd, zero_mul]
    rintro ⟨j', hj, h⟩; have := mem_range.1 hc; have := j.2
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega
end Shift

theorem vanish_ne {e : Score} (h : 2 ^ 20 ≤ e.val) : vanish.eval e ≠ 0 := by
  rw [vanish, eval_prod]
  refine prod_ne_zero_iff.2 fun t ht z => ?_
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at z
  have := mem_range.1 ht
  rw [z, ZMod.val_cast_of_lt (by simp only [prime]; omega)] at h; omega

theorem pick_first {a b : Fin 5 → Score} (j : Fin 5) :
    (∑ l : Fin 5, if 146 + 11 * j.val = 146 + 11 * l.val then a l else if 146 + 11 * j.val = 201 + 4 * l.val then b l else 0) = a j ∧
    (∑ l : Fin 5, if 201 + 4 * j.val = 146 + 11 * l.val then a l else if 201 + 4 * j.val = 201 + 4 * l.val then b l else 0) = b j := by
  constructor
  · rw [sum_eq_single j (fun l _ h => by rw [if_neg fun z => h (Fin.ext (by omega)), if_neg (by omega)]) (by simp), if_pos rfl]
  · rw [sum_eq_single j (fun l _ h => by rw [if_neg (by omega), if_neg fun z => h (Fin.ext (by omega))]) (by simp), if_neg (by omega), if_pos rfl]

theorem points_big {t : Start Γ} {q} {e} (h : e ∈ (Ora₃.points t q).law.support) (i) : 2 ^ 20 ≤ (e i).val := (Honest.points_range h).2 i
theorem solve_mem (t : Start Γ) (γ q) {e : Fin 6 → Score} (big : ∀ i, 2 ^ 20 ≤ (e i).val) :
    (∀ v, solve t γ q e v - v ∈ onFirst) ∧ ∀ v, Identities t γ q e (solve t γ q e v) := by
  have along (v) : solve t γ q e v - v ∈ onFirst := fun i g h => by
    simp only [Pi.sub_apply, solve, add_sub_cancel_left]
    exact sum_eq_zero fun j _ => by rw [if_neg fun z => h ⟨j, j.2, .inl z⟩, if_neg fun z => h ⟨j, j.2, .inr z⟩]
  refine ⟨along, fun v j i => ?_⟩
  · have hd := along v
    have d₁ := (rfl : (solve t γ q e v - v) i ⟨146 + 11 * j, by omega⟩ = solve t γ q e v i ⟨146 + 11 * j, by omega⟩ - v i _)
    have d₂ := (rfl : (solve t γ q e v - v) i ⟨201 + 4 * j, by omega⟩ = solve t γ q e v i ⟨201 + 4 * j, by omega⟩ - v i _)
    conv at d₁ => rhs; simp only [Pi.sub_apply, solve, add_sub_cancel_left]; rw [(pick_first j).1]
    conv at d₂ => rhs; simp only [Pi.sub_apply, solve, add_sub_cancel_left]; rw [(pick_first j).2]
    rw [← add_sub_cancel v (solve t γ q e v)]
    generalize solve t γ q e v - v = d at *
    simp only [row_shift hd, one_shift hd, two_shift hd, d₁, d₂]
    refine ⟨?_, by ring⟩
    rw [add_sub_cancel, sub_sub_cancel, mul_div_cancel₀ _ (vanish_ne (big i))]
theorem positionsNeeded : PositionsNeeded := fun _ t γ q _ h => ⟨_, (solve_mem t γ q (points_big h)).2 0⟩

theorem solved : Solved := by
  intro Γ t γ q e big
  refine given_eq_map onFirst _ _ (solve_mem t γ q big).2 (solve_mem t γ q big).1 fun s s' hs hs' hd => ?_
  · obtain ⟨d, rfl⟩ : ∃ d, s = s' + d := ⟨s - s', (add_sub_cancel ..).symm⟩
    rw [add_sub_cancel_left] at hd
    rw [add_eq_left]
    funext i g
    by_cases c : First g.val
    swap
    · exact hd i g c
    obtain ⟨j, hj, c⟩ := c
    have a := hs ⟨j, hj⟩ i; have a' := hs' ⟨j, hj⟩ i
    simp only [row_shift hd, one_shift hd, two_shift hd] at a a'
    obtain ⟨g, hg⟩ := g
    obtain rfl | rfl := c
    · have := mul_left_cancel₀ (vanish_ne (big i)) (a.1.trans a'.1.symm)
      exact add_eq_left.1 (sub_right_injective this)
    · exact add_eq_left.1 (add_right_cancel (a.2.symm.trans a'.2))

end Glaze.Game.Argument
