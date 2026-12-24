import Ml87.Pingo.Statement.Steer
import Ml87.Glaze.JointTest.Proof.Steering
import Ml87.Glaze.Common.Tools.Encoding
/-! # Cells of `b` bits, and the candidates of steering -/
noncomputable section
namespace Ml87.Pingo.Proof
open Common Common.KeyOnly Function Classical Finset
open _root_.JointTest (inside images offsetVec)
open _root_.JointTest.Proof (inside_eq good_nonempty mem_good nat_div_le union_le)
open scoped ENNReal

theorem card_cell {B m : ℕ} [NeZero B] (h : m * B = 8380416) (c : ZMod B) :
    #{a : Fq | a ≠ -1 ∧ ((a.val / m : ℕ) : ZMod B) = c} = m := by
  have m1 : (-1 : Fq).val = 8380416 := ZMod.val_neg_one 8380416
  have hc : c.val < B := ZMod.val_lt c
  have p : 0 < m := Nat.pos_of_ne_zero fun z => by rw [z] at h; omega
  have lt {t : ℕ} (ht : t < m) : m * c.val + t < 8380416 := by
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hc)
    rw [Nat.mul_succ] at this; omega
  refine (card_nbij' (t := range m) (fun a => a.val % m) (fun t => ((m * c.val + t : ℕ) : Fq)) ?_ ?_ ?_ ?_).trans (card_range _)
  · exact fun a _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ p))
  · intro t ht
    have ht : t < m := mem_range.1 (mem_coe.1 ht)
    have := lt ht
    have v : ((m * c.val + t : ℕ) : Fq).val = m * c.val + t := ZMod.val_cast_of_lt (by unfold q; omega)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun e => ?_, ?_⟩)
    · rw [show ((m * c.val + t : ℕ) : Fq) = -1 from e, m1] at v; omega
    · rw [v, Nat.mul_add_div p, Nat.div_eq_of_lt ht, add_zero, ZMod.natCast_zmod_val]
  · intro a ha
    obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ha)
    have l : a.val < 8380417 := ZMod.val_lt a
    have n : a.val ≠ 8380416 := fun e => h1 (ZMod.val_injective _ (e.trans m1.symm))
    have v : c.val = a.val / m := by rw [← h2]; exact ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by omega))
    show ((m * c.val + a.val % m : ℕ) : Fq) = a
    rw [v, Nat.div_add_mod, ZMod.natCast_zmod_val]
  · intro t ht
    have ht : t < m := mem_range.1 (mem_coe.1 ht)
    have := lt ht
    show ((m * c.val + t : ℕ) : Fq).val % m = t
    rw [ZMod.val_cast_of_lt (by unfold q; omega), Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
theorem cells_uniform {B m : ℕ} [NeZero B] (h : m * B = 8380416) (n : ℕ) (G : Finset (Fin n → Fq))
    (hG : ∀ w, w ∈ G ↔ ∀ i, w i ≠ -1) (some : G.Nonempty) :
    (PMF.uniformOfFinset G some).map (fun w i => (((w i).val / m : ℕ) : ZMod B)) = Common.unif (Fin n → ZMod B) := by
  have k : ∀ x, (PMF.uniformOfFinset G some).map (fun w i => (((w i).val / m : ℕ) : ZMod B)) x =
      ((m ^ n : ℕ) : ℝ≥0∞) * (#G : ℝ≥0∞)⁻¹ := fun x => by
    have c : #{w ∈ G | x = fun i => (((w i).val / m : ℕ) : ZMod B)} = m ^ n := by
      refine Eq.trans (congrArg card (Finset.ext fun w => ?_)) ((Fintype.card_piFinset fun i =>
        ({a : Fq | a ≠ -1 ∧ ((a.val / m : ℕ) : ZMod B) = x i} : Finset Fq)).trans
        ((prod_congr rfl fun i _ => card_cell h (x i)).trans (Fin.prod_const _ _)))
      simp only [mem_filter, hG, Fintype.mem_piFinset, mem_univ, true_and, funext_iff, forall_and, eq_comm (a := x _)]
    rw [PMF.map_apply, tsum_eq_sum (s := G) fun w hw => by simp [PMF.uniformOfFinset_apply, hw], ← c, ← nsmul_eq_mul,
      ← sum_const, sum_filter]
    exact sum_congr rfl fun w hw => by rw [PMF.uniformOfFinset_apply, if_pos hw]; split_ifs <;> rfl
  ext x
  have one := ((PMF.uniformOfFinset G some).map fun w i => (((w i).val / m : ℕ) : ZMod B)).tsum_coe
  rw [tsum_fintype, sum_congr rfl fun x _ => k x, sum_const, card_univ, nsmul_eq_mul] at one
  rw [k, unif_apply, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans one)]
theorem width_mul {b : ℕ} (hb : b ≤ 13) : width b * 2 ^ b = 8380416 :=
  Nat.div_mul_cancel ((pow_dvd_pow 2 hb).trans (by norm_num [q]))
theorem cellsUniform : CellsUniform := fun b hb => ⟨width_mul hb, card_cell (width_mul hb), by
  rw [inside_eq 0 (good_nonempty 0)]
  exact cells_uniform (width_mul hb) (8 * 256) (images 0).good (mem_good 0) _⟩

theorem cellsMeet : CellsMeet := by
  intro b b4 b13 a h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le b4
  have hw := width_mul b13
  rw [show 2 ^ (4 + e) / 16 = 2 ^ e by rw [pow_add]; exact Nat.mul_div_cancel_left _ (by norm_num)]
  have top : 2 ^ (4 + e) = 16 * 2 ^ e := pow_add 2 4 e
  generalize width (4 + e) = w at hw ⊢
  have w0 : 0 < w := Nat.pos_of_ne_zero fun z => by rw [z] at hw; omega
  have wm : w * 2 ^ e = 523776 := by rw [top, mul_left_comm] at hw; omega
  set β : Fq := a - 523776 * (h.val : Fq) + 261888 with hβ
  have lb : β.val < 8380417 := ZMod.val_lt β
  have key (x : ZMod (2 ^ (4 + e))) (hx : useHint false ((w * x.val : ℕ) + a) = h) : (w * x.val + β.val) % 8380417 ≤ 523776 := by
    obtain ⟨r, r0, r1, hr⟩ := high_low (((w * x.val : ℕ) : Fq) + a)
    rw [hx] at hr
    have v : ((((w * x.val + β.val : ℕ) : Fq).val : ℕ) : ℤ) = r + 261888 :=
      val_of_int (by rw [Nat.cast_add, ZMod.natCast_zmod_val, hβ]; push_cast at hr ⊢; linear_combination hr) (by omega) (by omega)
    rw [ZMod.val_natCast] at v
    simp only [q] at v
    omega
  have room (x : ZMod (2 ^ (4 + e))) : w * x.val + w ≤ 8380416 := by
    rw [← hw, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (ZMod.val_lt x)
  have apart {x y : ZMod (2 ^ (4 + e))} (l : x.val < y.val) : w * x.val + w ≤ w * y.val := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ l
  refine (card_le_card_of_injOn (t := range (2 ^ e + 1)) (fun x => (w * x.val + β.val) % 8380417 / w) (fun x hx => ?_)
    fun x hx y hy c => ?_).trans (card_range _).le
  · have := key x (mem_filter.1 (mem_coe.1 hx)).2
    exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (wm ▸ this))))
  · have d1 := Nat.div_add_mod ((w * x.val + β.val) % 8380417) w
    have d2 := Nat.div_add_mod ((w * y.val + β.val) % 8380417) w
    have m1 := Nat.mod_lt ((w * x.val + β.val) % 8380417) w0
    have m2 := Nat.mod_lt ((w * y.val + β.val) % 8380417) w0
    have r1 := room x; have r2 := room y
    simp only at c
    rw [c] at d1
    refine ZMod.val_injective _ (le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)) <;> have := apart l <;>
      generalize w * x.val = X at * <;> generalize w * y.val = Y at * <;>
      generalize w * ((Y + β.val) % 8380417 / w) = Z at * <;> omega

/-- Off a set of places, independent events of chance at most `ε` all hold with chance at most `ε` to the number of the other places. -/
theorem all_off {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (E : Fin n → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ i, mean (unif α) (fun a => ind (E i a)) ≤ ε) (S : Finset (Fin n)) :
    mean (unif (Fin n → α)) (fun x => ind (∀ i ∉ S, E i (x i))) ≤ ε ^ (n - #S) := by
  have s (x : Fin n → α) : ind (∀ i ∉ S, E i (x i)) = ∏ i, if i ∈ S then 1 else ind (E i (x i)) := by
    by_cases c : ∀ i ∉ S, E i (x i)
    · rw [ind_pos c, prod_eq_one fun i _ => ?_]
      split_ifs with hi
      exacts [rfl, ind_pos (c i hi)]
    · rw [ind_neg c]
      push Not at c
      obtain ⟨i, hi, hE⟩ := c
      exact (prod_eq_zero (mem_univ i) (by rw [if_neg hi, ind_neg hE])).symm
  simp only [s]
  rw [unif_pi, Gauss.mean_each_prod (fun _ => unif α) fun i a => if i ∈ S then 1 else ind (E i a)]
  calc _ ≤ ∏ i, if i ∈ S then 1 else ε := prod_le_prod' fun i _ => by
        split_ifs
        exacts [(mean_const _ _).le, h i]
    _ = ε ^ (n - #S) := by
        rw [prod_ite, prod_const_one, one_mul, prod_const, show ({i | i ∉ S} : Finset (Fin n)) = Sᶜ from
          Finset.ext fun i => by simp only [mem_filter, mem_univ, true_and, mem_compl], card_compl, Fintype.card_fin]
theorem rare_figure {b : ℕ} (b9 : 9 ≤ b) (b11 : b ≤ 11) :
    ((512 * 8 * Nat.choose (8 * 256) 6 : ℕ) : ℝ≥0∞) * (((2 ^ b / 16 + 1 : ℕ) : ℝ≥0∞) / (2 ^ b : ℕ)) ^ 2042 ≤ 1 / 2 ^ 8000 := by
  have h := nat_div_le (a := 512 * 8 * Nat.choose (8 * 256) 6 * (2 ^ b / 16 + 1) ^ 2042) (b := (2 ^ b) ^ 2042) (c := 2 ^ 8000)
    (pow_ne_zero _ (by positivity)) (pow_ne_zero _ (by decide)) (by
      rw [Nat.choose_eq_descFactorial_div_factorial]; interval_cases b <;> decide +kernel)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow (2 ^ b), Nat.cast_pow 2 8000, mul_div_assoc] at h
  rw [div_eq_mul_inv _ ((2 ^ b : ℕ) : ℝ≥0∞), mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  exact h
theorem card_sets (n k : ℕ) : Nat.card (powersetCard k (univ : Finset (Fin n))) = n.choose k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
/-- A given `w₁` is rarely among the candidates of a uniform sum. -/
theorem high_rare' {b : ℕ} (b9 : 9 ≤ b) (b11 : b ≤ 11) (R : Rules b) (p : Public) (w : High) :
    mean (unif (Pad b)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 8000 := by
  let E (o : ZMod 512 × Fin 8) (i : Fin (8 * 256)) (a : ZMod (2 ^ b)) : Prop :=
    useHint false ((width b * a.val : ℕ) + (((R.signers * (width b / 2) : ℕ) : Fq) + p.1.2.app (modq (offsetVec o)) i)) = w i
  refine (mean_ind_mono _ (E' := fun x => ∃ u : (ZMod 512 × Fin 8) × powersetCard 6 (univ : Finset (Fin (8 * 256))),
    ∀ i ∉ u.2.1, E u.1 i (x i)) ?_).trans ?_
  · rintro x - ⟨j, rfl⟩
    refine ⟨(R.offset p x, ⟨univ.map (R.near p x), mem_powersetCard.2 ⟨subset_univ _, by simp⟩⟩), fun i hi => ?_⟩
    have m : R.move p x j i = 0 := by rw [Rules.move, if_neg fun ⟨n, e, _⟩ => hi (mem_map.2 ⟨n, mem_univ _, e⟩)]
    show _ = highBits (R.point p x) i + (R.move p x j i : ZMod 16)
    rw [m, Int.cast_zero, add_zero, highBits_form]
    exact congrArg (useHint false) ((add_assoc ..).symm.trans (congrArg (· + _) (Nat.cast_add ..).symm))
  · have one (o i) : mean (unif (ZMod (2 ^ b))) (fun a => ind (E o i a)) ≤ ((2 ^ b / 16 + 1 : ℕ) : ℝ≥0∞) / (2 ^ b : ℕ) := by
      have := mean_unif_set {a | E o i a} (2 ^ b / 16 + 1) (by
        rw [show {a | E o i a} = ((univ.filter (E o i) : Finset _) : Set _) by simp, Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast cellsMeet b (by omega) (by omega) _ _)
      rwa [ZMod.card] at this
    have h := union_le (unif (Pad b)) (fun (u : (ZMod 512 × Fin 8) × powersetCard 6 (univ : Finset (Fin (8 * 256)))) x =>
      ∀ i ∉ u.2.1, E u.1 i (x i)) (ε := (((2 ^ b / 16 + 1 : ℕ) : ℝ≥0∞) / (2 ^ b : ℕ)) ^ 2042) fun u =>
        (all_off (E u.1) (one u.1) u.2.1).trans_eq (by rw [(mem_powersetCard.1 u.2.2).2])
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fin, card_sets] at h
    exact h.trans (rare_figure b9 b11)
theorem rare : Rare := by
  intro b b9 b11 R k mu s
  rw [← mean_ind]
  by_cases c : ∃ w, s = mu ++ w1Encode w
  · obtain ⟨w, rfl⟩ := c
    exact (mean_ind_mono _ fun x _ ⟨j, e⟩ => ⟨j, w1Encode_injective (List.append_cancel_left e).symm⟩).trans (high_rare' b9 b11 R k w)
  · exact ((mean_ind_eq_zero _ _).2 fun x _ ⟨j, e⟩ => c ⟨_, e⟩).trans_le zero_le
end Ml87.Pingo.Proof
