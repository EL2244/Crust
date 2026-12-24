import Pingo.Masks.Statement.Hidden
import Pingo.Masks.Proof.Ahead
/-! # Whole masks, lengths and the kept bit -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {T f : ℕ}

theorem value_without {M : Type} [AddCommMonoid M] (i : Fin T) (r : Sets T f → M) :
    value (without i r) = ∑ U with i ∉ U.1, r U := by
  rw [value, sum_filter]
  exact sum_congr rfl fun U _ => by simp only [without, ite_not]

theorem card_without (i : Fin T) : #{U : Sets T f | i ∉ U.1} = (T - 1).choose f := by
  have : ({U : Sets T f | i ∉ U.1} : Finset _).map (Embedding.subtype _) = powersetCard f (univ.erase i) := by
    ext U
    simp only [mem_map, mem_filter, mem_univ, true_and, Embedding.subtype_apply, Subtype.exists, exists_and_left,
      exists_prop, mem_powersetCard, subset_erase, subset_univ]
    exact ⟨fun ⟨_, h1, h2, h3⟩ => h3 ▸ ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨U, h1, h2, rfl⟩⟩
  rw [← card_map, this, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

theorem maskRange : MaskRange := by
  intro T f i k st o
  rw [mask, value_without, ← card_without i, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun U _ => Int.le_sub_one_of_lt (range' ..))

theorem value_kept {M : Type} [AddCommMonoid M] {i : Fin T} {U : Sets T f} (h : i ∉ U.1) (r : Sets T f → M) :
    value (without i r) = r U + value (without i (update r U 0)) := by
  have m : U ∈ ({U : Sets T f | i ∉ U.1} : Finset _) := mem_filter.2 ⟨mem_univ _, h⟩
  rw [value_without, value_without, sum_update_of_mem m, zero_add, sdiff_singleton_eq_erase, add_sum_erase _ _ m]

theorem kept : Kept := fun T f i r U U' h h' => ⟨value_kept h r, fun n => by
  rw [value_kept h, value_kept h', update_of_ne n.symm, add_assoc]⟩

theorem sent : Sent := by
  intro T f G X L P C i g name m o st D U U' hU hU' hg hn ho hi hi' r
  have e : (fun V => read (m + 43) (st (g V)) o) = r := by
    funext V
    simp only [r]
    split_ifs with h
    · rw [Layout.piece, (hn V h).1, (hn V h).2.1, (hn V h).2.2]
    · exact read_congr fun j _ => (if_neg fun ⟨x, hx, _⟩ => ho V h x hx).symm
  have k := kept T f i r U U' hi hi'
  have r1 : r U = P.piece st (name U hU) := dif_pos hU
  have r2 : r U' = P.piece st (name U' hU') := dif_pos hU'
  rw [mask, e]
  exact ⟨fun V V' h h' c => hg (by rw [← (hn V h).1, c, (hn V' h').1]),
    by rw [k.1, r1, Layout.answer, Option.elim, add_zero, add_assoc],
    fun n => by rw [k.2 n, r1, r2, Layout.answer, Option.elim, ← add_assoc]⟩

/-! ## Lengths -/

theorem tail {X : Type} (P : PMF X) (M : X → ℝ) {V A : ℝ} (V0 : 0 < V) (A0 : 0 ≤ A)
    (h : ∀ t, mean P (fun x => .ofReal (Real.exp (t * M x))) ≤ .ofReal (Real.exp (t ^ 2 * V / 2))) :
    mean P (fun x => ind (A ≤ M x)) ≤ .ofReal (Real.exp (-A ^ 2 / (2 * V))) := by
  calc _ ≤ mean P fun x => .ofReal (Real.exp (-(A / V * A))) * .ofReal (Real.exp (A / V * M x)) := by
        refine mean_mono P fun x _ => ?_
        by_cases c : A ≤ M x
        · rw [ind_pos c, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal, Real.one_le_exp_iff]
          nlinarith [div_nonneg A0 V0.le]
        · rw [ind_neg c]; exact zero_le
    _ ≤ .ofReal (Real.exp (-(A / V * A))) * .ofReal (Real.exp ((A / V) ^ 2 * V / 2)) := by rw [mean_mul]; gcongr; exact h _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; field_simp; ring

variable {G : Type} [Fintype G] {L k o : ℕ}

theorem sum_mgf (B : Finset G) (h : o + width k ≤ L) (t : ℝ) :
    mean (streams G L) (fun st => .ofReal (Real.exp (t * (∑ g ∈ B, read k (st g) o : ℤ)))) ≤
      .ofReal (Real.exp (t ^ 2 * (#B * (49 * 4 ^ k / 6)) / 2)) := by
  have := mean_streams_prod (L := L) fun g s => if g ∈ B then ENNReal.ofReal (Real.exp (t * read k s o)) else 1
  simp only [prod_ite_mem, univ_inter] at this
  simp only [Int.cast_sum, mul_sum, Subgaussian.ofReal_exp_sum, this]
  calc _ ≤ ∏ g, if g ∈ B then ENNReal.ofReal (Real.exp (t ^ 2 * (49 * 4 ^ k / 6) / 2)) else 1 := by
        refine prod_le_prod' fun g _ => ?_
        split_ifs
        · exact (mean_fair_read h fun v => .ofReal (Real.exp (t * v))).trans_le (piece_mgf k t)
        · exact (mean_const ..).le
    _ = _ := by
        rw [prod_ite_mem, univ_inter, ← Subgaussian.ofReal_exp_sum, sum_const, nsmul_eq_mul]
        congr 2; ring

theorem overflow_at (i : Fin T) (g : Sets T f ↪ G) (e : ℕ) {A : ℤ} (h : o + width k ≤ L) (hA : A ≤ 2 ^ (k + e)) :
    mean (streams G L) (fun st => ind (∃ D, |D| ≤ A ∧ ¬ Relation.Fits (k + e + 1) (D + mask i k (fun U => st (g U)) o))) ≤
      .ofReal (2 * Real.exp (-3 * (2 ^ e - A / 2 ^ k) ^ 2 / (49 * (T - 1).choose f))) := by
  rcases ((T - 1).choose f).eq_zero_or_pos with z | z
  · exact (mean_ind_le_one ..).trans (by simp [z])
  have n0 : (0 : ℝ) < (T - 1).choose f := by exact_mod_cast z
  let B := ({U : Sets T f | i ∉ U.1} : Finset _).map g
  have eM (st : G → Stream) : mask i k (fun U => st (g U)) o = ∑ γ ∈ B, read k (st γ) o := by
    rw [mask, value_without, sum_map]
  have eB : #B = (T - 1).choose f := by rw [card_map, card_without]
  have W0 : (0 : ℝ) < 2 ^ k := by positivity
  have A0 : (0 : ℝ) ≤ 2 ^ (k + e) - A := by rw [sub_nonneg]; exact_mod_cast hA
  have V0 : (0 : ℝ) < #B * (49 * 4 ^ k / 6) := by rw [eB]; positivity
  have t1 := tail (streams G L) _ V0 A0 (sum_mgf B h)
  have t2 := tail (streams G L) (fun st => -(∑ g ∈ B, read k (st g) o : ℤ)) V0 A0 fun t => by
    simpa only [neg_mul, mul_neg, neg_sq] using sum_mgf B h (-t)
  have eA : -(2 ^ (k + e) - A) ^ 2 / (2 * (#B * (49 * 4 ^ k / 6))) =
      -3 * (2 ^ e - A / 2 ^ k) ^ 2 / (49 * (T - 1).choose f : ℝ) := by
    rw [eB, pow_add, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; field_simp; ring
  rw [eA] at t1 t2
  rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine le_trans (mean_ind_mono _ fun st _ ⟨D, hD, c⟩ => ?_) ((mean_ind_or_le ..).trans (add_le_add t1 t2))
  have d : |(D : ℝ)| ≤ A := by exact_mod_cast hD
  rw [eM, Relation.Fits, Nat.add_sub_cancel, not_and_or, not_le, not_lt] at c
  generalize ∑ γ ∈ B, read k (st γ) o = M at *
  rcases c with c | c
  · have : (D + M : ℝ) < -2 ^ (k + e) := by exact_mod_cast c
    exact .inr (by linarith [neg_abs_le (D : ℝ)])
  · have : 2 ^ (k + e) ≤ (D + M : ℝ) := by exact_mod_cast c
    exact .inl (by linarith [le_abs_self (D : ℝ)])

theorem overflow : Overflow := fun _ _ i _ _ _ e _ h hD => mean_ind .. ▸ overflow_at i (Embedding.refl _) e h hD

theorem rows_room : ∀ r ∈ Coin.rows, 44 ≤ r.extra ∧ 0 < (r.T - 1).choose r.f ∧ (r.T - 1).choose r.f / 2 ≤ 2 ^ 13 ∧
    41.79 * (49 * (r.T - 1).choose r.f : ℚ) ≤ 3 * (2 ^ (r.extra - 44) - 1 / 2 ^ 30) ^ 2 := by decide +kernel

theorem exp_room : 622 * Real.exp (-41.79) ≤ 1 / 2 ^ 51 := by
  have h1 : (622 : ℝ) ≤ Real.exp 6.4394 := le_trans (by norm_num [sum_range_succ, Nat.factorial])
    (Real.sum_le_exp_of_nonneg (by norm_num) 16)
  have h2 : (2 : ℝ) ^ 51 ≤ Real.exp 35.3506 := by
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith [Real.log_two_lt_d9])
  rw [Real.exp_neg, show (41.79 : ℝ) = 6.4394 + 35.3506 by norm_num, Real.exp_add, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  gcongr

theorem overflowProof : OverflowProof := by
  intro r hr
  obtain ⟨r1, r2, r0, r3⟩ := rows_room r hr
  refine ⟨r0, fun i ι A _ _ L name m o hι h => ?_⟩
  have r4 : 41.79 * (49 * (r.T - 1).choose r.f : ℝ) ≤ 3 * (2 ^ (r.extra - 44) - 1 / 2 ^ 30) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 r3
    push_cast at this
    norm_num at this ⊢
    exact this
  have n0 : (0 : ℝ) < (r.T - 1).choose r.f := by exact_mod_cast r2
  rw [← mean_ind]
  calc _ ≤ ∑ j : ι, mean (streams (A × Sets r.T r.f) L) fun st => ind (∃ D, |D| ≤ 2 ^ (m j + 13) ∧
          ¬ Relation.Fits (m j + r.extra) (D + mask i (m j + 43) (fun U => st (name j, U)) (o j))) := by
        simpa only [mem_univ, true_and] using mean_ind_exists_le univ (streams (A × Sets r.T r.f) L) fun j st =>
          ∃ D, |D| ≤ 2 ^ (m j + 13) ∧
            ¬ Relation.Fits (m j + r.extra) (D + mask i (m j + 43) (fun U => st (name j, U)) (o j))
    _ ≤ ∑ _j : ι, .ofReal (2 * Real.exp (-41.79)) := by
        refine sum_le_sum fun j _ => ?_
        rw [show m j + r.extra = m j + 43 + (r.extra - 44) + 1 by omega]
        refine (overflow_at i ⟨(name j, ·), Prod.mk_right_injective _⟩ _ (h j)
          (pow_le_pow_right₀ one_le_two (by omega))).trans ?_
        rw [show (((2 : ℤ) ^ (m j + 13) : ℤ) : ℝ) / 2 ^ (m j + 43) = 1 / 2 ^ 30 by
          push_cast; rw [pow_add, pow_add]; field_simp]
        gcongr
        rw [div_le_iff₀ (by positivity)]; linarith
    _ ≤ _ := by
        have c : (Fintype.card ι : ℝ) ≤ 311 := by exact_mod_cast hι
        rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          show (2⁻¹ : ℝ≥0∞) ^ 51 = .ofReal (1 / 2 ^ 51) by
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le]; simp [ENNReal.inv_pow]]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_room, Real.exp_pos (-41.79)])

/-! ## The kept bit -/

theorem bitSum_kept {i : Fin T} {U : Sets T f} (h : i ∉ U.1) (b : Sets T f → Bool) :
    Coin.bitSum i b = (b U).toNat + Coin.bitSum i (update b U false) := by
  rw [Coin.bitSum, value_kept h, Coin.bitSum]
  congr 3
  funext U'
  by_cases e : U' = U
  · subst e; simp
  · simp [e]

theorem half : Half := by
  intro T f i U b h
  simp only [Coin.maskBit, bitSum_kept h b]
  cases b U <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> split_ifs <;> omega

theorem parity_kept {i : Fin T} {U : Sets T f} (h : i ∉ U.1) (b : Sets T f → Bool) :
    decide (Coin.maskBit i b = 1) = xor (b U) (decide (Coin.maskBit i (update b U false) = 1)) := by
  have := bitSum_kept h b
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases e : b U <;> rw [e] at this <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.true_xor, Bool.false_xor, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff] at this ⊢ <;> unfold Coin.maskBit <;> omega

theorem parity : Parity := by
  intro T f ι _ owner kept h
  refine ext_mean fun g => ?_
  let par (l : ι) (b : Sets T f → Bool) := decide (Coin.maskBit (owner l) b = 1)
  let e : Equiv.Perm ((ι → Sets T f → Bool) × (ι → Bool)) := Involutive.toPerm
    (fun p => (fun l => update (p.1 l) (kept l) (xor (p.2 l) (par l (update (p.1 l) (kept l) false))), fun l => par l (p.1 l)))
    fun p => by
      refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
      · simp only [update_idem, par, parity_kept (h l) (p.1 l), Bool.xor_assoc, Bool.xor_self, Bool.xor_false, update_eq_self]
      · simp only [par]
        rw [parity_kept (h l), update_self, update_idem, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have := mean_unif_equiv e fun p => g (fun l => update (p.1 l) (kept l) false, p.2)
  simp only [mean_unif_prod] at this
  simp only [mean_map', mean_bind', mean_pure', ← this]
  refine congrArg _ (funext fun b => (mean_const ..).symm.trans (congrArg _ (funext fun x => ?_)))
  exact congrArg g (Prod.ext (funext fun l => (update_idem ..).symm) rfl)

end Pingo.Masks.Proof
