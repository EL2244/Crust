import LargeTables.Proof.Join.Blank.Plan
import LargeTables.Proof.Join.Blank.Draws
import Common.Laws

/-! # The ratios of key generation -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open scoped ENNReal

theorem key_ratio {p : Profile} {F : Frame p} (ok : F.Ok) : RatioLe ((1 + 1 / 2 ^ 39) ^ 2816) (keyLaw F false) (ideal Stock.key) := by
  let u : PMF ℤ := (unif (Fin 9)).map fun v => (-4 : ℤ) + v.val
  have box (n : ℕ) : boxInt n (-4) 8 = each _ fun _ => u := by
    refine ext_mean fun φ => ?_
    rw [boxInt, mean_map', unif_pi]
    change mean _ (fun a : Fin (n * 256) → Fin 9 => (φ : (Fin (n * 256) → ℤ) → ℝ≥0∞) fun i => -4 + (a i).val) = _
    suffices h : ∀ (m : ℕ) (φ : (Fin m → ℤ) → ℝ≥0∞), mean (each m fun _ => unif (Fin 9)) (fun a => φ fun i => -4 + (a i).val) = mean (each m fun _ => u) φ from h _ φ
    intro m φ
    induction m with
    | zero => simp only [each, mean_pure']; exact congrArg _ (Subsingleton.elim _ _)
    | succ m ih =>
      simp only [each, mean_bind', mean_pure', u, mean_map]
      refine congrArg _ (funext fun a => ?_)
      rw [← ih fun v => φ (Fin.cons (-4 + a.val) v)]
      exact congrArg _ (funext fun v => congrArg _ (funext fun i => by cases i using Fin.cases <;> rfl))
  have one : RatioLe (1 + 1 / 2 ^ 39) ((unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4) u := by
    have e : ((unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4) =
        ((unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map F.key.value).map fun v : ℕ => (v : ℤ) - 4 := by rw [PMF.map_comp]; rfl
    have e' : u = ((unif (Fin 9)).map Fin.val).map fun v : ℕ => (v : ℤ) - 4 := by
      rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun v => by simp; ring)
    rw [e, e']
    refine RatioLe.map (fun v => ?_) _
    obtain ⟨-, top, mass⟩ := ok.circuits.2.2.2.1
    by_cases hv : v ≤ 8
    · have nine : (unif (Fin 9)).map Fin.val v = 9⁻¹ := by
        rw [← mean_ind_eq, mean_map, show (fun a : Fin 9 => ind (a.val = v)) = fun a => ind (a = ⟨v, by omega⟩) from
          funext fun a => ind_congr ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩, mean_ind_eq, unif_apply]; simp
      rw [nine, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ v)]
      refine (ENNReal.ofReal_le_ofReal (mass v)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_pow zero_le_two]
      simp [div_eq_mul_inv]
    · rw [← mean_ind_eq, mean_map, (mean_ind_eq_zero _ fun b => F.key.value b = v).2 fun b _ h => hv (h ▸ top b)]; exact zero_le
  have := ratioLe_indep₂ (fun _ => one) fun _ => one
  rw [← pow_add] at this
  simp only [keyLaw, Bool.false_eq_true, if_false, ideal, Stock.key, box]
  exact RatioLe.bind_right _ fun _ _ => RatioLe.bind_left this _
/-- All factors together. -/
theorem rates_le {p : Profile} (F : Frame p) (C' : Finset p.Party) :
    (1 + 1 / 2 ^ 39) ^ 2816 * (rateSums * ∏ j, rate F C' j) ≤ ENNReal.ofReal (factor false) := by
  have count : ∑ j, #{e : Entry | Leads F C' (.inl (F.keyAt e).1) j} ≤ 2816 := by
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp)
    rw [← card_filter, card_le_one]
    intro a ha b hb
    exact WithTop.coe_injective ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  have one : (1 : ℝ≥0∞) ≤ 1 + 8 / 2 ^ 33 := le_self_add
  have r : ∏ j, rate F C' j ≤ (1 + 8 / 2 ^ 33) ^ 2816 := by
    simp only [rate]; rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ one count
  have cast (a n k : ℕ) : (1 + a / 2 ^ n : ℝ≥0∞) ^ k ≤ .ofReal (Real.exp (k * (a / 2 ^ n))) := by
    have : (1 + a / 2 ^ n : ℝ≥0∞) = .ofReal (1 + a / 2 ^ n) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [this, ← ENNReal.ofReal_pow (by positivity), Real.exp_nat_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _)
  have c₁ := cast 1 39 2816; have c₂ := cast 1 18 12; have c₃ := cast 8 33 2816
  simp only [Nat.cast_one, Nat.cast_ofNat] at c₁ c₂ c₃
  refine (mul_le_mul' c₁ (mul_le_mul' c₂ (r.trans c₃))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ((Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans ?_)
  have b : MoulinCores.bits 14 = 1 / 2 ^ 14 := by
    rw [MoulinCores.bits, Real.rpow_neg zero_le_two, one_div]; norm_num
  simp only [factor, Bool.false_eq_true, if_false, b]; norm_num
theorem one_le_rate {p : Profile} (F : Frame p) (C' : Finset p.Party) (j) : 1 ≤ rate F C' j := one_le_pow₀ le_self_add
theorem one_le_rateSums : 1 ≤ rateSums := one_le_pow₀ le_self_add
namespace Case
variable (c : Case)
theorem lift_range (e : Entry) : 0 ≤ coefficient c.key.2 e + 4 ∧ coefficient c.key.2 e + 4 ≤ 8 := by
  have : (coefficient c.key.2 e).natAbs ≤ 4 := by
    cases e with
    | inl i => exact (le_sup (f := fun i => (c.key.2.1 i).natAbs) (mem_univ i)).trans c.short.1
    | inr i => exact (le_sup (f := fun i => (c.key.2.2 i).natAbs) (mem_univ i)).trans c.short.2
  omega
theorem masks_split (j) : (masks : PMF c.F.setting.Priv) = (unif Narrow).bind fun μ => masks.map (setSums c.C' j fun k => (μ k).val) := by
  refine ext_mean fun φ => ?_
  simp only [masks, mean_bind, mean_map, mean_map', mean_unif_prod]
  rw [mean_comm (unif Narrow)]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_comm (unif Narrow), ← mean_mix (fun k => Leads c.F c.C' (.inr k) j)]
  refine congrArg _ (funext fun m => congrArg _ (funext fun n => congrArg _ ?_))
  ext k <;> simp only [setSums] <;> split_ifs <;> rfl
theorem widened_split (j) : widened c.C' j = (unif Wide).bind fun b => (c.wideR j).map (setSums c.C' j fun k => (b k).val) := by
  refine ext_mean fun φ => ?_
  simp only [widened, wideR, mean_bind, mean_bind', mean_map, mean_pure', mean_unif_prod]
  rw [mean_comm]
  rfl
theorem masks_coupled (j) : Coupled (fun x y => ∀ μ b, Masked c.C' c.key.2 j μ b (setSums c.C' j μ x) (setSums c.C' j b y)) (rate c.F c.C' j) 0 masks (c.wideR j) :=
  fun F F' _ hF => by
  let J (i : c.F.Keys × c.F.σ × c.F.bits.Lane) : Prop := Leads c.F c.C' (.inl i.1) j ∧ i ∈ Set.range c.F.keyAt
  have range (i : c.F.Keys × c.F.σ × c.F.bits.Lane) : 0 ≤ lifted c.key.2 i ∧ lifted c.key.2 i ≤ 8 := by
    unfold lifted; split_ifs with h
    exacts [c.lift_range _, by simp]
  let mk (v : c.F.Keys × c.F.σ × c.F.bits.Lane → ℕ) (m : Narrow) : c.F.setting.Priv := ((fun i => v i, fun k => (m k).val), (fun i => v i, fun k => (m k).val))
  have card : Fintype.card {i // J i} = #{e : Entry | Leads c.F c.C' (.inl (c.F.keyAt e).1) j} := by
    rw [Fintype.card_subtype]
    refine (card_bij (fun e _ => c.F.keyAt e) (fun e he => ?_) (fun a _ b _ h => c.F.keyAt.injective h) fun i hi => ?_).symm
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2, e, rfl⟩
    · obtain ⟨l, e, rfl⟩ := (mem_filter.1 hi).2; exact ⟨e, mem_filter.2 ⟨mem_univ _, l⟩, rfl⟩
  have shift := mean_shift J (n := 2 ^ 33) (d := 8) (fun i => (lifted c.key.2 i).toNat) (fun i => by have := range i; omega)
    fun v => mean (unif Narrow) fun m => F' (mk v m)
  simp only [masks, wideR, mean_bind', mean_map', mean_pure', mean_unif_prod, add_zero]
  refine le_trans (mean_mono _ fun r _ => mean_mono _ fun m _ => hF _ _ fun μ b => ⟨fun i => ?_, fun k => ?_⟩) (shift.trans (le_of_eq ?_))
  · have z : ¬ J i → (if Leads c.F c.C' (.inl i.1) j then lifted c.key.2 i else 0) = 0 := fun h => by
      split_ifs with l
      exacts [dif_neg fun e => h ⟨l, e⟩, rfl]
    by_cases h : J i
    · have : (((lifted c.key.2 i).toNat : ℕ) : ℤ) = lifted c.key.2 i := Int.toNat_of_nonneg (range i).1
      simp only [setSums, mk, if_pos h, if_pos h.1, Nat.cast_add]
      rw [← this, Int.cast_natCast, Int.cast_natCast, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    · simp only [setSums, mk, if_neg h, z h]; simp
  · simp only [setSums, mk]; split_ifs <;> simp
  · refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg₂ (fun (x : ℝ≥0∞) (n : ℕ) => x ^ n) ?_ (by convert card)
      rw [Nat.cast_add, ENNReal.add_div, ENNReal.div_self (by simp) (by simp)]; norm_num
    · refine congrArg _ (funext fun a => congrArg _ (funext fun r => congrArg _ (funext fun m => congrArg _ ?_)))
      ext i <;> simp only [mk, J] <;> split_ifs <;> rfl
theorem sums_coupled (w : Frame.Weights) :
    Coupled (fun (μ : Narrow) (b : Wide) => ∀ k, ((b k).val : ℤ) = (μ k).val + tie c.key.2 w k) rateSums 0 (unif Narrow) (unif Wide) := fun F F' _ hF => by
  have range (k) : 0 ≤ tie c.key.2 w k ∧ tie c.key.2 w k ≤ 2 ^ 38 := by
    have each (e : Entry) : 0 ≤ ((w k e).val : ℤ) * (coefficient c.key.2 e + 4) ∧ ((w k e).val : ℤ) * (coefficient c.key.2 e + 4) ≤ 8380417 * 8 := by
      have := c.lift_range e; have q : ((w k e).val : ℤ) ≤ 8380417 := by exact_mod_cast (ZMod.val_lt (w k e)).le
      exact ⟨mul_nonneg (Nat.cast_nonneg _) this.1, mul_le_mul q this.2 this.1 (by norm_num)⟩
    refine ⟨sum_nonneg fun e _ => (each e).1, (sum_le_card_nsmul _ _ _ fun e _ => (each e).2).trans ?_⟩
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; norm_num
  let e (μ : Narrow) : Wide := fun k => ⟨(μ k).val + (tie c.key.2 w k).toNat, by have := (μ k).2; have := range k; omega⟩
  have := mean_inj e (fun a b h => funext fun k => Fin.ext (by simpa [e] using congrFun h k)) F'
  refine (mean_mono _ fun μ _ => hF μ (e μ) fun k => ?_).trans (this.trans (le_of_eq ?_))
  · show (((μ k).val + (tie c.key.2 w k).toNat : ℕ) : ℤ) = _
    rw [Nat.cast_add, Int.toNat_of_nonneg (range k).1]
  · rw [add_zero, rateSums]; congr 1
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow]
    congr 1
    rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, Nat.cast_add, add_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp),
      show (56 : ℕ) = 38 + 18 from rfl, pow_add, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp)]
end Case
/-- Coordinates that nothing has read may be drawn again. -/
theorem redraw {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (J : ι → Prop) (ψ : (ι → β) → (ι → β) → ℝ≥0∞)
    (h : ∀ m m' n n', (∀ i, ¬ J i → m i = m' i) → (∀ i, J i → n i = n' i) → ψ m n = ψ m' n') :
    mean (unif (ι → β)) (fun m => mean (unif (ι → β)) (ψ m)) = mean (unif (ι → β)) fun m => ψ m m := redraw' J ψ h

end LargeTables.Run.Blank
