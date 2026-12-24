import Graupel.Proof.SignBase
import Graupel.Turns.Whole.Proof.SignPlan
import Graupel.Turns.Whole.Proof.TokenTools
/-! # Graupel with tokens: two strings seldom have masks that agree modulo 2 ^ 8 -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Common.Hop
open scoped ENNReal

section Numbers
variable {n N : ℕ}
theorem val_lift [NeZero n] (e : N = 2 ^ 8 * n) (z : ZMod n) : ((2 ^ 8 * z.val : ℕ) : ZMod N).val = 2 ^ 8 * z.val :=
  ZMod.val_cast_of_lt (e ▸ Nat.mul_lt_mul_of_pos_left z.val_lt (by positivity))
theorem lift_back [NeZero N] (e : N = 2 ^ 8 * n) {d : ZMod N} (h : d.val % 2 ^ 8 = 0) :
    ((2 ^ 8 * ((d.val / 2 ^ 8 : ℕ) : ZMod n).val : ℕ) : ZMod N) = d := by
  rw [ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (e ▸ d.val_lt)), Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h),
    ZMod.natCast_zmod_val]
theorem low_sub [NeZero N] (e : N = 2 ^ 8 * n) {a b : ZMod N} (ha : a.val % 2 ^ 8 = 0) (hb : b.val % 2 ^ 8 = 0) : (a - b).val % 2 ^ 8 = 0 := by
  have d : 2 ^ 8 ∣ N := ⟨n, e⟩
  have key (a : ZMod N) : a.val % 2 ^ 8 = 0 ↔ ZMod.castHom d (ZMod (2 ^ 8)) a = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [key] at ha hb ⊢
  rw [map_sub, ha, hb, sub_zero]
end Numbers
/-- Each value is a multiple of 2 ^ 8. -/
def Even8 (v : Fine) : Prop := ∀ i, (v i).val % 2 ^ 8 = 0
theorem raised_val (z : Vec 5 Fq) (i) : (raised z i).val = 2 ^ 8 * (z i).val := val_lift rfl (z i)
theorem even_raised (z : Vec 5 Fq) : Even8 (raised z) := fun i => by rw [raised_val]; exact Nat.mul_mod_right ..
theorem raised_back (z : Vec 5 Fq) : (fun i => (((raised z i).val / 2 ^ 8 : ℕ) : Fq)) = z := funext fun i => by
  rw [raised_val, Nat.mul_div_cancel_left _ (by positivity), ZMod.natCast_zmod_val]
theorem Even8.sub {a b : Fine} (ha : Even8 a) (hb : Even8 b) : Even8 (a - b) := fun i => low_sub (n := q) rfl (ha i) (hb i)
theorem Even8.range {d : Fine} (h : Even8 d) : d ∈ Set.range raised := ⟨_, funext fun i => lift_back (n := q) rfl (h i)⟩
theorem share {ι : Type} [Fintype ι] [DecidableEq ι] {n N k : ℕ} [NeZero n] [NeZero N] (e : N = 2 ^ 8 * n) (c : Fintype.card ι = k)
    [Fintype (ι → ZMod N)] (f : (ι → ZMod n) → ι → ZMod N) :
    mean (unif (ι → ZMod N)) (fun d => ind (d ∈ Set.range f)) ≤ 1 / 2 ^ (8 * k) := by
  refine (mean_unif_set _ (Fintype.card (ι → ZMod n)) ?_).trans_eq ?_
  · rw [← Set.image_univ]
    exact (Set.encard_image_le ..).trans_eq (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card])
  have n0 : (n : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne n)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
    Nat.card_eq_fintype_card, c, e]
  push_cast
  rw [mul_pow, pow_mul, show (2 : ℝ≥0∞) ^ 8 = 256 by norm_num, div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel n0 (by simp), mul_one, one_div]
theorem even_rare (m : Fine) : mean (unif Fine) (fun m' => ind (Even8 (m - m'))) ≤ 1 / 2 ^ (8 * 1280) :=
  (mean_unif_equiv (Equiv.subLeft m) fun d => ind (Even8 d)).trans_le
    ((mean_ind_mono _ fun _ _ h => h.range).trans (share (n := q) rfl (Fintype.card_fin _) raised))
variable {E : Two.Sign.Engine}
/-- The point of the mask for an attempt, a party and a string. -/
abbrev hidden (τ : Name) (j : Party) (sd : Key) : Top := .inl (.inl (.inl (.hide τ j sd)))
/-- Tests whether two strings have masks that agree modulo 2 ^ 8. -/
def clash (c : Name × Party × Key × Key) : Prog Top (Top.Ans E) Bool := if c.2.2.1 = c.2.2.2 then pure false else
  .ask (hidden c.1 c.2.1 c.2.2.1) fun (m : Fine) => .ask (hidden c.1 c.2.1 c.2.2.2) fun (m' : Fine) => .ret (decide (Even8 (m - m')))
/-- No two strings have such masks. -/
def Spread (g : (z : Top) → z.Ans E) : Prop := ∀ τ j sd sd', Even8 ((g (hidden τ j sd) : Fine) - g (hidden τ j sd')) → sd = sd'
theorem clash_fixed {g : (z : Top) → z.Ans E} (h : ¬ Spread g) : 1 ≤ ∑ c, fixed g (clash c) true := by
  simp only [Spread, not_forall] at h
  obtain ⟨τ, j, sd, sd', e, ne⟩ := h
  have one {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (c : ι) : f c ≤ ∑ c, f c := single_le_sum (fun _ _ => zero_le) (mem_univ c)
  refine le_trans (le_of_eq ?_) (one _ (τ, j, sd, sd'))
  simp only [clash, if_neg ne, fixed, e, decide_true, PMF.pure_apply, if_true]
theorem clash_lazy (c) : lazy (Top.dist E) (clash c) (fun _ => none) true ≤ 1 / 2 ^ (8 * 1280) := by
  obtain ⟨τ, j, sd, sd'⟩ := c
  by_cases ne : sd = sd'
  · simp [clash, ne, lazy_pure]
  rw [clash, if_neg ne, lazy_ask_none _ rfl, bind_true]
  refine mean_le _ fun m _ => ?_
  rw [lazy_ask_none _ (@update_of_ne _ _ (_) _ _ (by simpa using Ne.symm ne) _ _), bind_true]
  refine le_trans (le_of_eq (congrArg _ (funext fun m' => ?_))) (even_rare m)
  by_cases c : Even8 (m - m') <;> simp [lazy, c, ind]
theorem clash_sum : ∑ c, lazy (Top.dist E) (clash c) (fun _ => none) true ≤ .ofReal eMask := by
  refine (sum_le_card_nsmul _ _ _ fun c _ => clash_lazy c).trans ?_
  have card : Fintype.card (Name × Party × Key × Key) ≤ 2 ^ 1240 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; decide +kernel
  rw [card_univ, nsmul_eq_mul, eMask, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans_eq ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, show 8 * 1280 = 9000 + 1240 from rfl, pow_add, one_div, one_div,
    ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
/-- A bound at each table with spread masks holds for drawn tables, up to eMask. -/
theorem off_clash {p p' : Prog Top (Top.Ans E) Bool} (h : ∀ g, Spread g → fixed g p true ≤ fixed g p' true) :
    (lazy (Top.dist E) p (fun _ => none) true).toReal ≤ (lazy (Top.dist E) p' (fun _ => none) true).toReal + eMask := by
  have : ∀ z : Top, Countable (z.Ans E) := by rintro ((z | _ | _ | _) | _ | _ | _) <;> infer_instance
  refine toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by unfold eMask; positivity)
    ((Tool.lazy_le_sum _ p p' clash fun g => ?_).trans (add_le_add le_rfl clash_sum))
  by_cases spread : Spread g
  exacts [le_add_right (h g spread), (PMF.coe_le_one ..).trans (le_add_left (clash_fixed spread))]
end Graupel.Proof.Sign.Tokens
