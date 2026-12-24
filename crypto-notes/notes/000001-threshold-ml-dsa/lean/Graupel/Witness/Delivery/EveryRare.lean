import Graupel.Proof.BindUnion
import Graupel.Proof.NoiseTailJoin
import Graupel.Proof.Top.NumRanged
import Graupel.Witness.Delivery.EveryUnique
open Graupel.Proof Graupel.Reshare.Range
/-! # Graupel: the dealer's keys are short, and the first row of zeros binds the opening key, but for 2 ^ (-990) -/
noncomputable section
namespace Graupel.Luck.Every
open Classical Finset Common
open Graupel.Proof.Rows hiding size
open Common (mean ind mean_bind' mean_pure' mean_const)
open Graupel.Proof.Noise.Tail (Quiet loud chance_at norm_tail)
open Graupel (RQ)
open Graupel.Proof.Bind (Small Multiple)
open Graupel.Reshare.Range (chance chance_eq chance_mono chance_or chance_exists_le)
open Graupel.Proof.Plan (each_meets cut_meets)
open scoped ENNReal
set_option maxRecDepth 100000

theorem bind_le {α β : Type} {p : PMF α} {f : α → PMF β} {S : Set β} (good : α → Prop) {δ c : ℝ≥0∞}
    (rare : Reshare.Range.chance p (¬ good ·) ≤ δ) (h : ∀ a ∈ p.support, good a → (f a).toOuterMeasure S ≤ c) :
    (p.bind f).toOuterMeasure S ≤ δ + c := by
  refine le_trans ?_ (add_le_add_left rare c)
  rw [PMF.toOuterMeasure_bind_apply, chance_eq, ← mean_const p c, ← mean_add]
  refine mean_mono p fun a m => ?_
  by_cases g : good a
  · exact (h a m g).trans le_add_self
  · refine le_trans ?_ le_self_add
    rw [ind, if_pos g]
    exact (MeasureTheory.measure_mono (Set.subset_univ S)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))
theorem bind_all {α β : Type} {p : PMF α} {f : α → PMF β} {S : Set β} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, (f a).toOuterMeasure S ≤ c) : (p.bind f).toOuterMeasure S ≤ c :=
  (bind_le (fun _ => True) (δ := 0) (by simp [Reshare.Range.chance]) fun a m _ => h a m).trans_eq (zero_add c)
/-- The unit of the tails. -/
def tiny : ℝ≥0∞ := .ofReal (2 ^ (-1000 : ℝ))

/-! ## The draws -/
theorem unbound : Reshare.Range.chance (unif rowsOk.R) (fun a => ¬ Binding (a.2.2.1 0)) ≤ tiny := by
  let shift (d : Fin 15360 → Fin 5) : Coefficients := fun k => d k - 2
  refine le_trans (chance_mono _ (E' := fun a => ∃ d, shift d ≠ 0 ∧ Multiple (2 ^ 17) (a.2.2.1 0 * ringElement (shift d))) fun a _ h => ?_)
    ((chance_exists_le _ _ (64 * 2 ^ (-66.08 * 15360 : ℝ)) fun d => ?_).trans ?_)
  · simp only [Binding, not_forall] at h
    obtain ⟨δ, short, small, ne⟩ := h
    have e : shift (fun k => ⟨(δ k + 2).toNat, by have := abs_le.1 (short k); omega⟩) = δ := funext fun k => by
      have := abs_le.1 (short k); simp only [shift]; omega
    exact ⟨_, e.symm ▸ ne, 1, le_rfl, by norm_num, by rw [e, Nat.cast_one, one_mul]; exact small⟩
  · by_cases z : shift d = 0
    · exact Bind.chance_never _ (fun _ h => h.1 z) _
    have short (k) : |shift d k| ≤ 2 := by have := (d k).2; simp only [shift, abs_le]; omega
    let f : rowsOk.R →+ RQ := ⟨⟨fun a => a.2.2.1 0 * ringElement (shift d), zero_mul _⟩, fun _ _ => add_mul ..⟩
    refine (chance_mono _ fun _ _ h => h.2).trans (Bind.multiple_chance (B := 2 ^ 17) ?_ f (Ideal.span {ringElement (shift d)})
      (fun _ => Ideal.mem_span_singleton'.trans ⟨fun ⟨a, h⟩ => ⟨(0, 0, fun _ => a, 0), h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩) fun all => z ?_)
    · exact le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two (show ((17 : ℕ) : ℝ) ≤ 92.01 by norm_num))
    · have := all _ (Ideal.mem_span_singleton_self _) (Bind.small_iff.2 ⟨_, fun k => (short k).trans_lt (by norm_num), rfl⟩)
      rw [← Bind.red_zero, ringElement_eq_iff] at this
      exact funext fun k => zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ((this k).trans Int.cast_zero))
        ((short k).trans_lt (by decide +kernel))
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, tiny, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    have six : (64 : ℝ≥0∞) ≤ 2 ^ ((6 : ℕ) : ℝ) := by rw [ENNReal.rpow_natCast]; norm_num
    exact (Bind.mul_le_rpow (Bind.nat_pow_le (a := 5) (e := (3 : ℕ)) (by rw [Real.rpow_natCast]; norm_num) 15360)
      (Bind.mul_le_rpow six le_rfl)).trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
theorem long_seeds : Reshare.Range.chance rowsSk.secret (fun x => ¬ ∀ b, Rows.size (x.2 b) ≤ (150000 : ℕ)) ≤ 3 * tiny := by
  have : Reshare.Range.chance rowsSk.secret (fun x => ¬ ∀ b, Rows.size (x.2 b) ≤ (150000 : ℕ)) =
      Reshare.Range.chance (each 3 fun _ => partsOf (gauss 284.3)) fun w => ∃ b, ((150000 : ℕ) : ℝ) < Rows.size (w b) := by
    simp only [chance_eq, skSecrets, mean_bind', mean_pure', mean_const, not_forall, not_le]
  exact this.trans_le ((chance_exists_le _ _ _ fun b => (chance_at _ b (((150000 : ℕ) : ℝ) < Rows.size ·)).trans_le
    (norm_tail (by norm_num) (by norm_num))).trans_eq (by simp [tiny]))
/-- An element with coefficients of size at most 42,200. -/
def Low (y : RQ) : Prop := ∃ v : Coefficients, (∀ k, |v k| ≤ 42200) ∧ y = ringElement v
theorem not_low : Reshare.Range.chance (coefficientsOf (gauss 4.53)) (fun v => ¬ Low (ringElement v)) ≤ tiny := by
  refine (chance_mono _ (E' := fun e => 700 < Bind.norm e) fun v _ h => ?_).trans
    (Keep.Noise.row_tail.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine not_le.1 fun short => h ⟨v, fun k => ?_, rfl⟩
    have : (v k : ℝ) ^ 2 ≤ Bind.norm v ^ 2 := by
      rw [Bind.norm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
      exact single_le_sum (f := fun k => (v k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
    exact_mod_cast (abs_le_of_sq_le_sq' this (Real.sqrt_nonneg _) |> abs_le.2).trans (short.trans (show _ ≤ (42200 : ℝ) by norm_num))
  · rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by linarith [Real.log_two_lt_d9])
theorem loud_ok : Reshare.Range.chance rowsOk.noise (fun e => ¬ (Quiet rowsUnderOk e.1 ∧ Low e.2.1 ∧ Low (e.2.2.1 0))) ≤ 6 * tiny + (tiny + tiny) := by
  simp only [not_and_or]
  refine (chance_or ..).trans (add_le_add ?_ ((chance_or ..).trans (add_le_add ?_ ?_)))
  · have side : Reshare.Range.chance rowsOk.noise (fun e => ¬ Quiet rowsUnderOk e.1) = Reshare.Range.chance (rowErrors rowsUnderOk) (¬ Quiet rowsUnderOk ·) := by
      simp only [chance_eq, mean_bind', mean_pure', mean_const]
    exact side.trans_le ((loud _).trans_eq (by rw [show rowsUnderOk.length = 6 by decide +kernel]; rfl))
  · refine le_of_eq_of_le ?_ not_low
    simp only [chance_eq, okErrors, mean_bind', mean_pure', mean_const]
  · have side : Reshare.Range.chance rowsOk.noise (fun e => ¬ Low (e.2.2.1 0)) =
        Reshare.Range.chance (each 3 fun _ => (coefficientsOf (gauss 4.53)).map ringElement) fun z => ¬ Low (z 0) := by
      simp only [chance_eq, okErrors, mean_bind', mean_pure', mean_const]
    rw [side, chance_at _ 0 (¬ Low ·), Weights.chance_map]
    exact not_low
theorem body_le (T : Rows) (a x m) (P : T.R → Prop) :
    Reshare.Range.chance (T.body a x m) (fun b => ¬ ∃ e, P e ∧ b = -(a * T.into x) + e + m) ≤ Reshare.Range.chance T.noise (¬ P ·) := by
  rw [Rows.body, Weights.chance_map]
  exact chance_mono _ fun e _ h g => h ⟨e, g, rfl⟩
theorem abs_times {a b : Fin 256 → ℤ} (ha : ∀ i, |a i| ≤ 4) (hb : ∀ i, |b i| ≤ 4) (k) : |polyMul a (polyConj b) k| ≤ 4096 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 16 fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine (mul_le_mul (b := 4) (d := 4) ?_ ?_ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · split_ifs; exacts [ha _, (abs_neg _).trans_le (ha _)]
  · unfold polyConj; split_ifs; exacts [hb _, (abs_neg _).trans_le (hb _)]
theorem gamma_near {s : Pair} (h : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) {Γ : Gamma} (k) (near : |Γ k - gammaCentre s k| ≤ 12230) :
    |Γ k| ≤ 2 ^ 30 := by
  have sums (k) : |correlation 1 36 s s k| ≤ 1000000 := by
    have a := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ fun j _ =>
      abs_times (a := part s.1 j) (b := part s.1 j) (fun _ => h.1 _) (fun _ => h.1 _) k)
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ fun j _ =>
      abs_times (a := part s.2 j) (b := part s.2 j) (fun _ => h.2 _) (fun _ => h.2 _) k)
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, abs_le] at a b
    rw [correlation, abs_le]; push_cast at a b; omega
  have bar : 0 ≤ gammaFactor ∧ gammaFactor ≤ 5 := by norm_num [gammaFactor, q]
  have centre : |gammaCentre s k| ≤ 5 * (49 * 1000000) := by
    rw [gammaCentre, abs_mul, abs_of_nonneg bar.1]
    refine mul_le_mul bar.2 ?_ (abs_nonneg _) (by norm_num)
    have : |(if k = 0 then 49 else 2) * correlation 1 36 s s (k.castLE (by decide))| ≤ 49 * 1000000 := by
      rw [abs_mul]; exact mul_le_mul (by split_ifs <;> norm_num) (sums _) (abs_nonneg _) (by norm_num)
    exact_mod_cast this
  have : |(Γ k : ℝ)| ≤ 2 ^ 30 := by
    rw [abs_le] at near centre ⊢
    constructor <;> linarith [near.1, near.2, centre.1, centre.2]
  exact_mod_cast this
theorem gamma_le {s : Pair} (h : (∀ i, |s.1 i| ≤ 4) ∧ ∀ i, |s.2 i| ≤ 4) {Γ} (m : Γ ∈ (roundedGamma (gammaCentre s)).support) (k) :
    |Γ k| ≤ 2 ^ 30 := gamma_near h k ((cut_meets (each_meets m k)).trans (by norm_num))
theorem sparse_le {z : ℤ} (h : z ∈ sparseTernary.support) : |z| ≤ 1 := by
  obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  split_ifs <;> norm_num
theorem trit_le {z : ℤ} (h : z ∈ ternary.support) : |z| ≤ 1 := by
  obtain ⟨⟨a, b⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  cases a <;> cases b <;> decide

/-! ## The dealer -/
theorem rare_keys : keyGenDist.toOuterMeasure {κ | ¬ (Short κ ∧ Binding (κ.table.halvesOk.2.2.1 0))} ≤
    tiny + (3 * tiny + (42 * tiny + (6 * tiny + (tiny + tiny) + 0))) := by
  unfold keyGenDist keyGen
  rw [lazy_sample]
  refine bind_all fun ρ _ => ?_
  rw [lazy_sample]
  refine bind_all fun seed _ => ?_
  refine (congrArg (fun p : PMF Keys => p.toOuterMeasure _) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed)
    (z := .halvesOk seed) _ nofun nofun nofun)).trans_le ?_
  refine bind_all fun A _ => bind_all fun a _ => bind_le (fun a' : rowsOk.R => Binding (a'.2.2.1 0)) unbound fun a' _ binds => ?_
  rw [lazy_sample]
  refine bind_all fun s hs => ?_
  have small := Sign.mem_stockKey.1 ((Sign.Wit.given_mem Sign.some_pass s).1 hs).2
  rw [lazy_sample]
  refine bind_all fun Γ hΓ => ?_
  rw [lazy_sample]
  refine bind_all fun g _ => ?_
  rw [lazy_sample]
  refine bind_le _ long_seeds fun sk hsk seeds => ?_
  rw [lazy_sample]
  refine bind_all fun ok hok => ?_
  rw [lazy_sample]
  refine bind_le _ ((body_le rowsSk a sk _ (Quiet rowsUnderSk)).trans ((loud _).trans_eq
    (by rw [show rowsUnderSk.length = 42 by decide +kernel]; rfl))) fun b _ main => ?_
  rw [lazy_sample]
  refine bind_le _ ((body_le rowsOk a' ok _ _).trans loud_ok) fun b' _ ⟨e, ⟨q₁, q₂, q₃⟩, sub⟩ => ?_
  obtain ⟨S, hS, rest⟩ := (PMF.mem_support_bind_iff ..).1 hsk
  obtain ⟨w, -, same⟩ := (PMF.mem_support_bind_iff ..).1 rest
  have first : sk.1 = S := congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 same)
  refine ((PMF.toOuterMeasure_pure_apply ..).trans (if_neg (not_not.2 ⟨⟨small, gamma_le small hΓ,
    fun a k => sparse_le (each_meets (each_meets (first ▸ hS) a) k), fun b a k => (coef_le (seeds b) a k).trans (by norm_num),
    fun k => trit_le (each_meets hok k), rfl, main, e, q₁, q₂, q₃, sub⟩, binds⟩))).le
theorem rare : keyGenDist.toOuterMeasure {κ | ¬ (Short κ ∧ Binding (κ.table.halvesOk.2.2.1 0))} ≤ .ofReal (2 ^ (-990 : ℝ)) := by
  refine rare_keys.trans (le_trans (b := 1024 * tiny) ?_ (le_of_eq ?_))
  · calc _ = 54 * tiny := by ring
      _ ≤ _ := mul_le_mul_left (by norm_num) _
  · rw [tiny, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), show (-990 : ℝ) = (10 : ℕ) + -1000 by norm_num,
      Real.rpow_add two_pos, Real.rpow_natCast]
    norm_num
end Graupel.Luck.Every
