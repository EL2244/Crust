import Graupel.Proof.RangeMain
import Graupel.Proof.RangeNum
import Graupel.Reshare.Witness.RangeSpec
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open Common (unif each mean ind mean_mul mean_le mean_const mean_pure' ind_le_one each_apply)
open scoped ENNReal
variable {α : Type} {Q n : ℕ}

theorem chance_le_one (p : PMF α) (E : α → Prop) : chance p E ≤ 1 := by
  rw [chance_eq]; exact mean_le _ fun _ _ => ind_le_one _
theorem chance_eq_one (p : PMF α) {E : α → Prop} (h : ∀ x ∈ p.support, E x) : chance p E = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 h
theorem chance_each : ∀ (m : ℕ) (p : Fin m → PMF α) (E : Fin m → α → Prop),
    chance (each m p) (fun v => ∀ l, E l (v l)) = ∏ l, chance (p l) (E l)
  | 0, _, _ => by rw [chance_eq_one _ fun _ _ l => l.elim0]; simp
  | m + 1, p, E => by
    rw [chance_eq, mean_each_succ, Fin.prod_univ_succ, ← chance_each m (fun i => p i.succ) fun i => E i.succ]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ind_and, mean_mul, chance_eq]
    rw [mul_comm, ← mean_mul]
    simp only [mul_comm]
theorem chance_weight (E : ℤ → Prop) [DecidablePred E] :
    chance weight E = (#(univ.filter fun k : Fin 256 => E ((k.val : ℤ) - 128)) : ℝ≥0∞) / 256 := by
  rw [chance_eq, mean_weight, ← chance_eq (unif (Fin 256)) fun k => E ((k.val : ℤ) - 128), chance,
    PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  congr 2
  exact Fintype.card_of_subtype _ (by simp)
theorem chance_class (m c : ℕ) (h : #(univ.filter fun k : Fin 256 => (m : ℤ) ∣ (k.val : ℤ) - 128 + 128) = c) :
    chance weight (fun r => (m : ℤ) ∣ r + 128) = (c : ℝ≥0∞) / 256 := by rw [chance_weight, h]
theorem chance_point {r : ℤ} (h : -128 ≤ r ∧ r < 128) : chance weight (· = r) = 1 / 256 := by
  rw [chance_weight, card_eq_one.2 ⟨⟨(r + 128).toNat, by omega⟩, by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega⟩, Nat.cast_one]
theorem point_le (p : PMF α) {E : α → Prop} {x : α} (h : E x) : p x ≤ chance p E := by
  rw [← PMF.toOuterMeasure_apply_singleton]; exact p.toOuterMeasure.mono (Set.singleton_subset_iff.2 h)
theorem near_mul {m c : ℕ} (h : m * (Q / m) + c = Q) : (m : ZMod Q) * (Q / m : ℕ) = -c := by
  have := congrArg (Nat.cast : ℕ → ZMod Q) h
  rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_mul] at this
  exact eq_neg_of_add_eq_zero_left this
theorem under_zero [NeZero Q] {B : ℕ} (h : 0 < B) : Under B (0 : ZMod Q) :=
  under_iff.2 ⟨0, by exact_mod_cast h, Int.cast_zero⟩
instance : Fact (1 < Graupel.Q) := ⟨by rw [Q6_eq]; norm_num⟩

theorem tight_not_short : ¬ NearlyShort tight := by
  rintro ⟨d, h1, h2, h⟩
  have a := h 0
  have b := h 1
  simp only [tight, Matrix.cons_val_zero, Matrix.cons_val_one, ← Nat.cast_mul, under_nat] at a b
  exact (by decide +kernel : ∀ d ∈ range 65, 1 ≤ d → ¬ (min (d * (Graupel.Q / 5) % Graupel.Q) (Graupel.Q - d * (Graupel.Q / 5) % Graupel.Q) < 2 ^ 92 ∧
    min (d * (Graupel.Q / 13) % Graupel.Q) (Graupel.Q - d * (Graupel.Q / 13) % Graupel.Q) < 2 ^ 92)) d (mem_range.2 (by omega)) h1 ⟨a, b⟩
theorem tight_chance : chance (weights 2) (Passes tight tightBeta) = 65 / 4096 := by
  refine le_antisymm ((rangeAt_sharp Graupel.Q Q6_ge 2 tight tightBeta).resolve_left tight_not_short) ?_
  have e := chance_each 2 (fun _ => weight) fun l r => ((![5, 13] l : ℕ) : ℤ) ∣ r + 128
  rw [Fin.prod_univ_two, chance_class _ 52 (by decide +kernel), chance_class _ 20 (by decide +kernel)] at e
  refine le_trans (le_of_eq ?_) (e.ge.trans (chance_mono _ fun rho hs h => ?_))
  · rw [← ENNReal.mul_div_mul_comm (by simp) (by simp), ← ENNReal.mul_div_mul_left 65 4096 (c := 16) (by simp) (by simp)]
    norm_num
  · obtain ⟨t, ht⟩ := h 0
    obtain ⟨u, hu⟩ := h 1
    have r0 := weight_range (each_support hs 0)
    have r1 := weight_range (each_support hs 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at ht hu
    refine under_iff.2 ⟨-t - 10 * u, by rw [abs_lt]; omega, ?_⟩
    have a : (5 : ZMod Graupel.Q) * tight 0 = -1 := by simpa [tight] using near_mul (Q := Graupel.Q) (m := 5) (c := 1) (by decide +kernel)
    have b : (13 : ZMod Graupel.Q) * tight 1 = -10 := by
      simpa [tight] using near_mul (Q := Graupel.Q) (m := 13) (c := 10) (by decide +kernel)
    have ht' : (rho 0 : ZMod Graupel.Q) + 128 = 5 * t := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod Graupel.Q) ht
    have hu' : (rho 1 : ZMod Graupel.Q) + 128 = 13 * u := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod Graupel.Q) hu
    rw [inner, Fin.sum_univ_two, tightBeta]
    push_cast
    linear_combination -(tight 0) * ht' - tight 1 * hu' - t * a - u * b
theorem met : Met := ⟨tight_not_short, tight_chance, by
  have := chance_each 40 (fun _ => weights 2) fun _ => Passes tight tightBeta
  rw [prod_const, card_univ, Fintype.card_fin, tight_chance] at this
  exact this⟩

theorem one_class [NeZero Q] {m c : ℕ} {v : ZMod Q} (hv : (m : ZMod Q) * v = -c) (E : ZMod Q → Prop)
    (hE : ∀ t : ℤ, |t| ≤ 256 → E (-(t * c : ℤ))) (hm : 1 ≤ m) :
    chance weight (fun r => (m : ℤ) ∣ r + 128) ≤ chance (weights 1) fun rho => E (inner rho (fun _ => v) + 128 * v) := by
  have e := chance_each 1 (fun _ => weight) fun _ r => (m : ℤ) ∣ r + 128
  rw [Fin.prod_univ_one] at e
  refine e.ge.trans (chance_mono _ fun rho hs h => ?_)
  obtain ⟨t, ht⟩ := h 0
  have r0 := weight_range (each_support hs 0)
  have ht' : (rho 0 : ZMod Q) + 128 = m * t := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod Q) ht
  have : inner rho (fun _ => v) + 128 * v = -(t * c : ℤ) := by
    rw [inner, Fin.sum_univ_one]; push_cast; linear_combination v * ht' + t * hv
  rw [this]
  refine hE t ?_
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rw [abs_le]; constructor <;> nlinarith

end Graupel.Reshare.Range
