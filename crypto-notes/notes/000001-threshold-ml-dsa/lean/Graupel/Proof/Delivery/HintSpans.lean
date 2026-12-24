import Graupel.Proof.Delivery.HintSpansRing
import Graupel.Proof.Delivery.NarrowNoise
import Graupel.Proof.StockRate
open Common Common.Stock
/-! # Graupel: the key and the summed nonce span, but for a chance of 1 in 1,000

At a root, the span fails only if the last three elements of s1 vanish, or if y is parallel to s1 there. The first
needs six coefficients of the key to take given values, and the second four draws of one signer's noise. -/
noncomputable section
namespace Graupel.Luck.Hint.Span
open Classical Finset Function Common
open Common (mean mean_mono mean_map mean_bind mean_const mean_add mean_sum mean_le mean_law_le mean_unif_congr mean_unif_set)
open Common.Slots (ev elt rt)
open Graupel.Proof.Games.Engine (r_pos draw_zero draw_ne zero_mem)
open scoped ENNReal

/-! ## One draw of the table -/
theorem Z_ge : (30.5 : ℝ) ≤ gaussMass 13.2 155 := by
  have one (k : ℕ) (hk : k ∈ Icc 1 40) : (1 - (k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8) ^ 8 ≤ gaussWeight 13.2 k := by
    have k40 : (k : ℝ) ≤ 40 := by exact_mod_cast (mem_Icc.1 hk).2
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have t : (k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8 ≤ 1 := by
      rw [div_div, div_le_one (by norm_num)]; nlinarith
    have := Real.add_one_le_exp (-((k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8))
    calc _ ≤ Real.exp (-((k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8)) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
      _ = _ := by rw [← Real.exp_nat_mul, gaussWeight]; congr 1; push_cast; ring
  have part : ∑ k ∈ Icc (1 : ℕ) 40, (1 - (k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8) ^ 8 ≤ ∑ k ∈ Icc 1 155, gaussWeight 13.2 k :=
    (sum_le_sum one).trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by norm_num)) fun k _ _ => (r_pos k).le)
  have num : (14.75 : ℝ) ≤ ∑ k ∈ Icc (1 : ℕ) 40, (1 - (k : ℝ) ^ 2 / (2 * 13.2 ^ 2) / 8) ^ 8 := by
    simp only [show Icc 1 40 = (range 40).map ⟨(· + 1), add_left_injective 1⟩ by decide, sum_map, sum_range_succ,
      sum_range_zero, Function.Embedding.coeFn_mk]
    norm_num
  unfold gaussMass; linarith
theorem draw_le (z : ℤ) : tableDraw 13.2 155 16 z ≤ .ofReal (1 / 30) := by
  have hZ := Z_ge
  have inv : 1 / gaussMass 13.2 155 ≤ 1 / 30.5 := one_div_le_one_div_of_le (by norm_num) hZ
  by_cases hz : z = 0
  · rw [hz, draw_zero]
    refine ENNReal.ofReal_le_ofReal (le_trans (by exact_mod_cast Proof.Games.Engine.zero_mem.2) ?_)
    norm_num at inv ⊢
    linarith
  · refine (draw_ne hz).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    split_ifs
    · have r1 : gaussWeight 13.2 z.natAbs ≤ 1 := Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
      refine (Nat.floor_le (by have := r_pos (s := 13.2) z.natAbs; positivity)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · rw [Nat.cast_zero]; positivity
theorem scan_atom (z : ℤ) : mean (unif (Fin 16 → Fin 256)) (fun a => _root_.Common.ind (tableScan a = z)) ≤ .ofReal (1 / 30) := by
  refine le_trans (le_of_eq ?_) (draw_le z)
  rw [← mean_map (unif (Fin 16 → Fin 256)) tableScan fun x => _root_.Common.ind (x = z), mean,
    tsum_eq_single z fun x hx => by rw [_root_.Common.ind, if_neg hx, mul_zero], _root_.Common.ind, if_pos rfl, mul_one]
  rfl
theorem scan_short (a : Fin 16 → Fin 256) : |tableScan a| ≤ 1000 := by
  have h (p : ℕ → Prop) [DecidablePred p] : (#{k ∈ Icc 1 155 | p k} : ℤ) ≤ 155 := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  unfold tableScan
  dsimp only
  split_ifs <;> simp only [abs_neg, Nat.abs_cast] <;> exact (h _).trans (by norm_num)

/-! ## The key -/
theorem last_inj : Injective fun j : Fin 3 => j.succ.succ := (Fin.succ_injective _).comp (Fin.succ_injective _)
theorem stock_zero (i : Fin 256) :
    mean Stock.key (fun s => _root_.Common.ind (∀ j, last (modq s.1) i j = 0)) ≤ (9⁻¹ : ℝ≥0∞) ^ 6 := by
  have e : mean Stock.key (fun s => _root_.Common.ind (∀ j, last (modq s.1) i j = 0)) =
      mean (unif (Fin (5 * 256) → Fin (8 + 1))) fun v =>
        _root_.Common.ind (∀ j, last (modq fun m => -4 + ((v m).val : ℤ)) i j = 0) := by
    show mean ((boxInt 5 (-4) 8).bind fun a => (boxInt 6 (-4) 8).bind fun b => PMF.pure (a, b)) _ = _
    simp only [mean_bind, mean_pure, mean_const]
    exact mean_map ..
  rw [e]
  have atom (z : ℤ) : mean (unif (Fin (8 + 1))) (fun a => _root_.Common.ind (-4 + (a.val : ℤ) = z)) ≤ 9⁻¹ :=
    (mean_unif_set {a : Fin (8 + 1) | -4 + (a.val : ℤ) = z} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
      Fin.ext (by have := Eq.trans ha (Eq.symm hb); omega))).trans (by simp)
  have key := slot (ι := Fin (5 * 256)) (α := Fin (8 + 1)) (J := Fin 3) (fun v => modq fun m => -4 + ((v m).val : ℤ)) id
    injective_id one_ne_zero (fun a => -4 + (a.val : ℤ)) (fun a => by have := a.isLt; rw [abs_le]; omega) atom
    (fun v v' _ m => by simp [modq]) (fun j => j.succ.succ) last_inj (fun _ _ => 0) (fun _ _ _ _ => rfl) i
  rw [Fintype.card_fin] at key
  exact le_trans (mean_mono _ fun v _ => ind_mono fun h j => h j) key
theorem tested_le (s : Pair) : testedKey s ≤ .ofReal (4 / 3) * Stock.key s := by
  have rate : ENNReal.ofReal (3 / 4) ≤ Stock.key.toOuterMeasure {x | KeyTest x} :=
    ENNReal.ofReal_le_of_le_toReal Proof.Sign.Stock.rate
  show given _ _ s ≤ _
  unfold given
  split_ifs with h
  · rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, mul_comm]
    refine mul_le_mul' ((ENNReal.inv_le_inv.2 rate).trans ?_) (Set.indicator_le_self _ _ s)
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by norm_num))

/-! ## The noise -/
theorem out_add (C d t : ℤ) : roundGrid 43 C (d + 2 ^ 43 * t) = roundGrid 43 C d + t := by
  unfold roundGrid
  rw [add_assoc _ _ t]
  congr 1
  rw [← Int.floor_add_intCast]
  congr 1
  push_cast
  field_simp
  ring
theorem value_last {u u' : NoiseBytes} (h : ∀ l, l ≠ Fin.last 19 → u l = u' l) :
    Noise.wide.value u = Noise.wide.value u' + 2 ^ 43 * (587 * (tableScan (u (Fin.last 19)) - tableScan (u' (Fin.last 19)))) := by
  have w : (chainWeights 19 (Tail.lastWeight .wide)).getD (Fin.last 19).val 0 = 587 * 2 ^ 43 := by decide +kernel
  rw [Tail.value_eq, Tail.value_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := 19), w,
    sum_congr rfl fun l _ => by rw [h _ (Fin.castSucc_lt_last l).ne]]
  push_cast
  ring
abbrev Cell := Party × Fin (5 * 256) × Fin 20
def curried : (Cell → Fin 16 → Fin 256) ≃ (Party → Use.Coins .wideNoise) :=
  ⟨fun v j m l => v (j, m, l), fun u k => u k.1 k.2.1 k.2.2, fun _ => rfl, fun _ => rfl⟩
/-- The summed first part of the nonce. -/
def summed (S : Finset Party) (x : Pair) (u' : Party → Use.Coins .narrowNoise) (u : Party → Use.Coins .wideNoise) : Vec 5 Fq :=
  ∑ j ∈ S, modq (sharesClear S x u u' j).1
theorem parallel {S : Finset Party} (hS : S.Nonempty) (x : Pair) (u' : Party → Use.Coins .narrowNoise) (s : Vec 5 Fq)
    (i : Fin 256) : mean (unif (Party → Use.Coins .wideNoise)) (fun u => _root_.Common.ind ((∃ j, last s i j ≠ 0) ∧
      ∀ j j', last (summed S x u' u) i j * last s i j' = last (summed S x u' u) i j' * last s i j)) ≤ .ofReal (1 / 30) ^ 4 := by
  by_cases ex : ∃ j, last s i j ≠ 0
  swap
  · exact ((mean_ind_eq_zero _ _).2 fun a _ h => ex h.1).trans_le zero_le
  obtain ⟨j0, h0⟩ := ex
  obtain ⟨p, hp⟩ := hS
  rw [← mean_unif_congr curried]
  refine le_trans (mean_mono _ fun v _ => ind_mono fun h j => ?_)
    (slot (J := Fin 2) (fun v => summed S x u' (curried v)) (fun m => (p, m, Fin.last 19))
      (fun m m' e => congrArg (·.2.1) e) (w := 587) (by decide +kernel) tableScan scan_short scan_atom (fun v v' h m => ?_)
      (fun j => (j0.succAbove j).succ.succ) (last_inj.comp Fin.succAbove_right_injective)
      (fun j y => last y i j0 * last s i (j0.succAbove j) / last s i j0) (fun j y y' h => ?_) i)
  · exact (eq_div_iff h0).2 (h.2 (j0.succAbove j) j0)
  · have other (j) (hj : j ∈ S.erase p) : curried v j m = curried v' j m := funext fun l => h _ fun ⟨_, e⟩ =>
      ne_of_mem_erase hj (congrArg (·.1) e).symm
    have own := value_last (u := curried v p m) (u' := curried v' p m) fun l hl => h _ fun ⟨_, e⟩ =>
      hl (congrArg (·.2.2) e).symm
    simp only [summed, Finset.sum_apply, modq, sharesClear, ← add_sum_erase S _ hp]
    rw [sum_congr rfl fun j hj => by rw [other j hj], own, show Noise.wide.bits = 43 from rfl, out_add]
    push_cast
    simp only [curried, Equiv.coe_fn_mk]
    ring
  · simp only [last, h _ fun ⟨j, e⟩ => Fin.succAbove_ne j0 j (last_inj e)]

/-! ## The chance -/
theorem outer_eq {α : Type} (p : PMF α) (E : α → Prop) : p.toOuterMeasure {x | E x} = mean p fun x => _root_.Common.ind (E x) := by
  rw [PMF.toOuterMeasure_apply, mean]
  exact tsum_congr fun x => by by_cases h : E x <;> simp [_root_.Common.ind, h]
theorem ind_fails (y s : Vec 5 Fq) : _root_.Common.ind (¬ Spans y s) ≤ ∑ i, (_root_.Common.ind (∀ j, last s i j = 0) +
    _root_.Common.ind ((∃ j, last s i j ≠ 0) ∧ ∀ j j', last y i j * last s i j' = last y i j' * last s i j)) := by
  by_cases h : Spans y s
  · rw [_root_.Common.ind, if_neg (not_not.2 h)]; exact zero_le
  obtain ⟨i, hi⟩ := not_forall.1 fun k => h (spans k)
  push Not at hi
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ i))
  refine le_trans (ind_mono fun _ => ?_) (ind_or_le _ _)
  by_cases z : ∀ j, last s i j = 0
  · exact .inl z
  · exact .inr ⟨not_forall.1 z, hi⟩
theorem spansOften : SpansOften 0.001 := fun S x u' hS => by
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  rw [outer_eq]
  show mean (testedKey.bind fun s => (unif (Party → Use.Coins .wideNoise)).bind fun u => PMF.pure (s, u)) _ ≤ _
  simp only [mean_bind, mean_pure]
  refine (mean_mono _ fun s _ => mean_mono _ fun u _ => ind_fails (summed S x u' u) (modq s.1)).trans ?_
  simp only [mean_sum, mean_add, mean_const]
  refine (sum_le_sum fun i _ => add_le_add ((mean_law_le tested_le _).trans (mul_le_mul' le_rfl (stock_zero i)))
    (mean_le _ fun s _ => parallel hS x u' (modq s.1) i)).trans ?_
  rw [sum_const, card_fin, nsmul_eq_mul, show (9⁻¹ : ℝ≥0∞) = .ofReal (1 / 9) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Graupel.Luck.Hint.Span
