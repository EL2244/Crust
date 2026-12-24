import SeedEngine.Specified.Witness.Strings
import SeedEngine.Specified.Proof.StringsTimed
/-! # Witnesses and controls for what time shows of refused strings -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Proof Proof.Strings
open scoped ENNReal

/-- A map of the value tells the more, the less likely each of its results is. -/
theorem le_leak {T V W : Type} [Fintype T] [Nonempty T] [Fintype V] [Nonempty V] (f : T → V) (β : V → W) {ρ : ℝ}
    (h : ∀ w, (#{v | β v = w} : ℝ) / Fintype.card V ≤ ρ) : 1 - ρ ≤ leak f (β ∘ f) := by
  have ρ0 : 0 ≤ ρ := le_trans (by positivity) (h (β (Classical.arbitrary V)))
  have k := event_le_add_statDist ((unif T).map fun t => (f t, β (f t))) ((unif V).bind fun v => (unif T).map fun t => (v, β (f t)))
    {a | β a.1 = a.2}
  rw [← mean_ind, ← mean_ind, beside_eq, mean_map, mean_map, mean_unif_prod, mean_comm] at k
  simp only [ind_pos trivial, mean_const, ENNReal.toReal_one] at k
  have a : (mean (unif T) fun t => mean (unif V) fun v => ind (β v = β (f t))) ≤ ENNReal.ofReal ρ :=
    mean_le _ fun t _ => (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) ρ0).2 ((mean_ind_toReal _).trans_le (h _))
  have b := ENNReal.toReal_le_of_le_ofReal ρ0 a
  rw [sub_le_iff_le_add']
  exact k.trans (add_le_add b (congrArg _ (beside_eq fun t => β (f t))).ge)

/-- **A course whose refusals show.** One page of 1,088 bytes gives 256 values modulo `q` by BelowQ. The list of refused strings differs between two
pages, and it tells under `2⁻⁴⁹⁰` of the values. -/
theorem page_timed : (∃ t t', (polynomial 1088).refused t ≠ (polynomial 1088).refused t') ∧
    leak (fun t => (polynomial 1088).read (coefficients 1088) (0, t)) (polynomial 1088).refused ≤ 1 / 2 ^ 490 := by
  refine ⟨⟨fun _ => 0, fun _ => 255, fun e => ?_⟩, (nearlyTimed _ _ _ _ 0 page_fits.1).trans ?_⟩
  · have one (x : Fin 256) : ((polynomial 1088).refused (fun _ => x) (0 : Fin 1)).head? =
        some (decide (q ≤ Rule.belowQ.string [x, x, x])) := by
      refine (refusals_head (d := .belowQ) (ds := .replicate 255 .belowQ) (n := 1088) (w := List.ofFn fun _ : Fin 1088 => x) (by decide)
        (by rw [List.length_ofFn]; decide)).trans ?_
      rw [List.ofFn_const]
      rfl
    have := (one 0).symm.trans ((congrArg (fun r => (r (0 : Fin 1)).head?) e).trans (one 255))
    exact absurd this (by decide)
  · rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
    exact page_fits.2

/-- **Control: a bit of the value.** Whatever the way to read bits from a stream, a map that gives the first bit has a leak of at least one half. -/
theorem bit_leaks {T : Type} [Fintype T] [Nonempty T] {n : ℕ} (f : T → Fin (n + 1) → ZMod 2) : 1 / 2 ≤ leak f fun t => f t 0 := by
  refine le_of_eq_of_le (by norm_num) (le_leak f (· 0) (ρ := 1 / 2) fun w => le_of_eq ?_)
  rw [← mean_ind_toReal, mean_unif_at (A := fun _ : Fin (n + 1) => ZMod 2) 0 fun v => ind (v = w), mean_ind_eq, unif_apply, ZMod.card]
  simp

/-- **Control: a string that serves twice.** Among 33 strings of 10 bits, let the first also serve whole as a value, refused or not. This value is uniform,
but the list of strings that are refused modulo 1021 tells more than `1 / 342` of it. Of the residue that the strings give it tells under `2⁻²⁷⁷`. -/
theorem twice_leaks : (unif (Fin 33 → Fin (2 ^ 10))).map (· 0) = unif (Fin (2 ^ 10)) ∧
    1 / 342 < leak (fun x : Fin 33 → Fin (2 ^ 10) => x 0) (refusedAt 1021) ∧
    leak (T := Fin 33 → Fin (2 ^ 10)) (spared 1 1021) (refusedAt 1021) < 1 / 2 ^ 277 := by
  refine ⟨ext_mean fun g => (mean_map ..).trans (mean_unif_at (A := fun _ : Fin 33 => Fin (2 ^ 10)) 0 g), ?_,
    (sparedTimed.1 1 1021 10 32 le_rfl (by decide)).trans_lt (by simpa using stringFigures.2.2.2.2)⟩
  have a := le_leak (fun x : Fin 33 → Fin (2 ^ 10) => x 0) (fun v => v.val < 1021) (ρ := 1021 / 1024) fun w => ?_
  · refine lt_of_lt_of_le (by norm_num) (a.trans (le_of_eq_of_le ?_ (coded _ _ _ _ _ (refusedAt 1021) (0 ∉ ·))))
    refine congrArg _ (funext fun x => propext ?_)
    simp only [comp, refusedAt, mem_filter, mem_univ, true_and, not_le]
  have c : #{v : Fin (2 ^ 10) | v.val < 1021} = 1021 := Fin.card_filter_val_lt.trans (by decide)
  have c' := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ 10)))) fun v => v.val < 1021
  rw [c, card_univ, Fintype.card_fin] at c'
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine le_of_le_of_eq (Nat.cast_le.2 (?_ : _ ≤ 1021)) Nat.cast_ofNat
  by_cases k : w
  · refine (card_le_card fun v hv => ?_).trans c.le
    simpa [k] using hv
  · refine (card_le_card (t := {v : Fin (2 ^ 10) | ¬ v.val < 1021}) fun v hv => ?_).trans (by omega)
    simpa [k] using hv

end SeedEngine.Specified.Witness
