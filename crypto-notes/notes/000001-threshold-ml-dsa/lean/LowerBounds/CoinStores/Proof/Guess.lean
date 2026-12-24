import LowerBounds.CoinStores.Proof.Stop
import LowerBounds.Common.Average

/-! # The prover that guesses one column at a time, and the figures -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset
open scoped Classical

theorem sessionClaim : SessionClaim := by
  intro F Col _ _ K ι r u t hι
  refine ⟨⟨univ.filter fun c => ¬ (u c = ∑ x, r c x ∧ t c = ∑ x, ι x * r c x),
    fun c => if h : ∃ δ, Agrees ι (r c) (u c) (t c) δ then some h.choose else none⟩, fun c => by simp, fun Δ => ?_⟩
  refine forall_congr' fun c => ?_
  simp only [mem_filter, mem_univ, true_and]
  by_cases hc : u c = ∑ x, r c x ∧ t c = ∑ x, ι x * r c x
  · refine iff_of_true (fun h => absurd hc h) ?_
    rw [agrees_iff, hc.1, hc.2, sub_self, sub_self, mul_zero]
  · refine ⟨fun h => ?_, fun h _ => ?_⟩
    · have := h hc
      split_ifs at this with he
      exact Option.some.inj this ▸ he.choose_spec
    · have he : ∃ δ, Agrees ι (r c) (u c) (t c) δ := ⟨_, h⟩
      have hu : u c ≠ ∑ x, r c x := fun e => hc ⟨e, by
        rw [agrees_iff, e, sub_self, mul_zero] at h
        exact (sub_eq_zero.1 h.symm)⟩
      rw [dif_pos he, (columnClaim F (Fin K) ι (r c) hι).2.1 _ _ _ _ hu he.choose_spec h]

section
variable {Col : Type} [Fintype Col] {K d : ℕ} (col : Fin d ↪ Col) (Δ : Col → Fin K)

/-- The digit of column number `i`, as a number. -/
def digit (i : ℕ) : ℕ := if h : i < d then Δ (col ⟨i, h⟩) else 0

theorem agrees_guesser (h : List Bool) (i : Fin d) :
    (guesser K col h).agrees (col i) = some (Δ (col i)) ↔ refused h i = digit col Δ i := by
  simp only [guesser, col.injective.extend_apply, digit, dif_pos i.2]
  split_ifs with hr
  · simp [Fin.ext_iff]
  · exact iff_of_false (by simp) fun e => hr (e ▸ (Δ (col i)).2)

theorem passes_early {h : List Bool} (hj : h.count true < d) :
    (guesser K col h).Passes Δ ↔ refused h (h.count true) = digit col Δ (h.count true) := by
  rw [← agrees_guesser col Δ h ⟨_, hj⟩]
  simp [Session.Passes, guesser, hj]

theorem passes_late {h : List Bool} (hj : d ≤ h.count true) (hr : ∀ i < d, refused h i = digit col Δ i) :
    (guesser K col h).altered = univ.map col ∧ (guesser K col h).Passes Δ := by
  have e : (guesser K col h).altered = univ.map col := dif_neg (not_lt.2 hj)
  refine ⟨e, fun c hc => ?_⟩
  rw [e] at hc
  obtain ⟨i, -, rfl⟩ := mem_map.1 hc
  exact (agrees_guesser col Δ h i).2 (hr i i.2)

/-- What holds of the verdicts of the guesser at each time. -/
structure Inv (h : List Bool) : Prop where
  done : ∀ i < h.count true, i < d → refused h i = digit col Δ i
  ahead : ∀ i, h.count true < i → refused h i = 0
  early : h.count true < d → refused h (h.count true) ≤ digit col Δ (h.count true) ∧
    h.count false = ∑ i ∈ range (h.count true), digit col Δ i + refused h (h.count true)
  late : d ≤ h.count true → h.count false = ∑ i ∈ range d, digit col Δ i

theorem inv (n : ℕ) : Inv col Δ (verdicts (guesser K col) Δ n) := by
  induction n with
  | zero =>
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ => ⟨Nat.zero_le _, rfl⟩, fun h => by
      obtain rfl : d = 0 := Nat.le_zero.1 h
      rfl⟩
  | succ n ih =>
    rw [verdicts]
    generalize verdicts (guesser K col) Δ n = h at ih
    by_cases hp : (guesser K col h).Passes Δ
    · rw [decide_eq_true hp]
      have c1 : (true :: h).count true = h.count true + 1 := by simp
      have c2 : (true :: h).count false = h.count false := by simp
      refine ⟨fun i hi hd => ?_, fun i hi => ih.ahead i (by omega), fun hd => ?_, fun hd => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (c1 ▸ hi) with hi | rfl
        · exact ih.done i hi hd
        · exact (passes_early col Δ hd).1 hp
      · have hd' : h.count true < d := by omega
        have z : refused (true :: h) (h.count true + 1) = 0 := ih.ahead _ (Nat.lt_succ_self _)
        rw [c1, c2, z, sum_range_succ, (ih.early hd').2, (passes_early col Δ hd').1 hp]
        exact ⟨Nat.zero_le _, rfl⟩
      · by_cases hd' : h.count true < d
        · obtain rfl : d = h.count true + 1 := by omega
          rw [c2, sum_range_succ, (ih.early hd').2, (passes_early col Δ hd').1 hp]
        · rw [c2, ih.late (not_lt.1 hd')]
    · rw [decide_eq_false hp]
      have c1 : (false :: h).count true = h.count true := by simp
      have c2 : (false :: h).count false = h.count false + 1 := by simp
      have hd : h.count true < d := by
        by_contra hd
        exact hp (passes_late col Δ (not_lt.1 hd) fun i hi => ih.done i (by omega) hi).2
      have ne := mt (passes_early col Δ hd).2 hp
      have e := ih.early hd
      refine ⟨fun i hi hd => ?_, fun i hi => ?_, fun _ => ?_, fun h' => by omega⟩
      · rw [refused, if_neg (by omega), add_zero, ih.done i (by omega) hd]
      · rw [refused, if_neg (by omega), add_zero, ih.ahead i (by omega)]
      · rw [c1, c2, refused, if_pos rfl]
        omega

theorem length_verdicts (σ : Prover Col K) (n : ℕ) :
    (verdicts σ Δ n).count true + (verdicts σ Δ n).count false = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [verdicts]
    cases decide ((σ (verdicts σ Δ n)).Passes Δ) <;> simp <;> omega

theorem sum_digit : ∑ i ∈ range d, digit col Δ i = ∑ i, (Δ (col i) : ℕ) := by
  rw [sum_range]
  exact sum_congr rfl fun i _ => dif_pos i.2

theorem time_iff (n : ℕ) : ∑ i, ((Δ (col i) : ℕ) + 1) ≤ n ↔ d ≤ (verdicts (guesser K col) Δ n).count true := by
  have I := inv col Δ n
  have L := length_verdicts Δ (guesser K col) n
  rw [sum_add_distrib, ← sum_digit, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine ⟨fun h => by_contra fun hd => ?_, fun hd => ?_⟩
  · have e := I.early (not_le.1 hd)
    have : ∑ i ∈ range ((verdicts (guesser K col) Δ n).count true + 1), digit col Δ i ≤ ∑ i ∈ range d, digit col Δ i :=
      sum_le_sum_of_subset (range_subset_range.2 (not_le.1 hd))
    rw [sum_range_succ] at this
    omega
  · have := I.late hd
    omega

theorem atOnce_iff (F : ℕ) : PassesAtOnce (guesser K col) Δ d F ↔ ∑ i, (Δ (col i) : ℕ) < F := by
  rw [← sum_digit]
  refine ⟨fun ⟨n, h1, h2, h3⟩ => ?_, fun h => ?_⟩
  · have I := inv col Δ n
    by_cases hd : (verdicts (guesser K col) Δ n).count true < d
    · rw [show (guesser K col (verdicts (guesser K col) Δ n)).altered = {col ⟨_, hd⟩} from dif_pos hd,
        card_singleton] at h2
      have e := (I.early hd).2
      rw [(passes_early col Δ hd).1 h3, ← sum_range_succ,
        show (verdicts (guesser K col) Δ n).count true + 1 = d by omega] at e
      omega
    · rwa [I.late (not_lt.1 hd)] at h1
  · have hd := (time_iff col Δ _).1 le_rfl
    have I := inv col Δ (∑ i, ((Δ (col i) : ℕ) + 1))
    have e := passes_late col Δ hd fun i hi => I.done i (by omega) hi
    exact ⟨_, by rwa [I.late hd], by rw [e.1, card_map, card_univ, Fintype.card_fin], e.2⟩

end

theorem avg_columns {Col : Type} [Fintype Col] {K d : ℕ} (hK : 1 ≤ K) (col : Fin d ↪ Col) (f : (Fin d → Fin K) → ℝ) :
    Oracle.avg (fun Δ : Col → Fin K => f fun i => Δ (col i)) = Oracle.avg f := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [Oracle.avg_extend col.injective]
  simp only [col.injective.extend_apply]
  exact Oracle.avg_const _

theorem card_sum_le {K : ℕ} (d f : ℕ) (hf : f < K) :
    (univ.filter fun x : Fin d → Fin K => ∑ i, (x i : ℕ) ≤ f).card = (f + d).choose d := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [card_filter, ← (Fin.consEquiv fun _ => Fin K).sum_comp, Fintype.sum_prod_type]
    have : ∀ a : Fin K, ∑ x : Fin d → Fin K, (if ∑ i, ((Fin.consEquiv fun _ => Fin K) (a, x) i : ℕ) ≤ f then 1 else 0) =
        if (a : ℕ) ≤ f then (f - a + d).choose d else 0 := fun a => by
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      split_ifs with ha
      · rw [← ih (f - a) (by omega), card_filter]
        exact sum_congr rfl fun x _ => if_congr (by omega) rfl rfl
      · exact sum_eq_zero fun x _ => if_neg (by omega)
    rw [sum_congr rfl fun a _ => this a, Fin.sum_univ_eq_sum_range (fun a => if a ≤ f then (f - a + d).choose d else 0) K,
      ← sum_filter, show (range K).filter (· ≤ f) = range (f + 1) from by ext a; simp; omega,
      sum_range_reflect' f d]
where
  sum_range_reflect' (f d : ℕ) : ∑ a ∈ range (f + 1), (f - a + d).choose d = (f + (d + 1)).choose (d + 1) := by
    induction f with
    | zero => simp
    | succ f ih =>
      rw [sum_range_succ', sum_congr rfl fun a _ => by rw [Nat.add_sub_add_right], ih, Nat.sub_zero,
        show f + 1 + (d + 1) = (f + 1 + d) + 1 by omega, Nat.choose_succ_succ', show f + (d + 1) = f + 1 + d by omega]
      ring

theorem noMarkClaim : NoMarkClaim := by
  intro Col _ K d col hK τ
  refine ⟨?_, fun Δ n => ⟨time_iff col Δ n, fun h => ?_⟩⟩
  · have one : ∀ i : Fin d, Oracle.avg (fun x : Fin d → Fin K => ((x i : ℕ) : ℝ) + 1) = (K + 1) / 2 := fun i => by
      have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      rw [Oracle.avg_update i]
      simp only [Function.update_self]
      rw [Oracle.avg_const, Oracle.avg, Fin.sum_univ_eq_sum_range (fun a => (a : ℝ) + 1) K, Fintype.card_fin,
        div_eq_iff (by positivity)]
      generalize K = n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    refine ((congrArg Oracle.avg (funext fun Δ => ?_)).trans
      (avg_columns hK col fun x => ∑ i, (((x i : ℕ) : ℝ) + 1))).trans ?_
    · simp [τ]
    · rw [Oracle.avg_sum, sum_congr rfl fun i _ => one i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  · have hd := (time_iff col Δ n).1 h
    have I := inv col Δ n
    exact ⟨fun i => (I.done i (by omega) i.2).trans (dif_pos i.2), passes_late col Δ hd fun i hi => I.done i (by omega) hi⟩

theorem chance_eq_avg {α : Type} [Fintype α] (E : α → Prop) : chance E = Oracle.avg fun x => Oracle.ind (E x) := by
  simp only [chance, Oracle.avg, Oracle.ind, sum_boole]

theorem stopClaim : StopClaim := by
  intro Col _ K d F hK hF
  refine ⟨fun σ Δ => inAll_of_atOnce σ d Δ, fun σ => chance_inAll_le σ d hK hF, fun hFK col => ?_⟩
  rw [chance_eq_avg, show (fun Δ => Oracle.ind (PassesAtOnce (guesser K col) Δ d F)) =
      fun Δ : Col → Fin K => Oracle.ind (∑ i, (Δ (col i) : ℕ) ≤ F - 1) from
      funext fun Δ => Oracle.ind_congr ((atOnce_iff col Δ F).trans (by omega)),
    avg_columns hK col fun x => Oracle.ind (∑ i, (x i : ℕ) ≤ F - 1), ← chance_eq_avg, chance, best,
    ← card_sum_le d (F - 1) (by omega : F - 1 < K), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  congr

theorem lt_of_sq {x : ℝ} {e : ℝ} {n : ℤ} (he : e * 2 = n) (hx : 0 ≤ x) :
    ((2 : ℝ) ^ e < x ↔ (2 : ℝ) ^ n < x ^ 2) ∧ (x < (2 : ℝ) ^ e ↔ x ^ 2 < (2 : ℝ) ^ n) := by
  have h0 : (0 : ℝ) ≤ 2 ^ e := by positivity
  have : ((2 : ℝ) ^ e) ^ 2 = 2 ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]
    congr 1
  rw [← this]
  exact ⟨(pow_lt_pow_iff_left₀ h0 hx two_ne_zero).symm, (pow_lt_pow_iff_left₀ hx h0 two_ne_zero).symm⟩

theorem markFigures : MarkFigures := by
  have c1 : best (2 ^ 11) 9 1 = 1 / 2 ^ 99 := by norm_num [best]
  have c2 : best (2 ^ 11) 9 16 = 1307504 / 2 ^ 99 := by
    rw [best, show Nat.choose (16 - 1 + 9) 9 = 1307504 by decide +kernel]; norm_num
  have c3 : best (2 ^ 11) 9 1024 = 3533154835807421260800 / 2 ^ 99 := by
    rw [best, show Nat.choose (1024 - 1 + 9) 9 = 3533154835807421260800 by
      rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel]
    norm_num
  rw [MarkFigures, c1, c2, c3]
  refine ⟨by norm_num, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg (by norm_num), show (99 : ℝ) = (99 : ℕ) by norm_num, Real.rpow_natCast, one_div]
  · exact (lt_of_sq (n := -159) (by norm_num) (by positivity)).1.2 (by norm_num)
  · exact (lt_of_sq (n := -157) (by norm_num) (by positivity)).2.2 (by norm_num)
  · exact (lt_of_sq (n := -55) (by norm_num) (by positivity)).1.2 (by norm_num)
  · exact (lt_of_sq (n := -53) (by norm_num) (by positivity)).2.2 (by norm_num)
  · rw [Real.rpow_neg (by norm_num), show (95 : ℝ) = (95 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  · exact (lt_of_sq (n := -159) (by norm_num) (by positivity)).1.2 (by norm_num)
  · exact (lt_of_sq (n := -157) (by norm_num) (by positivity)).2.2 (by norm_num)

end LowerBounds.CoinStores

end
