import Refine.MoulinCore.Proof.Shamir.Read
import Refine.MoulinCore.Proof.Shamir.SpecDivide
import Refine.MoulinCore.Proof.Shamir.SpecOpen
import Refine.MoulinCore.Proof.Shamir.SpecSymbols
import Refine.MoulinCore.Statement.Shamir
import Refine.MoulinCore.Statement.Standard
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin Finset
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

theorem getD_flat {K : Type} [Zero K] (n w : ℕ) (f : ℕ → ℕ → K) {g r : ℕ} (hg : g < n) (hr : r < w) :
    ((List.range n).flatMap fun g => (List.range w).map (f g)).getD (w * g + r) 0 = f g r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have len : ((List.range n).flatMap fun g => (List.range w).map (f g)).length = w * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases c : g < n
    · rw [List.getD_append _ _ _ _ (by rw [len]; nlinarith), ih c]
    · obtain rfl : g = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [len]; omega), len, Nat.add_sub_cancel_left]
      simp [List.getD_eq_getElem?_getD, hr]

/-- A test of fit whose first w rows of weights give the coefficients opens the columns that fit. -/
theorem opened_of (L : Laws I m) {parties : Slice U8} {f w n : ℕ} {FL : FitL (ZMod m)} {F' : shamir.Fit F} (hF : FitIs L F' FL)
    (shape : FitShape FL (numL (parties.val.map (·.val))) f) (hw : FL.opens = w) (wf : w ≤ f + 1)
    (nodup : (numL (parties.val.map (·.val)) : List (ZMod m)).Nodup) {rows : Slice F} (good : Goods L rows.val)
    (hr : rows.val.length = n * parties.val.length) (small : rows.val.length < 2 ^ 32)
    (room : rows.val.length * (2 * parties.val.length) ≤ Usize.max) (few : parties.val.length ≤ 256)
    (coef : ∀ vs c, f + 1 ≤ vs.length → OnCurve (numL (parties.val.map (·.val))) vs f c → ∀ r < w,
      weighL (FL.weights.getD r []) (vs.take (f + 1)) = c r) :
    shamir.Fit.open I F' rows ⦃ o => Opened L (numL (parties.val.map (·.val))) (rows.val.map L.val) n f w o ⦄ := by
  letI := Keccak.standard
  have pl : (numL (parties.val.map (·.val)) : List (ZMod m)).length = parties.val.length := by simp [numL]
  have le := shape.le
  have np : F'.parties.val = parties.val.length := hF.1.trans (shape.parties.trans pl)
  have no : F'.opens.val = w := hF.2.1.trans hw
  have nw : F'.weights.val.length ≤ 2 * parties.val.length := by
    have a := congrArg List.length hF.2.2.1
    have b := shape.count
    rw [List.length_map] at a
    omega
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hr' : (rows.val.map L.val).length = n * (numL (parties.val.map (·.val)) : List (ZMod m)).length := by
    rw [List.length_map, pl, hr]
  refine spec_mono (points_Fit_open_spec L F' FL hF rows good (by omega) (by omega) (by omega)
    (by rw [np, hr, Nat.mul_div_cancel _ (by omega)]) small (le_trans (Nat.mul_le_mul_left _ nw) room)) ?_
  rintro o ⟨e, g⟩
  rw [open_eq] at e
  split at e
  · next fits =>
    obtain ⟨v, rfl, ev⟩ := Option.map_eq_some_iff.1 e
    rw [read_fst shape hr', hw] at ev
    refine ⟨g v rfl, by simpa [List.length_flatMap] using congrArg List.length ev, fun k hk => ?_⟩
    obtain ⟨c, hc⟩ := (read_none shape nodup hr').1 fits k hk
    refine ⟨c, hc, fun r lt => ?_⟩
    rw [ev, getD_flat n w _ hk lt]
    refine coef _ c ?_ hc r lt
    rw [colL, List.length_map, List.length_range, hr', Nat.mul_div_cancel_left _ (by omega)]; exact le
  · next unfit =>
    obtain rfl := Option.map_eq_none_iff.1 e
    rw [read_none shape nodup hr'] at unfit
    push Not at unfit
    exact unfit

/-- Distinct points that bytes give are at most 256. -/
theorem few_points {l : List U8} (h : (numL (l.map (·.val)) : List (ZMod m)).Nodup) : l.length ≤ 256 := by
  have a : (l.map (·.val)).Nodup := List.Nodup.of_map _ h
  have := List.Nodup.length_le_of_subset a (l₂ := List.range 256) fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (by scalar_tac)
  simpa using this

theorem sharing (L : Laws I m) : Sharing L := by
  letI := Keccak.standard
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine ⟨points_numbers_spec L, fun x count h _ => points_powers_spec L x h count, fun ps x a b => points_lagrange_spec L ps a x b,
    fun rows length weights out a h1 h2 h3 h4 h5 => spec_mono (points_mix_spec L rows length weights out a h1 h2 h3 (by omega)
      (by omega) h5) fun _ h => h.2, fun count degree h => points_groups_spec count degree h, points_symbols_spec L,
    fun parties degree rows n lt nodup good hr small room => ⟨?_, ?_⟩⟩
  all_goals have few := few_points nodup
  all_goals have pl : (numL (parties.val.map (·.val)) : List (ZMod m)).length = parties.val.length := by simp [numL]
  · refine spec_bind (points_Fit_at_zero_spec L parties degree lt) fun F' hF => opened_of (w := 1) L hF
      (fitShape_new _ _ _ (by simpa using lt)) rfl (by omega) nodup good hr small room few fun vs c hv hc r hr => ?_
    obtain rfl : r = 0 := by omega
    rw [← weighL_zero_of_curve nodup (by omega) hv fun j hj => hc j (by omega), ← numL_take]
    rfl
  · have cl : (coefL (numL ((parties.val.map (·.val)).take (degree.val + 1)) : List (ZMod m)) degree.val).length = degree.val + 1 := by
      simp [coefL]
    refine spec_bind (points_Fit_coefficients_spec L parties degree lt (by omega)) fun F' hF => opened_of L hF
      (fitShape_new _ _ _ (by simpa using lt)) cl le_rfl nodup good hr small room few fun vs c hv hc r hr => ?_
    rw [← weighL_coefL_of_curve nodup (by omega) hv (fun j hj => hc j (by omega)) (Nat.le_of_lt_succ hr), ← numL_take,
      FitL.coefficients, FitL.new, List.getD_append _ _ _ _ (by rw [cl]; exact hr)]
end Refine.MoulinCore
