import Refine.GlazeProof.Proof.SoundIntegers
import Refine.GlazeProof.Proof.SoundColumns
import Glaze.Proof.OneView
/-! # What the relation gives -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Classical

theorem integers : Integers := fun s w hw hB hm =>
  have h := eqs_of hm
  ⟨(h.shell hw).1, (h.shell hw).2.1, h.dir_le, h.norm_le, h.kappa0, h.kappa, (h.pad hw).2.2, (h.pad hw).2.1, integers_of s w hw hB h,
    fun j hj => (h.link j hj).symm⟩

/-- The relation of the forced radius on one witness. -/
theorem forced_on (s : Input) (w : Place → F) (h : ℤ) (S B : ℝ) (top : ℕ) (hw : WellFormed s) (hB : Bounded s) (hm : Meets s w)
    (hh : s.halfB2 = h) (hS : S * s.m0 * Real.log 2 = 6 * 9 ^ 6) (ht : ∀ x ∈ s.high, x ≤ top) :
    let len := √(∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2)
    let β := len / 2 ^ 12
    let ξ := -(inner s w : ℝ) / (S * 2 ^ 14 * len)
    let lo : ℝ := s.low.getD (shellOf s w) 0 / 2 ^ 10
    let hi : ℝ := s.high.getD (shellOf s w) 0 / 2 ^ 10
    β ≤ 4101 / 4096 ∧ ∃ (z : ℤ) (ρ : ℝ), s.sent - w (tail 2) = z ∧ lo ≤ ρ ∧ ρ ≤ hi ∧
      |Glaze.unit * z + B ^ 2 / 2 - β * ρ * ξ| ≤ tolerance S B top h := by
  intro len β ξ lo hi
  unfold tolerance
  set u := Glaze.unit with hu
  have top' : s.high.getD (shellOf s w) 0 ≤ top := by
    rcases Nat.lt_or_ge (shellOf s w) s.high.length with c | c
    · rw [List.getD_eq_getElem _ _ c]; exact ht _ (List.getElem_mem c)
    · rw [List.getD_eq_default _ _ c]; exact Nat.zero_le _
  obtain ⟨-, -, -, hn, -, -, -, -, ⟨ρ, n1, n0, rest, h1, h2, h3, -, h4, h5, h6⟩, -⟩ := integers s w hw hB hm
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have m0 : (0 : ℝ) ≤ s.m0 := Nat.cast_nonneg _
  have hSm : 0 < S * s.m0 := (mul_pos_iff_of_pos_right l2).1 (by rw [hS]; norm_num)
  have S0 : 0 < S := by
    by_contra c
    exact absurd hSm (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) m0))
  have u0 : 0 ≤ u := by rw [hu]; unfold Glaze.unit; positivity
  have um : u * s.m0 = 9 ^ 6 / (S * 2 ^ 36) := by
    rw [hu]; unfold Glaze.unit
    field_simp
    linear_combination hS
  have len0 : 0 ≤ len := Real.sqrt_nonneg _
  have βξ : β * ξ = -(inner s w : ℝ) / (S * 2 ^ 26) := by
    rcases len0.eq_or_lt with z | z
    · have a : ∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2 = 0 :=
        le_antisymm (Real.sqrt_eq_zero'.1 z.symm) (sum_nonneg fun _ _ => sq_nonneg _)
      have a' : ∀ t ∈ range 257, dirOf w t = 0 := fun t ht => by
        have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 a t ht
        exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 this
      have : inner s w = 0 := sum_eq_zero fun t _ => by
        rw [rotate, sum_eq_zero fun i hi => by rw [a' i hi, mul_zero], mul_zero]
      simp [β, ← z, this]
    · unfold β ξ
      field_simp
  have ρ0 : (0 : ℝ) ≤ ρ := by exact_mod_cast (Int.natCast_nonneg _).trans h1
  refine ⟨?_, -h - s.m0 * ρ * n1 + rest, ρ / 2 ^ 10, ?_, ?_, ?_, ?_⟩
  · have : len ≤ 4101 := by
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      exact_mod_cast hn
    unfold β
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  · rw [h6, hh]; push_cast; ring
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h1) (by norm_num)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num)
  · have e : u * ((-h - s.m0 * ρ * n1 + rest : ℤ) : ℝ) + B ^ 2 / 2 - β * (ρ / 2 ^ 10) * ξ =
        u * rest + ρ / 2 ^ 10 * n0 / (2 ^ 26 * S) + (B ^ 2 / 2 - u * h) := by
      have e1 : β * (ρ / 2 ^ 10) * ξ = ρ / 2 ^ 10 * (β * ξ) := by ring
      have e2 : u * (s.m0 * ρ * n1) = 9 ^ 6 / (S * 2 ^ 36) * ρ * n1 := by rw [← um]; ring
      rw [e1, βξ, h3]
      push_cast
      rw [mul_add, mul_sub, e2]
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
    · rw [abs_mul, abs_of_nonneg u0]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h5) u0
    · rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ / 2 ^ 10), abs_of_pos (by positivity : 0 < 2 ^ 26 * S)]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ (by exact_mod_cast h4) (abs_nonneg _) (by positivity)) (by positivity)
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2.trans (Int.ofNat_le.2 top')) (by norm_num)

theorem cosine_le (s : Input) (w : Place → F) (S : ℝ) (hw : WellFormed s) (hB : Bounded s) (hm : Meets s w)
    (hS : S * s.m0 * Real.log 2 = 6 * 9 ^ 6) :
    |-(inner s w : ℝ) / (S * 2 ^ 14 * √(∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2))| ≤ 1.02 * (s.b / S) := by
  have hSm : 0 < S * s.m0 := (mul_pos_iff_of_pos_right (Real.log_pos one_lt_two)).1 (by rw [hS]; norm_num)
  have S0 : 0 < S := by
    by_contra c
    exact absurd hSm (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) (Nat.cast_nonneg _)))
  have cs : (inner s w : ℝ) ^ 2 ≤ (∑ t ∈ range 257, padded s w t ^ 2 : ℤ) * (∑ t ∈ range 257, rotate s (dirOf w) t ^ 2 : ℤ) := by
    exact_mod_cast sum_mul_sq_le_sq_mul_sq (range 257) (padded s w) (rotate s (dirOf w))
  have k : ((∑ t ∈ range 257, padded s w t ^ 2 : ℤ) : ℝ) ≤ (s.b : ℝ) ^ 2 := by exact_mod_cast (integers s w hw hB hm).2.2.2.2.2.2.1
  have f : 10 ^ 4 * ((∑ t ∈ range 257, rotate s (dirOf w) t ^ 2 : ℤ) : ℝ) ≤ 102 ^ 2 * 2 ^ 28 * ∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2 := by
    exact_mod_cast hB.1 (dirOf w)
  have f0 : (0 : ℝ) ≤ (∑ t ∈ range 257, rotate s (dirOf w) t ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have a0 : 0 ≤ ∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have sq := Real.sq_sqrt a0
  have l0 := Real.sqrt_nonneg (∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2)
  generalize √(∑ t ∈ range 257, (dirOf w t : ℝ) ^ 2) = len at *
  rcases l0.eq_or_lt with z | z
  · rw [← z, mul_zero, div_zero, abs_zero]; positivity
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < S * 2 ^ 14 * len), div_le_iff₀ (by positivity),
    show 1.02 * (s.b / S) * (S * 2 ^ 14 * len) = 1.02 * s.b * 2 ^ 14 * len by field_simp]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  have := mul_le_mul_of_nonneg_right k f0
  have := mul_le_mul_of_nonneg_left f (sq_nonneg (s.b : ℝ))
  rw [← sq] at this
  nlinarith

section Rows
variable {w C : Place → F} (e : ∀ p : Place, p.1 < 102 → w p = C p) (s : Input)
include e
theorem dirOf_congr {t : ℕ} (ht : t < 257) : dirOf w t = dirOf C t := sum_congr rfl fun k hk => by
  have := mem_range.1 hk
  rw [e _ (by show 0 + (272 * k + t) / 16 < 102; omega)]
theorem kappaOf_congr {m : ℕ} (hm : m < 256) : kappaOf w m = kappaOf C m := by
  simp only [kappaOf, Reading.kappa, one_plain]
  split_ifs
  · rw [e _ (by show 69 + m / 16 < 102; omega)]
  · rfl
  · rw [e _ (by show 69 + (256 - m) / 16 < 102; omega)]
theorem productOf_congr : productOf s w = productOf s C := funext fun t => sum_congr rfl fun m hm => by
  rw [kappaOf_congr e (mem_range.1 hm)]
theorem inner_congr : inner s w = inner s C := sum_congr rfl fun t _ => by
  have : rotate s (dirOf w) t = rotate s (dirOf C) t := sum_congr rfl fun i hi => by rw [dirOf_congr e (mem_range.1 hi)]
  rw [padded, padded, productOf_congr e s, this]
theorem shellOf_congr : shellOf s w = shellOf s C := by
  rw [shellOf, shellOf, e (tail 0) (by decide), e (tail 1) (by decide)]
end Rows

theorem forced : Forced := by
  intro s C S B top h ⟨hw, hB, hh, hS, hb, ht⟩
  unfold cosineOf lengthOf lowOf highOf
  refine ⟨by positivity, by positivity, fun θ ⟨w, e, hm⟩ => ?_⟩
  have := forced_on { s with sent := θ + C (tail 2) } w h S B top hw hB hm hh hS ht
  rw [inner_congr e, shellOf_congr e, sum_congr rfl fun t ht => by rw [dirOf_congr e (mem_range.1 ht)], e (tail 2) (by decide)]
    at this
  simp only [add_sub_cancel_right] at this
  have cos := cosine_le { s with sent := θ + C (tail 2) } w S hw hB hm hS
  rw [inner_congr e, sum_congr rfl fun t ht => by rw [dirOf_congr e (mem_range.1 ht)]] at cos
  rw [show ∀ x : ℝ, S * 2 ^ 26 * (x / 2 ^ 12) = S * 2 ^ 14 * x from fun x => by ring]
  exact ⟨this.1, hb ▸ cos, this.2⟩

theorem total : Total := fun n _ Pool Content K Label x i s C S B top h ht hc =>
  Glaze.Proof.provedTotal n F Pool Content K Label x i _ B _ (fun j => lengthOf (C j)) (fun j => lowOf (s j) (C j))
    (fun j => highOf (s j) (C j)) (fun j => cosineOf (s j) S (C j)) ht fun j hj =>
      have f := forced (s j) (C j) S B top h (hc j hj).1
      ⟨f.1, f.2.1, fun θ r => (f.2.2 θ ((hc j hj).2 θ r)).2.2⟩

theorem tight : Tight := by
  intro S B top h hS ht hB
  have l2 := Real.log_two_lt_d9
  have e1 : Glaze.unit * slack ≤ 361 / 10 ^ 5 := by
    rw [show slack = 2141450960 by decide, Glaze.unit]
    push_cast
    linarith
  have e2 : (top : ℝ) / 2 ^ 10 * half 6 / (2 ^ 26 * S) ≤ 4 / 10 ^ 5 := by
    have : (top : ℝ) ≤ 2 ^ 15 := by exact_mod_cast ht
    rw [half_vals.2.2.2.1, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  unfold tolerance
  linarith

theorem paired : Paired := fun s w hm =>
  ⟨s.sent - w (tail 2), ⟨w, fun _ _ => rfl, by rw [sub_add_cancel]; exact hm⟩, by ring,
    fun j hj => ((eqs_of hm).link j hj).symm⟩

theorem updates_off (l : List (Place × F)) (d : Place → F) (p : Place) (h : p ∉ l.map Prod.fst) :
    l.foldl (fun d x => Function.update d x.1 x.2) d p = d p := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, Function.update_of_ne h.1]
theorem updates_at (l : List (Place × F)) (d : Place → F) (h : (l.map Prod.fst).Nodup) :
    ∀ x ∈ l, l.foldl (fun d x => Function.update d x.1 x.2) d x.1 = x.2 := by
  induction l generalizing d with
  | nil => nofun
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.foldl_cons, updates_off _ _ _ h.1, Function.update_self]
    · exact ih _ h.2 x hx
theorem places_nodup : (leafPlaces ++ laterPlaces).Nodup := by
  have : List.IsChain (· < ·) ((leafPlaces ++ laterPlaces).map fun p => 16 * p.1 + p.2) := by decide +kernel
  exact List.Nodup.of_map _ ((List.isChain_iff_pairwise.1 this).imp fun h => ne_of_lt h)

theorem placed : Placed := by
  intro opened later h1 h2
  have e : (leafPlaces.zip opened ++ laterPlaces.zip later).map Prod.fst = leafPlaces ++ laterPlaces := by
    rw [List.map_append, List.map_fst_zip (by rw [h1]; decide +kernel), List.map_fst_zip (by rw [h2]; decide +kernel)]
  exact ⟨updates_at _ _ (e ▸ places_nodup), fun p hp => updates_off _ _ p (e ▸ hp), by decide +kernel, by decide +kernel⟩

theorem onColumns : OnColumns := onColumns'
theorem fewChallenges : FewChallenges := fewChallenges'
theorem fewRows : FewRows := by
  intro s w n μ h
  refine (Nat.card_le_card_of_injective (β := ∀ k : Fin n, {γ : Fin 762 → F // Combined s w (List.ofFn γ) (μ k)})
    (fun γ k => ⟨γ.1 k, γ.2 k⟩) fun a b e => Subtype.ext (funext fun k => congrArg Subtype.val (congrFun e k))).trans ?_
  rw [Nat.card_pi, pow_mul]
  exact (prod_le_pow_card _ _ _ fun k _ => fewChallenges s w (μ k) h).trans_eq (by simp)

end Refine.Glaze.Argument
