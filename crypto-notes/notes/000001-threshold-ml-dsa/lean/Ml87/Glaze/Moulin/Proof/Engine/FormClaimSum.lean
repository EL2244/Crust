import Ml87.Glaze.Moulin.Proof.Engine.FactsMaps
import Ml87.Glaze.Moulin.Proof.Engine.FormAlgRing
-- A copy of `Moulin.Proof.Engine.FormClaimSum`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
namespace Claim
variable {G : Setup}

theorem pos_const {M : ℕ} (A u : O) (ln K : ℤ) (h : co A 0 + ln ≡ K [ZMOD M]) :
    pos M (A + (u + ((ln - co u 0 : ℤ) : O))) = pos M (pos M (A + u) + ((K - co (pos M (A + u)) 0 : ℤ) : O)) := by
  refine pos_congr ((cong_iff _ _ _).2 fun i => ?_)
  have hp := (cong_iff _ _ _).1 (cong_pos M (A + u)) i
  simp only [co_add, co_intCast] at hp ⊢
  split_ifs with hi
  · subst hi
    calc co A 0 + (co u 0 + (ln - co u 0)) = co A 0 + ln := by ring
      _ ≡ K [ZMOD M] := h
      _ = co (pos M (A + u)) 0 + (K - co (pos M (A + u)) 0) := by ring
  · simpa only [add_zero] using hp.symm
theorem sum_co_poly128 (φ : ℕ → ℤ) (v : ℕ → ℤ) :
    ∑ n ∈ range 16384, φ n * co (poly 128 v) n = ∑ e ∈ range 128, φ (128 * e) * v e := by
  simp only [co_poly, mul_ite, mul_zero]
  rw [← sum_filter]
  have hs : (range 16384).filter (fun n => 128 ∣ n ∧ n / 128 < 16384 / 128) = (range 128).image (128 * ·) := by
    ext n
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨-, ⟨e, rfl⟩, h2⟩
      exact ⟨e, by omega, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨by omega, ⟨e, rfl⟩, by omega⟩
  rw [hs, sum_image fun a _ b _ h => by simpa using h]
  exact sum_congr rfl fun e _ => by rw [Nat.mul_div_cancel_left e (by norm_num)]
attribute [local irreducible] co poly lift fold uncell cell onCo strand pos
theorem co_bridge (D : Scene G) (c : Fin 36) (hc : c.val < 12) (ym : Fin 3 → Fin 256 → ℤ) (v : Slot G → O) (sk : O)
    (lk : Fin 1 → O) : co (D.Ξ c (six ym) v sk lk) 0 = ∑ r : Fin 256, D.η c r * nth (ym + D.proj v) (c.val / 4) r := by
  have hi : c.val / 4 < 3 := by omega
  rw [Scene.Ξ, if_pos hc, co_add, co_sum, co_sum, nth_lt _ hi]
  simp only [co_lift_zero, six, sum_co_poly128, Pi.add_apply, mul_add, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · have e (i : Fin 3) : ∑ r : Fin 256, D.η c r * ym i r =
        ∑ e ∈ range 128, D.η c e * nth (ym i) e + ∑ e ∈ range 128, D.η c (128 + e) * nth (ym i) (128 + e) := by
      rw [← sum_range_add (fun r => D.η c r * nth (ym i) r) 128 128, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun r _ => by rw [nth_lt _ r.2]
    rw [e, sum_filter, Fin.sum_univ_six]
    generalize c.val / 4 = i at hi
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 128)]
    interval_cases i <;> simp [nth_lt ym (by norm_num : 0 < 3), nth_lt ym (by norm_num : 1 < 3), nth_lt ym (by norm_num : 2 < 3)]
  · simp only [Scene.proj, mul_sum, sum_mul]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun n _ => mul_assoc _ _ _
theorem co_weigh_congr {N : ℕ} (D : Scene G) (l d : ℕ) {J J' : Fin 192 → O} {ph ph' : Fin 176 → O}
    (hJ : ∀ p ∈ D.pairs, Cong N (J p) (J' p)) (hph : ∀ k ∈ D.cts, Cong N (ph k) (ph' k)) :
    co (D.weigh l d J ph) 0 ≡ co (D.weigh l d J' ph') 0 [ZMOD N] := by
  have h {x y : O} (h : Cong N x y) : co (fold x) 0 ≡ co (fold y) 0 [ZMOD N] := by
    rw [co_fold_zero, co_fold_zero]
    exact (cong_iff _ _ _).1 h 0
  refine h ((Cong.sum _ fun p hp => (Cong.refl _ _).dot (hJ p hp)).add ?_)
  split_ifs
  · exact Cong.sum _ fun k hk => (Cong.refl _ _).dot (hph k hk)
  · exact Cong.refl _ _
theorem on_split (f : Form) (σ : Var → Fq) : f.on σ = ∑ k, ∑ c, f.1 (.inl (k, c)) * σ (.inl (k, c)) +
    ∑ p, ∑ c, f.1 (.inr (p, c)) * σ (.inr (p, c)) := by
  rw [Form.on, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Fintype.sum_prod_type _) (Fintype.sum_prod_type _)
theorem lane_on {D : Scene G} (hl : Lanes D) (l : Fin 3) {σ : Var → Fq} {J : Fin 192 → O} {ph : Fin 176 → O}
    (hph : ∀ k ∈ D.cts, ∀ c, σ (.inl (k, c)) = cell (ph k) c) (hJ : ∀ p ∈ D.pairs, ∀ c, σ (.inr (p, c)) = cell (J p) c) :
    (D.lane l).1.on σ = ∑ d ∈ range 8, 45 ^ d * (co (D.weigh l d J ph) 0 : Fq) := by
  have e := const_weigh D l J ph
  rw [nth_lt _ l.2, Int.cast_sum] at e
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at e
  rw [e, on_split, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← sum_subset (subset_univ D.pairs) fun p _ hp => sum_eq_zero fun c _ => ?_]
    · exact sum_congr rfl fun p hp => sum_congr rfl fun c _ => by rw [hJ p hp]
    · exact mul_eq_zero_of_left (by_contra fun h => hp (mem_filter.2 ⟨mem_univ _, hl l (.inr (p, c)) h⟩)) _
  · rw [← sum_subset (subset_univ D.cts) fun k _ hk => sum_eq_zero fun c _ => ?_]
    · exact sum_congr rfl fun k hk => sum_congr rfl fun c _ => by rw [hph k hk]
    · exact mul_eq_zero_of_left (by_contra fun h => hk (mem_filter.2 ⟨mem_univ _, hl l (.inl (k, c)) h⟩)) _
theorem moved_add (f s : Fin 8 → ℤ) : moved (f + s) (∑ d : Fin 8, 45 ^ d.val * (s d : Fq)) = moved f 0 + s := by
  funext d
  have e : (∑ d : Fin 8, 45 ^ d.val * (s d : Fq)) - ∑ d : Fin 8, 45 ^ d.val * ((f + s) d : Fq) =
      0 - ∑ d : Fin 8, 45 ^ d.val * (f d : Fq) := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]; ring
  rw [moved, e, Pi.add_apply (moved f 0), moved, Pi.add_apply f]; ring
end Claim
end Moulin.Engine.Hiding
