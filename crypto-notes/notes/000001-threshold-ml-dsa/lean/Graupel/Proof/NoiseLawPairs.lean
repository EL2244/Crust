import Graupel.Statement.Circuit.NoiseBounds
noncomputable section
namespace Graupel.Proof.Noise.Law
open Classical Finset Graupel.Proof.Rows
open Graupel.RingOk (X zeta7 zeta11)

def bar (σ : Emb) : Emb := (starRingEnd ℂ).comp σ
theorem bar_bar (σ : Emb) : bar (bar σ) = σ := RingHom.ext fun _ => Complex.conj_conj _
theorem bar_injective : Function.Injective bar := Function.LeftInverse.injective bar_bar
theorem norm_bar (σ : Emb) (y : RingSk) : ‖bar σ y‖ = ‖σ y‖ := Complex.norm_conj _
theorem after_injective (h : Auto) : Function.Injective (after · h) := fun σ τ e => RingHom.ext fun y => by
  obtain ⟨x, rfl⟩ := h.surjective y; exact RingHom.congr_fun e x
theorem prim5 : IsPrimitiveRoot (unitRoot 5) 5 := unitRoot_prim (by norm_num)
theorem conj_root (k : ℕ) (hk : k ≤ 5) : (starRingEnd ℂ) (unitRoot 5 ^ k) = unitRoot 5 ^ (5 - k) := by
  rw [← Complex.inv_eq_conj (by rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one prim5.pow_eq_one (by norm_num), one_pow])]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.add_sub_cancel' hk, prim5.pow_eq_one])
theorem fifth (σ : Emb) : ∃ k, 0 < k ∧ k < 5 ∧ σ RingSk.zeta5 = unitRoot 5 ^ k := by
  obtain ⟨k, hk, e⟩ := prim5.eq_pow_of_pow_eq_one (ξ := σ RingSk.zeta5) (by rw [← map_pow, zeta5_prim.pow_eq_one, map_one])
  refine ⟨k, Nat.pos_of_ne_zero fun z => ?_, hk, e.symm⟩
  have := congrArg σ phi5
  simp only [map_add, map_pow, map_one, map_zero, ← e, z, pow_zero, one_pow] at this
  norm_num at this
theorem kept_iff {σ : Emb} {k : ℕ} (hk : k < 5) (e : σ RingSk.zeta5 = unitRoot 5 ^ k) : Kept σ ↔ k = 1 ∨ k = 2 := by
  rw [Kept, e]
  exact or_congr ⟨fun h => prim5.pow_inj hk (by norm_num) (h.trans (pow_one _).symm), fun h => by rw [h, pow_one]⟩
    ⟨fun h => prim5.pow_inj hk (by norm_num) h, fun h => by rw [h]⟩
theorem kept_bar (σ : Emb) : Kept (bar σ) ↔ ¬Kept σ := by
  obtain ⟨k, h0, h5, e⟩ := fifth σ
  rw [kept_iff h5 e, kept_iff (σ := bar σ) (k := 5 - k) (by omega) ((congrArg (starRingEnd ℂ) e).trans (conj_root k h5.le))]
  omega

theorem sum_le_of_inj {s t : Finset Emb} (g : Emb → Emb) (inj : Set.InjOn g s) (into : ∀ σ ∈ s, g σ ∈ t) {u v : Emb → ℝ}
    (e : ∀ σ ∈ s, u σ = v (g σ)) (pos : ∀ τ, 0 ≤ v τ) : ∑ σ ∈ s, u σ ≤ ∑ τ ∈ t, v τ := by
  rw [sum_congr rfl e, ← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 into) fun _ _ _ => pos _
theorem all_le (S : RingSk) : ∑ σ : Emb, ‖σ S‖ ^ 2 ≤ 2 * ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 := by
  rw [← sum_filter_add_sum_filter_not univ Kept, two_mul]
  exact add_le_add le_rfl (sum_le_of_inj bar bar_injective.injOn (fun σ h => by simpa [kept_bar] using h)
    (fun σ _ => by rw [norm_bar]) fun _ => sq_nonneg _)
theorem all_moved (h : Auto) (S : RingSk) : ∑ σ : Emb, ‖σ (h S)‖ ^ 2 ≤ ∑ σ : Emb, ‖σ S‖ ^ 2 :=
  sum_le_of_inj (after · h) (after_injective h).injOn (fun _ _ => mem_univ _) (fun _ _ => rfl) fun _ => sq_nonneg _
theorem kept_moved (h : Auto) (S : RingSk) : ∑ σ : Emb with Kept σ, ‖σ (h S)‖ ^ 2 ≤ ∑ σ : Emb with Kept σ, ‖σ S‖ ^ 2 := by
  refine sum_le_of_inj (fun σ => if Kept (after σ h) then after σ h else bar (after σ h)) (fun σ hσ τ hτ e => ?_)
    (fun σ _ => ?_) (fun σ _ => ?_) fun _ => sq_nonneg _
  · have kσ : Kept σ := by simpa using hσ
    have kτ : Kept τ := by simpa using hτ
    dsimp only at e
    split_ifs at e
    · exact after_injective h e
    · exact absurd kτ ((kept_bar τ).1 (after_injective h (a₂ := bar τ) e ▸ kσ))
    · exact absurd kσ ((kept_bar σ).1 (after_injective h (a₂ := bar σ) e.symm ▸ kτ))
    · exact after_injective h (bar_injective e)
  · split_ifs with k
    · simpa using k
    · simpa [kept_bar] using k
  · split_ifs
    · rfl
    · rw [norm_bar]; rfl
theorem moved_pow (h : Auto) {y : RingSk} {n : ℕ} [NeZero n] (p : IsPrimitiveRoot y n) : ∃ i, h y = y ^ i :=
  let ⟨i, _, e⟩ := p.eq_pow_of_pow_eq_one (ξ := h y) (by rw [← map_pow, p.pow_eq_one, map_one]); ⟨i, e.symm⟩
theorem odd_moved (h : Auto) {σ τ : Emb} (e : odd τ = odd σ) : odd (after τ h) = odd (after σ h) := by
  obtain ⟨a, ha⟩ := moved_pow h zeta5_prim
  obtain ⟨b, hb⟩ := moved_pow h (RingOk.zeta7_prim.map_of_injective up_injective)
  obtain ⟨c, hc⟩ := moved_pow h (RingOk.zeta11_prim.map_of_injective up_injective)
  simp only [odd, Prod.mk.injEq] at e
  change (τ (h _), τ (h _), τ (h _)) = (σ (h _), σ (h _), σ (h _))
  simp only [ha, hb, hc, map_pow, e.1, e.2.1, e.2.2]
theorem Inside.moved {S : RingSk} (hS : Inside S) (h : Auto) : Inside (h S) :=
  ⟨fun σ => hS.1 (after σ h), fun σ => (sum_le_of_inj (after · h) (after_injective h).injOn
    (fun τ hτ => by simpa using odd_moved h (by simpa using hτ)) (fun _ _ => rfl) fun _ => sq_nonneg _).trans (hS.2.1 (after σ h)),
    (kept_moved h S).trans hS.2.2⟩
theorem all_inside {S : RingSk} (hS : Inside S) : ∑ σ : Emb, ‖σ S‖ ^ 2 ≤ 2 * etot :=
  (all_le S).trans (mul_le_mul_of_nonneg_left hS.2.2 (by norm_num))
end Graupel.Proof.Noise.Law
