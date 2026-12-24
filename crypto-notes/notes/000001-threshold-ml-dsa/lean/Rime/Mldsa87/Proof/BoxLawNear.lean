import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxLawCompare
import Rime.Mldsa87.Proof.BoxLawRank
import Rime.Proof.Functions
open Rime.Mldsa87.Constants
noncomputable section
namespace Rime
namespace Mldsa87
namespace Box
namespace Law
open Classical Finset Function Shared.Games Common Filter Topology
open Rime.Core (xp xp_mono)
open Rime.Mldsa87.Constants (wide onCoset centre gaussAt flagLaw)
open Rime.Constants (coin)
open scoped ENNReal
variable {ρ : Row} {A : Mat} {b : ℝ}
theorem V_ge (h : ρ.Fine) : (72 : ℝ) ≤ ρ.V := by have := h.2.1.1; exact_mod_cast (by omega : 72 ≤ ρ.V)
theorem at_good {P} (F : Constants.Each P) (h : ρ.Fine) (hA : Both ρ A) : P A √(32 * ρ.V / 2) √(ρ.V / 2) (.ofReal Box.near) := by
  have := V_ge h
  exact F A _ _ _ hA.1.1 (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)) near_facts.2.2.1 near_facts.2.2.2
theorem widths (h : ρ.Fine) : 2 * √(32 * (ρ.V : ℝ) / 2) ^ 2 = 32 * ρ.V ∧ 2 * √((ρ.V : ℝ) / 2) ^ 2 = ρ.V := by
  have := V_ge h
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; constructor <;> ring
theorem under_member (F : Claims) (h : ρ.Fine) (hA : Both ρ A) {Y} (hY : ∃ v, Y v) :
    Under (.ofReal Box.near) (member ρ .real A Y 0) (member ρ .near A Y 0) := fun x => by
  have v := V_ge h; have w := widths h
  have := (at_good F.2.2.2.2.2.1 h hA ((1 : ℕ) * (32 * ρ.V)) ((1 : ℕ) * ρ.V) 0 (by push_cast; linarith) (by push_cast; linarith)
    (free ρ) (univ.filter Y) (filter_some hY) x).1
  simp only [mem_filter, mem_univ, true_and] at this
  rw [member, member, if_pos rfl, if_neg nofun, given_unif hY]; exact this
theorem map_pair {α β γ : Type} (p : PMF α) (q : PMF β) (f : α × β → γ) :
    (p.bind fun x => q.map (x, ·)).map f = q.bind fun g => p.map fun x => f (x, g) := pmf_ext fun G => by
  simp only [mean_map, mean_bind]; exact mean_comm ..
theorem under_image (F : Claims) (h : ρ.Fine) (hA : Both ρ A) : Under (.ofReal Box.near) (imageLaw ρ .real A) (imageLaw ρ .near A) := by
  have v := V_ge h; have w := widths h
  have u : Under (.ofReal Box.near) ((wide 1 ρ.V 0).map (image A)) (unif (Vec 8 Fq)) := Under.of
    (at_good F.2.2.2.1 h hA ((1 : ℕ) * (32 * ρ.V)) ((1 : ℕ) * ρ.V) 0 (by push_cast; linarith) (by push_cast; linarith))
  have e₁ : imageLaw ρ .real A = (free ρ).bind fun g => ((wide 1 ρ.V 0).map (image A)).map (· + image A g) := by
    refine (if_pos rfl).trans ((map_pair _ _ _).trans ?_)
    exact congrArg _ (funext fun g => (congrArg (PMF.map · _) (funext fun x => Constants.image_add A x g)).trans (PMF.map_comp (image A) _ (· + image A g)).symm)
  have e₂ : imageLaw ρ .near A = (free ρ).bind fun g => (unif (Vec 8 Fq)).map (· + image A g) := by
    refine (if_neg nofun).trans ((PMF.bind_const (free ρ) (unif _)).symm.trans ?_)
    exact congrArg _ (funext fun g => (unif_map_equiv (Equiv.addRight (image A g))).symm)
  rw [e₁, e₂]; simpa only [one_mul] using (Under.refl (free ρ)).bind fun g => u.map (· + image A g)
theorem pow_moment {α : Type} {p q : PMF α} (hb : 1 < b) {x : ℝ} (hx : 1 ≤ x) {h k : ℕ} (l : h ≤ k) (u : Under (.ofReal x ^ h) p q) :
    Hop.moment b p q 1 ≤ xp (k * (b * Real.log x)) := by
  rw [← ENNReal.ofReal_pow (by linarith)] at u
  refine (u.moment hb (one_le_pow₀ hx)).trans (xp_mono ?_)
  have := mul_nonneg (by linarith : 0 ≤ b) (Real.log_nonneg hx)
  rw [Real.log_pow, mul_left_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) this
theorem charges_near (F : Claims) (h : ρ.Fine) (z : ℕ) (hb : 1 < b) : Charges ρ z .real .near b (b * Real.log Box.near)
    (b * Real.log Box.near) (ρ.honest z * (b * Real.log Box.near)) := by
  have e := near_facts.1
  have p := mul_nonneg (by linarith : 0 ≤ b) (Real.log_nonneg e)
  refine ⟨hb, ⟨p, p, le_rfl⟩, fun A hA => (under_image F h hA).moment hb e, fun A c N Y hA _ _ hY => ?_,
    fun A c H N Y i hA _ _ l _ hi hY hw => plan_of_rank hb (pow_moment hb e l ?_)⟩
  · exact Under.moment hb e (((under_member F h hA hY).bind fun _ => Under.refl _).mono (mul_one _).le)
  · rw [planR, planR, if_pos (.inl rfl), if_pos (.inr rfl)]
    refine (mul_one (ENNReal.ofReal Box.near ^ #H)).symm ▸ (Under.each fun r => under_member F h hA ?_).bind fun _ => Under.refl _
    by_cases k : seat H r = i
    · exact k ▸ hY
    · obtain ⟨w, u⟩ := hw _ (seat_mem H r) k; exact ⟨w, by rw [u]⟩
theorem le_of_orders {p c q : ℝ} (h : ∀ b : ℝ, 1 < b → p ≤ c * q ^ (1 - 1 / b)) : p ≤ c * q := by
  have t : Tendsto (fun b : ℝ => 1 - 1 / b) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have u := ((Real.continuousAt_const_rpow' (a := q) (b := 1) one_ne_zero).tendsto.comp t).const_mul c
  rw [Real.rpow_one] at u
  exact ge_of_tendsto u ((eventually_gt_atTop 1).mono h)
end Law
theorem images (G : Given) : Images := fun ρ W C' _ _ _ O B h _ _ _ => by
  refine Law.le_of_orders fun b hb => (Law.compare C' O G.tools (Law.charges_near G.fig h _ hb) B).trans (le_of_eq ?_)
  have he : 0 < near := one_pos.trans_le Law.near_facts.1
  congr 1
  rw [spread, ← Real.exp_log (pow_pos he _), Real.log_pow]
  congr 1; push_cast; field_simp
end Box
end Mldsa87
end Rime
