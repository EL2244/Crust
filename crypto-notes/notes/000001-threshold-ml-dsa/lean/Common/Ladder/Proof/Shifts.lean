import Common.Ladder.Proof.Room
import Common.Ladder.Proof.Samples
import Common.Ladder.Proof.Verify
import Common.Tools.Ring
import Common.Tools.Norm
/-! # One target for many keys -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {W : World} {N : ℕ}

/-- The first `j` keys are shifts of one uniform vector, and the others are uniform. -/
def shifted (δ : PMF Pair) (ok : Vec 6 Fq → Prop) (ω : ℕ) (B : ManyOnly W N) (j : ℕ) : ℝ :=
  W.env.Pr (W.matrix >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t =>
    sample (each N (upTo ((t + image a.2 ·) <$> δ) (unif _) j)) >>= forgesAny ok ω B a)
theorem shift_step (δ : PMF Pair) (ok) (ω : ℕ) (B : ManyOnly W N) (τ : Fin N) :
    W.mlwe δ (toShift δ ok ω B τ) = shifted δ ok ω B (τ + 1) - shifted δ ok ω B τ := by
  unfold World.mlwe lwe shifted
  congr 1 <;> refine Same.pr (Same.right _ fun a => (Same.sample_comm _ _ _).trans (Same.right _ fun t => ?_)) _
  · refine ((Same.sample_map δ (t + image a.2 ·) fun x => sample (each N fun i =>
      if i < τ then (t + image a.2 ·) <$> δ else if i = τ then pure x else unif _) >>= forgesAny ok ω B a).symm.trans
        (same_at _ _ _ τ _)).trans ?_
    rw [update_real]
  · refine ((Same.sample_map (unif _) (t + ·) fun x => sample (each N fun i =>
      if i < τ then (t + image a.2 ·) <$> δ else if i = τ then pure x else unif _) >>= forgesAny ok ω B a).symm.trans
        (same_at _ _ _ τ _)).trans ?_
    rw [pmf_map (t + ·), unif_add_left, update_ideal]
theorem shift_sum (δ : PMF Pair) (ok) (ω : ℕ) (B : ManyOnly W N) :
    ∑ τ, W.mlwe δ (toShift δ ok ω B τ) = shifted δ ok ω B N - shifted δ ok ω B 0 := by
  simp only [shift_step]; exact telescope _
theorem shifted_zero (δ : PMF Pair) (ok) (ω : ℕ) (B : ManyOnly W N) : shifted δ ok ω B 0 =
    W.env.Pr (W.matrix >>= fun a => sample (each N fun _ => unif (Vec 6 Fq)) >>= forgesAny ok ω B a) := by
  unfold shifted
  simp only [upTo_zero]
  exact Same.pr (Same.right _ fun a => Same.sample_const _ _) _
/-- In terms of the target, the gap of a forgery under a shifted key is its own gap less `c δ₂`. -/
theorem gap_shift (A : Mat) (t V : Vec 6 Fq) (d : Pair) (z : Vec 5 Fq) (c : Fin 256 → ℤ) :
    V - (A.app (z - scale c (modq d.1)) - scale c t) = V - (A.app z - scale c (t + image A d)) - scale c (modq d.2) := by
  rw [Ladder.app_sub, app_scale, image, Ladder.scale_add, Ladder.scale_add]; abel
theorem shifted_last (hW : W.Consistent) (δ : PMF Pair) (ok) (ω : ℕ) (B : ManyOnly W N) (b₁ b₂ : ℕ)
    (h₁ : ∀ d ∈ δ.support, 524091 + 49 * size d.1 ≤ b₁)
    (h₂ : ∀ d ∈ δ.support, ∀ t o, ok t → 523777 + size (scale (sampleInBall o) (low t)) + 49 * size d.2 ≤ b₂) :
    shifted δ ok ω B N ≤ W.stmsis b₁ b₂ (toStmsisShift δ B) := by
  unfold shifted World.stmsis World.Pr
  simp only [upTo_last, pmf_map]
  refine le_trans (le_of_eq (Same.pr (Same.right _ fun a => Same.right _ fun t => ?_) _))
    (pr_mono (p := W.matrix >>= fun a => sample (unif (Vec 6 Fq)) >>= fun t => sample (each N fun _ => δ) >>= fun d =>
      forgesAny ok ω B a fun j => t + image a.2 (d j)) _ fun st =>
        win_bind_mono _ _ _ fun a _ => win_bind_mono _ _ _ fun t _ => ?_)
  · rw [each_map N (fun _ => δ) fun _ => (t + image a.2 ·)]; exact Same.sample_map _ _ _
  simp only [toStmsisShift, forgesAny, bind_assoc, pure_bind]
  refine win_bind_mono _ _ _ fun d hd => win_bind_mono _ _ _ fun f _ => ?_
  have hd : d.1 f.1.1 ∈ δ.support := by
    rw [lawWith_sample, PMF.mem_support_map_iff] at hd
    obtain ⟨v, hv, rfl⟩ := hd
    exact each_support hv _
  refine accepts_le hW ω _ _ _ _ _ (fun mu w1 c' c => mu.length = 64 ∧
    size (centred (f.1.2.2.z - scale c' (modq (d.1 f.1.1).1))) ≤ b₁ ∧ size (centred ((fun k => (523776 * (w1 k).val : Fq)) -
      (a.1.2.app (f.1.2.2.z - scale c' (modq (d.1 f.1.1).1)) - scale c t.1))) ≤ b₂) fun mu o hmu hz hok => ⟨hmu, ?_, ?_⟩
  · exact (Ladder.size_sub _ _).trans ((Nat.add_le_add (Nat.le_of_lt_succ hz) (size_scale_modq o _)).trans (h₁ _ hd))
  · rw [gap_shift, gap_eq a.1 _ f.1.2.2 o]
    have e := size_modq (scale (sampleInBall o) (low (t.1 + image a.1.2 (d.1 f.1.1))))
    rw [← Regularity.scale_modq] at e
    refine (Ladder.size_sub _ _).trans ((Nat.add_le_add_right (Ladder.size_add _ _) _).trans ?_)
    exact (Nat.add_le_add (Nat.add_le_add (near_w1At (.of a.1 (t.1 + image a.1.2 (d.1 f.1.1))) f.1.2.2 o) e)
      (size_scale_modq o _)).trans (h₂ _ hd _ o hok)
theorem room_cost (ω : ℕ) (B : ManyOnly W N) : uniformKeys ω B ≤
    W.env.Pr (W.matrix >>= fun a => sample (each N fun _ => unif (Vec 6 Fq)) >>= forgesAny Room ω B a) + N / 2 ^ 230 := by
  refine pr_le_add_const _ (by positivity) fun st => win_bind_le_add_const _ _ _ _ fun a _ => ?_
  rw [win_sample_bind, win_sample_bind]
  refine (mean_le_add_bad _ (B := fun t => ∃ i ∈ univ, ¬ Room (t i)) (fun _ => win_le_one _ _ _) fun t _ ht => ?_).trans
    (add_le_add le_rfl ((mean_ind_exists_le _ _ _).trans ?_))
  · refine win_bind_mono _ _ _ fun f _ => le_of_eq ?_
    have : Room (t f.1.1) := by by_contra h; exact ht ⟨_, mem_univ _, h⟩
    simp only [this]
  · calc ∑ i : Fin N, mean (each N fun _ => unif (Vec 6 Fq)) (fun t => ind (¬ Room (t i))) ≤ ∑ i : Fin N, ENNReal.ofReal (1 / 2 ^ 230) :=
          sum_le_sum fun i _ => by rw [mean_each_update _ i]; simpa only [update_self, mean_const] using no_room
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
theorem shifts : Shifts := fun W N ω B hW => by
  constructor
  · intro δ b₁ b₂ hδ
    have := shifted_last hW δ (fun _ => True) ω B (524091 + 49 * b₁) (724481 + 49 * b₂)
      (fun d hd => by have := (hδ d hd).1; omega) fun d hd t o _ => by
        have := (hδ d hd).2; have := size_scale_int o (low t); have := size_low t; omega
    rw [shift_sum, shifted_zero]
    unfold uniformKeys World.Pr; linarith
  · have := shifted_last hW Stock.key Room ω B 724481 724481
      (fun d hd => by have := (Stock.key_short hd).1; omega) fun d hd t o ht => by
        have := (Stock.key_short hd).2; have := size_room ht o; omega
    have := room_cost ω B
    rw [shift_sum, shifted_zero]
    linarith
end Common.Ladder
