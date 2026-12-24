import RimeEarned.Proof.NoCheck.Lemmas
import RimeCapped.Proof.Top.Join
/-! # The row without the levels at which the rate is cut to 1 -/
noncomputable section
namespace RimeEarned
open Classical Finset Real Common RimeCapped Row
namespace Bare
variable {ρ : Row} {κ : Choice} {b k : ℕ}

theorem level_mono (U : Unchecked ρ) {z z' : ℕ} (h : z ≤ z') (h' : z' ≤ ρ.Z) : ρ.level z ≤ ρ.level z' := by
  induction z', h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => exact (ih (by omega)).trans (U.levels.2 y (by omega))
theorem meanRate_anti (U : Unchecked ρ) {z z' : ℕ} (h : z ≤ z') (h' : z' ≤ ρ.Z) : meanRate ρ (ρ.level z') ≤ meanRate ρ (ρ.level z) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (level_nonneg U z (h.trans h')) (level_mono U h h') 2) U.positive.2.2.2.2.2.le) _)) zero_le_two
theorem cut_le (ρ : Row) (b : ℕ) : cut ρ b ≤ ρ.Z := (card_filter_le ..).trans_eq (card_range _)
theorem lt_cut (U : Unchecked ρ) {z : ℕ} (hz : z < ρ.Z) : z < cut ρ b ↔ 1 < 2 ^ b * meanRate ρ (ρ.level z) := by
  have down {y y' : ℕ} (l : y ≤ y') (hy : y' < ρ.Z) (h : 1 < 2 ^ b * meanRate ρ (ρ.level y')) : 1 < 2 ^ b * meanRate ρ (ρ.level y) :=
    h.trans_le (mul_le_mul_of_nonneg_left (meanRate_anti U l hy.le) (by positivity))
  refine ⟨fun h => by_contra fun n => not_le.2 h ?_, fun h => ?_⟩
  · refine (card_le_card fun y hy => mem_range.2 (not_le.1 fun l => ?_)).trans_eq (card_range z)
    exact n (down l (mem_range.1 (mem_filter.1 hy).1) (mem_filter.1 hy).2)
  · refine (card_range (z + 1)).ge.trans (card_le_card fun y hy => ?_)
    have l := Nat.lt_succ_iff.1 (mem_range.1 hy)
    exact mem_filter.2 ⟨mem_range.2 (l.trans_lt hz), down l hz h⟩

/-- The choices without the first k rates. -/
abbrev later (κ : Choice) (k : ℕ) : Choice := { κ with p := fun z => κ.p (z + k) }
theorem telescope (f p : ℕ → ℝ) {Z : ℕ} (hk : k ≤ Z) (one : ∀ z < k, p z = 1) :
    f (0 + k) + ∑ z ∈ Finset.range (Z - k), p (z + k) * (f (z + 1 + k) - f (z + k)) = f 0 + ∑ z ∈ Finset.range Z, p z * (f (z + 1) - f z) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  have a : ∑ z ∈ Finset.range k, p z * (f (z + 1) - f z) = f k - f 0 :=
    (sum_congr rfl fun z hz => by rw [one z (mem_range.1 hz), one_mul]).trans (sum_range_sub f k)
  rw [sum_range_add, Nat.add_sub_cancel_left, a, zero_add]
  simp only [add_comm k, add_right_comm _ k 1]
  ring
theorem rate_one (U : Unchecked ρ) (hp : ∀ z, κ.p z = rate ρ b z) : ∀ z < cut ρ b, κ.p z = 1 := fun z hz =>
  (hp z).trans (min_eq_left ((lt_cut U (hz.trans_le (cut_le ρ b))).1 hz).le)
theorem top_level (hk : k ≤ ρ.Z) : (above ρ k).level (above ρ k).Z = ρ.level ρ.Z := congrArg ρ.level (Nat.sub_add_cancel hk)
theorem topRate_above (hk : k ≤ ρ.Z) : topRate (above ρ k) = topRate ρ := by
  unfold topRate; rw [top_level hk]; rfl
theorem overTerm_above (hk : k ≤ ρ.Z) : overTerm (above ρ k) = overTerm ρ := by
  unfold overTerm; rw [topRate_above hk]; rfl
theorem loss_above (hk : k ≤ ρ.Z) (one : ∀ z < k, κ.p z = 1) : loss (above ρ k) (later κ k) = loss ρ κ := by
  have := telescope (fun z => κ.psi ρ.M (ρ.level z)) κ.p hk one
  unfold loss
  rw [← this]
  rfl
theorem few (U : Unchecked ρ) (s : Finset (Fin ρ.nc)) (c : ℕ) : #s ≤ c :=
  (card_le_univ s).trans (by rw [Fintype.card_fin, U.none.1]; exact Nat.zero_le _)
/-- The condition of the base on the levels that are left. -/
theorem left_levels (U : Unchecked ρ) (hp : ∀ z, κ.p z = rate ρ b z) : let k := cut ρ b; ∀ z < ρ.Z - k, 0 < κ.p (z + k) ∧ κ.p (z + k) ≤ 1 ∧
    binomial ρ.nc (ρ.count (z + k)) (κ.p (z + k)) * min 1 (meanRate ρ (ρ.level (z + k)) / κ.p (z + k)) ≤ 1 / 2 ^ b := by
  intro k z hz
  have r := meanRate_pos ρ (ρ.level (z + k))
  have l : 2 ^ b * meanRate ρ (ρ.level (z + k)) ≤ 1 := not_lt.1 fun h => by
    have := (lt_cut (b := b) U (show z + k < ρ.Z by omega)).2 h
    omega
  rw [hp, rate, min_eq_right l, U.none.1, Check.binomial_zero_left, one_mul]
  exact ⟨by positivity, l, (min_le_right ..).trans_eq (by field_simp)⟩
theorem fit_above (U : Unchecked ρ) (F : Fit (above ρ ρ.Z) κ) (hb : 130 ≤ b) (hp : ∀ z, κ.p z = rate ρ b z) :
    Fit (above ρ (cut ρ b)) (later κ (cut ρ b)) := by
  have hk := cut_le ρ b
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := F.orders
  rw [top_level le_rfl] at o7
  refine ⟨F.sizes, F.variances, F.coarse, F.fine, F.shares, F.pieces, F.smoothing, ⟨o1, o2, o3, o4, o5, o6, ?_⟩,
    ⟨level_nonneg U _ (by omega), fun z hz => ?_⟩, F.passes, F.admits, fun x s h => ⟨(F.check x s h).1, fun z _ => few U _ _⟩⟩
  · rw [top_level hk]; exact o7
  · have hz' : z < ρ.Z - cut ρ b := hz
    obtain ⟨p0, p1, p2⟩ := left_levels U hp z hz'
    exact ⟨level_mono U (by omega) (by omega), p0, p1,
      p2.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hb))⟩

theorem coreBound_above (F : Fit (above ρ k) (later κ k)) (hk : k ≤ ρ.Z) (one : ∀ z < k, κ.p z = 1) (w : Win) (n : ℕ) {key target : ℝ}
    (k0 : 0 ≤ key) (t0 : 0 ≤ target) : coreBound (later κ k) (above ρ k) w n key target ≤ coreBound κ ρ w n key target := by
  have hf : 0 ≤ flip ρ w := by have := zero_le_one.trans (Outer.one_le_flip w F); cases w <;> exact this
  have hs := Outer.stop_nonneg (ρ := ρ); have hδ : 0 ≤ κ.δ := F.smoothing.2.2.2.2.1
  have ho := Outer.over_nonneg (ρ := ρ); have ho' := Outer.old_nonneg (ρ := ρ) (κ := κ) n
  have z : (((ρ.Z - k : ℕ) : ℝ)) ≤ ρ.Z := Nat.cast_le.2 (Nat.sub_le ..)
  have e : coreTerm (later κ k) (above ρ k) w n key target = (((ρ.Z - k : ℕ) : ℝ) + 1) / 2 ^ 130 + overTerm ρ + oldTerm ρ κ n +
      exp (loss ρ κ / κ.a) * (exp (endLoss κ ρ) * (key + stopTerm ρ + (κ.δ + stopTerm ρ + flip ρ w * (target + stopTerm ρ)))) ^ (1 - 1 / κ.a0) := by
    unfold coreTerm
    rw [overTerm_above hk, loss_above hk one]
    cases w <;> rfl
  show κ.δ + 1 / 2 ^ 250 + exp (drawLoss κ ρ) * coreTerm (later κ k) (above ρ k) w n key target ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ _
  rw [e]
  unfold coreBound coreTerm
  gcongr
end Bare
open Bare

theorem noCheck_of (h : RimeEarned.Unforgeable) : NoCheck := by
  intro ρ κ U F hp pr cp E D N V i w 𝒜 q n c B Qh right
  have F' := fit_above U F le_rfl hp
  obtain ⟨h1, h2⟩ := h _ _ F' pr cp E D ⟨N.piece, N.nonce, N.finer, N.accept, N.pair⟩ V i w 𝒜 q n c
  have up {key : ℝ} (k : 0 ≤ key) : bound (later κ (cut ρ 130)) D w q (pr.cap * n) key (World.rom.stmsis65 (toTarget D B)) ≤ right key :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (coreBound_above F' (cut_le ρ 130) (rate_one U hp) w Qh k ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  refine ⟨h1.trans (up ?_), fun g => (h2 g).trans (up (mul_nonneg (by norm_num) (abs_nonneg _)))⟩
  unfold keyTerm
  split_ifs <;> exact abs_nonneg _
end RimeEarned
